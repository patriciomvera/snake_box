import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 1071941382300352538) (lf 57349)) (node (lf 35736342749209) (lf 1008913530189774888) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 6346436652957855711262) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 16576938064) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 6198790635083801870468) (lf 3457327) (lf 8781532974780047196196) (lf 6198790635083801870468)) (node (lf 6912548903) (lf 1144016569262653498) (lf 6912548903) (lf 6912548903)) (node (lf 70922862534689) (lf 9371900858127027437632) (lf 70922862534689) (lf 70922862534689)) (node (lf 1892455) (lf 8117360100739585015816) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3178861) (lf 8707746005082144538672) (lf 14161240211)) (node (lf 61026049777679) (lf 837755302262030364) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 1071933685114978316) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712428351662) (lf 130851279847436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237069837) (lf 136352529252472) (lf 1071986461069115472) (lf 51129237069837)) (node (lf 16443220149) (lf 1144037460319125600) (lf 16443220149) (lf 16443220149)) (node (lf 9076798001593970114710) (lf 1466448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623476) (lf 8707745986390446866446) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1204359) (lf 3227907) (lf 7231916398394055458848) (lf 1204359)) (node (lf 123705863954577) (lf 1008913530458210348) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187757) (lf 8412490009113151242280) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051105) (lf 8117197971152999383048) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1206988891270258698) (lf 3309885) (lf 107763951239216) (lf 1206988891270258698)) (node (lf 10920724719606218145800) (lf 1144019867797536832) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 9298194964217533874272) (lf 581699) (lf 581699)) (node (lf 136354878750888) (lf 8707754990291166740488) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10268893331) (lf 3449251) (lf 1062946277673500720) (lf 10268893331)) (node (lf 1071961176664227982) (lf 1008893187614048286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731087) (lf 10335182874) (lf 7449731087) (lf 7449731087)) (node (lf 1007667) (lf 882782501369053196) (lf 1007667) (lf 1007667))) (node (node (lf 10805813389) (lf 878288799225069596) (lf 10805813389) (lf 10805813389)) (node (lf 1466535) (lf 9297870667660967264284) (lf 1466535) (lf 1466535)) (node (lf 136354475966616) (lf 1112497971423395888) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980598971) (lf 6936696432321592819738) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630814725) (lf 3326221) (lf 8781541979780278698016) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 1026927929101942830) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905971885) (lf 8264979109117012951084) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 693629114774667272) (lf 15772459235) (lf 15772459235))) (node (node (lf 87420906365063) (lf 3244363) (lf 120959433146436) (lf 87420906365063)) (node (lf 12416524425) (lf 1144031966183538774) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 12013600776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 5903651734897633214476) (lf 7315742821) (lf 7315742821))) (node (node (lf 1253527) (lf 3506559) (lf 1062957271447371844) (lf 1253527)) (node (lf 106114751783057) (lf 1008900884195442732) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 1112519960179884058) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 1071933685718958092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165839) (lf 1134992877333479452) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 9371720694350722990108) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 1112510067393658948) (lf 16846119067) (lf 16846119067)) (node (lf 114852565098911132447113276) (lf 122056126218266) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764852231) (lf 3178785) (lf 120957285662756) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 1116991672963498036) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 8117306057544056471560) (lf 15369789637) (lf 15369789637))) (node (node (lf 97317584773261) (lf 3293533) (lf 122060555403356) (lf 97317584773261)) (node (lf 103915728511117) (lf 1144039662764933220) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695949) (lf 1112519958971924488) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 720652911562194956) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 107214464483380) (lf 108860241739846) (lf 85231410240267290920763402)) (node (lf 1482931) (lf 1026922979286351930) (lf 1482931) (lf 1482931)) (node (lf 1745093) (lf 792723697793630244) (lf 1745093) (lf 1745093)) (node (lf 16980549861) (lf 120955809267726) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076311) (lf 1116999920575774750) (lf 122606218076311) (lf 122606218076311)) (node (lf 94905178124558541550665754) (lf 8486457122796149047324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 1112519963132674118) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747966) (lf 8781532969282489057306) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 155655) (lf 8658067577) (lf 738678305187987488) (lf 155655)) (node (lf 10625612834976808796184) (lf 1116999921246863400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 7895981169550786134046) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 1112519964609069148) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 756688309946753158) (lf 3424565) (lf 8781541981979301953572) (lf 756688309946753158)) (node (lf 11342766215) (lf 963875882702389312) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 9371954901322555981888) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007367) (lf 7305757404690416893960) (lf 15504007367) (lf 15504007367))) (node (node (lf 12147957893) (lf 3375473) (lf 8191246178216592326704) (lf 12147957893)) (node (lf 97318524477583) (lf 1008892088102420508) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 693632411363393550) (lf 15906480269) (lf 15906480269)) (node (lf 7449976881) (lf 792710505600253964) (lf 7449976881) (lf 7449976881))) (node (node (lf 51131384602653) (lf 139651064135806) (lf 8781650099156684619868) (lf 51131384602653)) (node (lf 516153) (lf 1144050654458658936) (lf 516153) (lf 516153)) (node (lf 16711950551) (lf 14765416540) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 8117459183229922230286) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8781442900588476366880) (lf 1335435)) (node (lf 123705863938201) (lf 1116999921515298860) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665309) (lf 9298113868637915480104) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010313297) (lf 78074452492296) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 95118293082253) (lf 3440961) (lf 129754184122416) (lf 95118293082253)) (node (lf 97318121824393) (lf 1117009265149542484) (lf 97318121824393) (lf 97318121824393)) (node (lf 1859779) (lf 9372081032898448162936) (lf 1859779) (lf 1859779)) (node (lf 16644866216) (lf 999873890375827464) (lf 16644866216) (lf 16644866216))) (node (node (lf 14429642899) (lf 3187075) (lf 8781532987974186729532) (lf 14429642899)) (node (lf 35737416622121) (lf 1144001176435408926) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 882803943590625306) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781541968785162420236) (lf 2056437) (lf 2056437))) (node (node (lf 121506840682637) (lf 878300893853155356) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023615) (lf 7822176177757792567324) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 882808893070671932) (lf 8255152219) (lf 8255152219)) (node (lf 16846250171) (lf 8707583863400931000346) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3260687) (lf 1071944679627030560) (lf 13221568645)) (node (lf 15235080355) (lf 1144021519413788718) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401632412) (lf 8265006130714777223212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 6051252706886319079432) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7600770206283894702214) (lf 3391829) (lf 13154385988) (lf 7600770206283894702214)) (node (lf 26941055082509) (lf 1117015862219309152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035941177349128326) (lf 882803942382665736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 7305604284502109274124) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780617) (lf 107212585435160) (lf 8707854102468317904964) (lf 10805780617)) (node (lf 106114751733905) (lf 1144008873016803372) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531287650685304900) (lf 12013797408) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131093) (lf 8781343811501069385742) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550765582) (lf 774706006654812190) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 7895990175650529263644) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 1071964475467087940) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 7305703371390492999706) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11006902308) (lf 11208302727)) (node (lf 99517413531813) (lf 1144013270727770164) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 9298194935630231552044) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 103363220307976) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 792713258540826760) (lf 3277151) (lf 129757271130206) (lf 792713258540826760)) (node (lf 130304812884133) (lf 1144040758518464614) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679499) (lf 12013633548) (lf 1679499) (lf 1679499)) (node (lf 7449927727) (lf 90169349013516) (lf 7449927727) (lf 7449927727))) (node (node (lf 102815008792731) (lf 107215269789760) (lf 990900778263347270) (lf 102815008792731)) (node (lf 1482805) (lf 1116998270368809024) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 891811143516471332) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 9530507278) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 1144021518340046878) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001528610971) (lf 9371909845535072895004) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976811344028) (lf 120952453726259) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204578824415) (lf 8191246166121964421146) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548883) (lf 8658067521) (lf 107762877497376) (lf 548883)) (node (lf 10625756967207516225560) (lf 1144021519011135528) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570745373) (lf 9297942726354516951070) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 1071978769118249054) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 122891) (lf 3359031) (lf 90168544067620) (lf 122891)) (node (lf 11745419399) (lf 1026926277485690944) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 8412724220483030745172) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 8117450172732132589576) (lf 15503777959) (lf 15503777959))) (node (node (lf 954848893111255172) (lf 3359091) (lf 999895880608383024) (lf 954848893111255172)) (node (lf 131403519221903) (lf 1144000076923781148) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376005711) (lf 9529876494) (lf 6376005711) (lf 6376005711)) (node (lf 8657936465) (lf 8117414146134136815628) (lf 8657936465) (lf 8657936465))) (node (node (lf 103914654638235) (lf 1008913529116033048) (lf 1071986462277091436) (lf 103914654638235)) (node (lf 417815) (lf 9371720692151699734552) (lf 417815) (lf 417815)) (node (lf 15101239449) (lf 15972810803) (lf 15101239449) (lf 15101239449)) (node (lf 8523849851) (lf 990869989521752078) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597603) (lf 3424519) (lf 7305793446681575456800) (lf 1597603)) (node (lf 106113677861009) (lf 1144021519279570988) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021021) (lf 9371954888128416448552) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 8117206978352254140424) (lf 15101321437) (lf 15101321437))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 108864268189756) (lf 7526974222789667537028)) (node (lf 97318121808009) (lf 1144030862913814612) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 806221308240166920) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960547) (lf 8191345235418162102280) (lf 7449960547) (lf 7449960547))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 8781641074365243818044) (lf 7895918115861830975622)) (node (lf 4362477613) (lf 864783497096069160) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 84667764465690) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 1071933684510752780) (lf 2056439) (lf 2056439))) (node (node (lf 14832607389) (lf 963856091493089308) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361316282518) (lf 6641602571436743295004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 103359462211635) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492573) (lf 8707601877799440515098) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1351813) (lf 3473689) (lf 8781641058972081029152) (lf 1351813)) (node (lf 29140078370853) (lf 954862086377865268) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592315) (lf 8265096202707324796972) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918501) (lf 720650712538939400) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 79724190736521) (lf 3408215) (lf 129755660517446) (lf 79724190736521)) (node (lf 59926672416781) (lf 1144037459110920203) (lf 59926672416781) (lf 59926672416781)) (node (lf 4765294601) (lf 98415418146824) (lf 4765294601) (lf 4765294601)) (node (lf 139104127590573) (lf 8707556834106585333772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253513) (lf 86871082819614) (lf 999906878006476868) (lf 1253513)) (node (lf 864788446912544912) (lf 1135002773273673774) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 87966299349024) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 90169483231246) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282395) (lf 810734803673841694) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526425) (lf 9297996768450533867548) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 135802974240838) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1139548161054703836) (lf 7231970438291049119770) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3408169) (lf 8707655926492527198244) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 963877535123947578) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 8265096203806836424750) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 120955406614536) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3375461) (lf 15838740588) (lf 1204243)) (node (lf 1062952877965025444) (lf 1144050654123114616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695883) (lf 891811141905858572) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 738667313292935180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539944263818) (lf 117660831580246) (lf 1071965571556163654) (lf 8043618172539944263818)) (node (lf 11363716799950764785700) (lf 1026937272937513044) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12618104419007622332438) (lf 11811577904) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040503) (lf 8191147080333092323342) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104918) (lf 878300894658461736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126003273486450842) (lf 9298167905236374257692) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 122053777408080) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 999883785980477466) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 70926620958785) (lf 122056528871456) (lf 1204357)) (node (lf 123705863954589) (lf 864785695783780396) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 9298194927933650157598) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 6493884492663606050824) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1269899) (lf 3440955) (lf 8781713118765142343716) (lf 1269899)) (node (lf 1384489) (lf 1116998270033264704) (lf 1384489) (lf 1384489)) (node (lf 869299194305052832) (lf 9298276022413756923988) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504023721) (lf 882780302345797640) (lf 15504023721) (lf 15504023721))) (node (node (lf 954862087519273092) (lf 3252619) (lf 8781641067768174051376) (lf 954862087519273092)) (node (lf 1071961176731410598) (lf 837756401773658142) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 891811142040076302) (lf 7449731143) (lf 7449731143)) (node (lf 1657395038999380016) (lf 8117450174931155845132) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 14832345243) (lf 1135014318682636312) (lf 14832345243) (lf 14832345243)) (node (lf 1515687) (lf 6420178592157042720796) (lf 1515687) (lf 1515687)) (node (lf 123159665344664) (lf 1048695) (lf 123159665344664) (lf 123159665344664)) (node (lf 8255266875) (lf 8781650056275731136526) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 8707745996286051516448) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 954870335063883822) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557073053) (lf 8264952087519248678956) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709958095008) (lf 639585922467348488) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1171471) (lf 3162439) (lf 129754989428796) (lf 1171471)) (node (lf 11342749833) (lf 1117010364661170262) (lf 11342749833) (lf 11342749833)) (node (lf 1026937276495052932) (lf 720650710592782344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 1071931486695702536) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 8781541999571487998020) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 837764098355052588) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1112510064575086618) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8781641047976964751372) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 1026927927893983260) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 8264916049926136627228) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 891820490371940420) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 107762474844186) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1006706695) (lf 3277083) (lf 103365099356196) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 1008913530995081268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 8265105209906579554348) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 90169080578056) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 97316511015049) (lf 3539287) (lf 14898937936) (lf 97316511015049)) (node (lf 59927477723149) (lf 1117018065000661092) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 1112510063367127048) (lf 745551) (lf 745551)) (node (lf 1067481769849749676) (lf 87970325725196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12416458905) (lf 94567664803884) (lf 990900775847329862) (lf 12416458905)) (node (lf 434227) (lf 1008905282241953844) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 1112510064977739808) (lf 14832804037) (lf 14832804037)) (node (lf 16980582645) (lf 738668412804562958) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 1008893187278503966) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622809) (lf 9371810766343270563868) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 999907975236206643) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9335178535360133824700) (lf 7305793443383040573466) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3522857) (lf 882795692287361060) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1116994971498381370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010401) (lf 9371954891426951331886) (lf 35738222010401) (lf 35738222010401)) (node (lf 134706081079461) (lf 9127854088) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1269907) (lf 3359079) (lf 7305793455477668479024) (lf 1269907)) (node (lf 8707709976289488437388) (lf 711654512695427100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794187) (lf 990890333708189708) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983758) (lf 108861046964236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18143888236557) (lf 125357412974692) (lf 120954869743696) (lf 18143888236557)) (node (lf 134702591025317) (lf 1026943870007279712) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038151) (lf 16577495108) (lf 14967038151) (lf 14967038151)) (node (lf 2089207) (lf 8781496933888400261134) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 954855489308098600) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 9371981903129110954012) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 130849266335795) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658083965) (lf 8191345245313766752282) (lf 8658083965) (lf 8658083965)))))) (node (node (node (node (node (lf 155653) (lf 8658083937) (lf 90170691190816) (lf 155653)) (node (lf 53328528793625) (lf 1026913083346157608) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 6420241643651337650206) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195735) (lf 999920075568562268) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 684626317392527492) (lf 3309873) (lf 882795695508586532) (lf 684626317392527492)) (node (lf 6912598055) (lf 1144021520219095098) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 8412724209487914467392) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400242012121219110) (lf 8191147077034557440008) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12147957907) (lf 3244397) (lf 8781532981377116962864) (lf 12147957907)) (node (lf 61027123585039) (lf 864776900026302492) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758931085) (lf 1112519959240359948) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 9396289548) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51131384569883) (lf 138548129915004) (lf 129750962896976) (lf 51131384569883)) (node (lf 16443154597) (lf 1117018061578109028) (lf 16443154597) (lf 16443154597)) (node (lf 15101255893) (lf 974928) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 8781532962685419290638) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335431) (lf 3416479) (lf 792721500716531744) (lf 1335431)) (node (lf 123708011454623) (lf 1026915282369413164) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 9297933724652820332584) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 8190984947447971807240) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 108863462883376) (lf 9887652997285959254020)) (node (lf 97318121824421) (lf 1144021520621748288) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 15436906664) (lf 8781541966586139164680) (lf 15436906664) (lf 15436906664))) (node (node (lf 10671562903) (lf 3473785) (lf 7305793462074738245692) (lf 10671562903)) (node (lf 1450033) (lf 1026907586123563038) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 12013748250) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 891789697402585100) (lf 811059) (lf 811059))) (node (node (lf 12684894365) (lf 756690508633669660) (lf 12684894365) (lf 12684894365)) (node (lf 1466519) (lf 9371657643955939688476) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 96762392371248) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 7231844337501482516506) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 990879885126402080) (lf 9463472261)) (node (lf 1335331) (lf 1116999921649516590) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 9150422824656682041388) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8117261021547782684680) (lf 15369789603) (lf 15369789603))) (node (node (lf 96217938927759) (lf 3293515) (lf 122058944790596) (lf 96217938927759)) (node (lf 6789194545579406164104) (lf 1026943869671735392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 16577003528) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389501035) (lf 84671790792716) (lf 8389501035) (lf 8389501035))) (node (node (lf 88520954929289) (lf 3309953) (lf 1071964470836330564) (lf 88520954929289)) (node (lf 106114751766697) (lf 1026915282704957484) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 84670985691162) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 6493947546356924235790) (lf 2007157) (lf 2007157))) (node (node (lf 52231030448159) (lf 1135014318951071772) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120639529) (lf 6862972507520915324956) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 999906881429028932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 129752707727386) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 79187223900077411688054791) (lf 3211553) (lf 122056797306916) (lf 79187223900077411688054791)) (node (lf 99517145063587) (lf 1116999922052169780) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 15369789605) (lf 8707601867903835865096) (lf 15369789605) (lf 15369789605))) (node (node (lf 97317584773257) (lf 3342685) (lf 129757136912476) (lf 97317584773257)) (node (lf 130304812916909) (lf 1117019160754192486) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679555) (lf 1112473779751305228) (lf 1679555) (lf 1679555)) (node (lf 8523735147) (lf 8117288045344570212364) (lf 8523735147) (lf 8523735147))) (node (node (lf 85232590831888008332066826) (lf 102264246198330) (lf 8191345269503022563398) (lf 85232590831888008332066826)) (node (lf 1532083) (lf 1116994971833925690) (lf 1532083) (lf 1532083)) (node (lf 2007253) (lf 882803944261713956) (lf 2007253) (lf 2007253)) (node (lf 16980549845) (lf 122055320911886) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 1134993976845107230) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751532957909018) (lf 9298113862040845713436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053717661) (lf 108863664685126) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634616894) (lf 882790197950447642) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 286727) (lf 70926889590881) (lf 8117306070738196004896) (lf 286727)) (node (lf 10625756950164884652056) (lf 1134999474403246120) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 8264916051025648255006) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 120958292590684) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 756688309946753156) (lf 3473717) (lf 990882084149657636) (lf 756688309946753156)) (node (lf 15503532199) (lf 963877535526600768) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 9298276011418640646208) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007335) (lf 8781496930589865377800) (lf 15504007335) (lf 15504007335))) (node (node (lf 14295670937) (lf 3441009) (lf 8707755012281399296048) (lf 14295670937)) (node (lf 131403519221927) (lf 1026906486611935260) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 806229005224329230) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8657952849) (lf 8781442889593360089100) (lf 8657952849) (lf 8657952849))) (node (node (lf 51131384569869) (lf 864774700667502616) (lf 999920072146010204) (lf 51131384569869)) (node (lf 466967) (lf 6346382606463792283672) (lf 466967) (lf 466967)) (node (lf 15101255833) (lf 14898937907) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 8191246159524894654478) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597579) (lf 3547567) (lf 8117414157129253093408) (lf 1597579)) (node (lf 106113677893777) (lf 1135001673426501676) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021045) (lf 8486466136592473571368) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 6493893499862860808200) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112711552868493) (lf 3547567) (lf 130853695766576) (lf 112711552868493)) (node (lf 11879653543) (lf 1117009268907638868) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 135799215906830) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1062924286098538504) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3219847) (lf 882808889648119868) (lf 10671546503)) (node (lf 3288719401) (lf 774711504548495400) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 891797393312735258) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 990868890010124300) (lf 2007267) (lf 2007267))) (node (node (lf 121508719763613) (lf 864776899690758172) (lf 121508719763613) (lf 121508719763613)) (node (lf 1368215) (lf 8264898035527627112476) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 1112496872717058108) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 90170288537626) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1155205) (lf 3326223) (lf 87969520812064) (lf 1155205)) (node (lf 1017911383462019235) (lf 878304193998700596) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 9150449846254446313516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 87970057289736) (lf 1876069) (lf 1876069))) (node (node (lf 7600842263877932630150) (lf 3424597) (lf 13288210502) (lf 7600842263877932630150)) (node (lf 59926672416805) (lf 1117015865977405536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 1112496869227397128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389500973) (lf 693631313797922828) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416458905) (lf 85771571781660) (lf 8781641078763290329156) (lf 12416458905)) (node (lf 7084346957107568115856) (lf 864786795630952494) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12544308438262509879364) (lf 16577200160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131061) (lf 7231844330904412749838) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572064459407374) (lf 878296495940796446) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416622745) (lf 8264925057125391384604) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 1112519962998456388) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 792718202181648410) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 6936768495413189017636) (lf 13355786375)) (node (lf 125906229469349) (lf 1144021519816441908) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 9298276000423524368428) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413))) (node (node (lf 792721505079378060) (lf 3318163) (lf 130856782774366) (lf 792721505079378060)) (node (lf 130303739076749) (lf 1144040762276560998) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695939) (lf 16577036300) (lf 1695939) (lf 1695939)) (node (lf 8523735087) (lf 7231862344203410636812) (lf 8523735087) (lf 8523735087))) (node (node (lf 120407194837147) (lf 116557897359444) (lf 8707863110767084290118) (lf 120407194837147)) (node (lf 93091568025198314593337380) (lf 1135012668878323776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 90165322604580) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 7231916388498450808846) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592719) (lf 878296496611885096) (lf 122608365592719) (lf 122608365592719)) (node (lf 855787295844221082) (lf 8412724189696705167388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811278492) (lf 135804450734160) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824383) (lf 8781541976481743814682) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 108862389141536) (lf 77978150488493595035746308)) (node (lf 10625756967207516209176) (lf 878297596391964716) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 9371783745845017919518) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194654) (lf 5239505895649074839560) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 221195) (lf 3424567) (lf 8707854084876131860516) (lf 221195)) (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 9150593983432754987092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 8191237149027105013768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087519273106) (lf 3424627) (lf 1062946276331094064) (lf 954862087519273106)) (node (lf 131403384938639) (lf 774706006990356510) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 12013649934) (lf 7449747535) (lf 7449747535)) (node (lf 8657936433) (lf 8781496932788888633356) (lf 8657936433) (lf 8657936433))) (node (node (lf 121506840682651) (lf 1116976279800709144) (lf 121506840682651) (lf 121506840682651)) (node (lf 93696104730989123072213014) (lf 8265006119719660945432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 15973376110) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 1071934784022380558) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7158066364012550996100) (lf 3490055) (lf 882793493264105504) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 810743599766863918) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557138605) (lf 7084333445201925619756) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212065) (lf 8190993954647226564616) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 12617121852) (lf 7527046280383705464964)) (node (lf 11879653541) (lf 1144030866671910996) (lf 11879653541) (lf 11879653541)) (node (lf 1026937276964839618) (lf 806222407751811080) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13355992209000642732130) (lf 8707854069482969071624) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1253401) (lf 3441021) (lf 891820483728162884) (lf 1253401)) (node (lf 4362477609) (lf 954855489643642920) (lf 4362477609) (lf 4362477609)) (node (lf 5839167571) (lf 135800021450778) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 76974404534284) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730829) (lf 1008892087766876188) (lf 121508719730829) (lf 121508719730829)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 990895278289027123) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 8781388854094412939290) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1613957) (lf 3490073) (lf 990879887542419488) (lf 1613957)) (node (lf 55528357437477) (lf 954870335466537012) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592303) (lf 9150539918246993887276) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 8117288043145546956808) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 88520417992845) (lf 3424599) (lf 130855172161606) (lf 88520417992845)) (node (lf 33538124849165) (lf 1144037459983581280) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436399625) (lf 135798813491208) (lf 5436399625) (lf 5436399625)) (node (lf 139104127393965) (lf 8781343810401557757964) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1515673) (lf 107212988088350) (lf 8781713136357328388164) (lf 1515673)) (node (lf 864788446912512144) (lf 1144009972528431150) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1745107) (lf 98417028759584) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 7231862345302922264590) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 864777999202385950) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711688377) (lf 9371783744745506291740) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 990900775847247923) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1139548161054703804) (lf 7305757414586021543962) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 7231970443788607258660) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 1008908580441292858) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 9298113871936450363438) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 122054918258696) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812127763) (lf 3391845) (lf 15972958318) (lf 1812127763)) (node (lf 1062946280693858444) (lf 1144050657881211000) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794243) (lf 1112497969007476748) (lf 1794243) (lf 1794243)) (node (lf 140203773485287) (lf 96766418878476) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618171440365453450) (lf 123154967126112) (lf 999920069864292432) (lf 8043618171440365453450)) (node (lf 103916265447589) (lf 1135023663994601556) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 12013928496) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 8781442890692871716878) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843104910) (lf 837761898996252712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 9371954881531346681884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 135804584968272) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443547838) (lf 1062934181703188506) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335429) (lf 8657838145) (lf 129753110380576) (lf 1335429)) (node (lf 88521357598865) (lf 878307491996762156) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714816837451367415836) (lf 9372080983420424912926) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3473723) (lf 1062939680603734052) (lf 1155085)) (node (lf 26940786647049) (lf 1116999922857476160) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194036617376) (lf 9372081013107238862932) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999657) (lf 891787498379329544) (lf 16711999657) (lf 16711999657))) (node (node (lf 2080579607) (lf 3375481) (lf 8781650074967428808752) (lf 2080579607)) (node (lf 1071953480082833550) (lf 864777999537930270) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5302181903) (lf 1112497969141694478) (lf 5302181903) (lf 5302181903)) (node (lf 1657395038999150640) (lf 8191237151226128269324) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 103914386186381) (lf 1143997877564981272) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515671) (lf 7895918118056491204636) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 882803945067020336) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 1071934785230585870) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 8781532972581023940640) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 963865987097739310) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472877) (lf 9371756731943835041836) (lf 139101174472877) (lf 139101174472877)) (node (lf 1859683) (lf 5903651732698609958920) (lf 1859683) (lf 1859683))) (node (node (lf 9961593097067773902854) (lf 3490121) (lf 12617515068) (lf 9961593097067773902854)) (node (lf 101716705222793) (lf 1135024763170685014) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172895966150788) (lf 738665109102297096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943843) (lf 7231763265011608305676) (lf 16040943843) (lf 16040943843))) (node (node (lf 1261038684137005064) (lf 3408255) (lf 891820486949388356) (lf 1261038684137005064)) (node (lf 97318524526737) (lf 864785696119324716) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 999897533902471194) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 990868892426141708) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 1035913685531148316) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 8412490002516081475612) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 107764152664132) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 108861986488346) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764803079) (lf 3326235) (lf 107763145932836) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 1026919680415924276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 9150548925446248644652) (lf 4228341791) (lf 4228341791)) (node (lf 13134568224772871192612) (lf 6493992579054663139336) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 97317584773263) (lf 3178845) (lf 15838576720) (lf 97317584773263)) (node (lf 103915728511141) (lf 1135032459752079460) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 999873890375589896) (lf 876623) (lf 876623)) (node (lf 1135037413930401964) (lf 6936696424625011425292) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12416393353) (lf 107213927612460) (lf 999907975236288582) (lf 12416393353)) (node (lf 483379) (lf 1135006071808557108) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 87969520574496) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 107761669537806) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326799) (lf 1008913529518686238) (lf 122606352326799) (lf 122606352326799)) (node (lf 9150449853405299277976) (lf 7896161312436369653788) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218715) (lf 999907980940656710) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139544861982818492) (lf 882790194729222170) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2751668233) (lf 3359023) (lf 8117450188125295378468) (lf 2751668233)) (node (lf 8412526040113757855876) (lf 1116999922454822970) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 9371954894725486215220) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497435301) (lf 7231916385199915925512) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1728659) (lf 3457383) (lf 882802289357127728) (lf 1728659)) (node (lf 1433647) (lf 756690508969213980) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 1112510063635562508) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 9395896332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537319477275) (lf 126453502009446) (lf 1062971565098647632) (lf 33537319477275)) (node (lf 16443187381) (lf 1035951069262037088) (lf 16443187381) (lf 16443187381)) (node (lf 14967038103) (lf 13288128563) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 882783597659455502) (lf 2023655) (lf 2023655))) (node (node (lf 18144022470681) (lf 954870334661230632) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186958) (lf 130849870561360) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841377) (lf 8781641055673546145818) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 286725) (lf 8658083905) (lf 7231862355198526914592) (lf 286725)) (node (lf 53330676293663) (lf 1026927928699289640) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860077) (lf 7084324430306089467934) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 1071977669606621276) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 756683911430455428) (lf 3375413) (lf 891802891542118436) (lf 756683911430455428)) (node (lf 11342766243) (lf 954868683447631936) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241712) (lf 9150593972437638709312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13208400242012120989734) (lf 8707655911099364409352) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14295474323) (lf 3309933) (lf 891809488611885104) (lf 14295474323)) (node (lf 11142328850567662002214) (lf 954848892573876252) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906611405) (lf 98415686975500) (lf 15906611405) (lf 15906611405)) (node (lf 8657952877) (lf 7231916387398939181068) (lf 8657952877) (lf 8657952877))) (node (node (lf 33537319477261) (lf 138551552508028) (lf 130850474541136) (lf 33537319477261)) (node (lf 9002857885867424759972) (lf 1135032460087623780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 2023504) (lf 16711868629) (lf 16711868629)) (node (lf 1693419988264583224) (lf 882783600880680974) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597575) (lf 3449251) (lf 8117360113933724549152) (lf 1597575)) (node (lf 88521223381137) (lf 1026927928967725100) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 9371720700947792756776) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332689952801) (lf 8781280757807751200776) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 86321394720901) (lf 3375425) (lf 11811815472) (lf 86321394720901)) (node (lf 92919941079177) (lf 1008922874092453972) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 9372063005305799114848) (lf 1630403) (lf 1630403)) (node (lf 136354878750888) (lf 891787501600555016) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10268893319) (lf 3506553) (lf 8117450201319434911804) (lf 10268893319)) (node (lf 26941189365801) (lf 1116979578671136798) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 792718200235491354) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 8117459182130410602508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832378013) (lf 878294296783290396) (lf 14832378013) (lf 14832378013)) (node (lf 1564839) (lf 6346436651858344083484) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 135801497845808) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 720660608143589402) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1122437) (lf 3211535) (lf 999887084515360800) (lf 1122437)) (node (lf 11208532131) (lf 1135002772938129454) (lf 11208532131) (lf 11208532131)) (node (lf 139100905906333) (lf 9297996777246626889772) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 8191047997842755108872) (lf 15504007331) (lf 15504007331))) (node (node (lf 113810124972175) (lf 3342667) (lf 129755526299716) (lf 113810124972175)) (node (lf 1417261) (lf 1026943873429831776) (lf 1417261) (lf 1417261)) (node (lf 1035945575865442498) (lf 806241099449761800) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 59930565189677) (lf 6936669403027247153164) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10805780631) (lf 125353654517827) (lf 107760730112068) (lf 10805780631)) (node (lf 97318390276241) (lf 1116987275252531244) (lf 97318390276241) (lf 97318390276241)) (node (lf 51132995625029) (lf 98416626499610) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 7231817309306648477710) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 1144000076588236828) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 7084333436405832597532) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1062957276212330564) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 10335813658) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 129753378816036) (lf 9597689991)) (node (lf 99517413499043) (lf 1135006071473012788) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 9371954890327439704108) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 738665114269679624) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 6493974569610265067656) (lf 3162463) (lf 130856648556636) (lf 6493974569610265067656)) (node (lf 130304007577741) (lf 1117019164512288870) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794253) (lf 1112477078286237708) (lf 1794253) (lf 1794253)) (node (lf 7449960495) (lf 8707583855704349605900) (lf 7449960495) (lf 7449960495))) (node (node (lf 85232590957989897477251082) (lf 107214867136570) (lf 8707854103567829532742) (lf 85232590957989897477251082)) (node (lf 1466531) (lf 1135009370343440442) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 1112496871106445348) (lf 14832804037) (lf 14832804037)) (node (lf 16980549813) (lf 129751902421006) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 1135014319085289502) (lf 122606218076303) (lf 122606218076303)) (node (lf 105016045559963) (lf 8265105201110486532124) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344076) (lf 108860242059334) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457138711701987074490430) (lf 891797393983979546) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 548871) (lf 70926889590849) (lf 8707601881097975398432) (lf 548871)) (node (lf 87046201075363972919820312) (lf 1135014319756378152) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570810925) (lf 9150359766565317345310) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 135804451029084) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1138699) (lf 3506485) (lf 999889283538616356) (lf 1138699)) (node (lf 11745419427) (lf 1008911878976176192) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 9372062987713613070400) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295670941) (lf 3457393) (lf 8781541988576371720240) (lf 14295670941)) (node (lf 105015240155279) (lf 1116978479159509020) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 720654009127665678) (lf 1695823) (lf 1695823)) (node (lf 8657952817) (lf 7231970430594467725324) (lf 8657952817) (lf 8657952817))) (node (node (lf 10805813403) (lf 878307490654584856) (lf 1071977666184069212) (lf 10805813403)) (node (lf 516147) (lf 7084252369413516525592) (lf 516147) (lf 516147)) (node (lf 16711868569) (lf 14899634270) (lf 16711868569) (lf 16711868569)) (node (lf 2039993) (lf 8781541969884674048014) (lf 2039993) (lf 2039993)))) (node (node (node (lf 1335443) (lf 3358983) (lf 8191201133424225517600) (lf 1335443)) (node (lf 123705863938193) (lf 1135014320024813612) (lf 123705863938193) (lf 123705863938193)) (node (lf 103916399599773) (lf 8412724196293774934056) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313249) (lf 7231763262812585050120) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 112711552966797) (lf 3178821) (lf 11812208688) (lf 112711552966797)) (node (lf 11342766217) (lf 1135023663659057236) (lf 11342766217) (lf 11342766217)) (node (lf 6778691653) (lf 2023475) (lf 6778691653) (lf 6778691653)) (node (lf 7449976939) (lf 1071931485487497224) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429708439) (lf 3375485) (lf 8117459208518689669180) (lf 14429708439)) (node (lf 4362477615) (lf 783718703803252776) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 891811142845382682) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 999876089399083020) (lf 2007251) (lf 2007251))) (node (node (lf 12684861581) (lf 878307490923020316) (lf 12684861581) (lf 12684861581)) (node (lf 2023591) (lf 9297915703657241051164) (lf 2023591) (lf 2023591)) (node (lf 6376087635) (lf 891816085010481203) (lf 6376087635) (lf 6376087635)) (node (lf 9372081034554964132026) (lf 7231862351899992031258) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 8191345248612301635616) (lf 11074117765)) (node (lf 1351717) (lf 864790093830291508) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 9298023798844391161900) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520101) (lf 7231844327605877866504) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7600842271574581174410) (lf 3490133) (lf 120959567364166) (lf 7600842271574581174410)) (node (lf 33538393350157) (lf 1135030260728823904) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489704943750) (lf 891787497708085256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792429613) (lf 8117261023746805940236) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1319065) (lf 107212853870620) (lf 990899678751719492) (lf 1319065)) (node (lf 864788446912544936) (lf 954858788178526254) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1531287651155091524) (lf 846764694902824992) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8389566565) (lf 720654011073822734) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615255) (lf 783713201077731358) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622837) (lf 9297969746852769595420) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 108857020432435) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 8191147086930162090010) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 125906229502117) (lf 864793392365174842) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 9372062976718496792620) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933))) (node (node (lf 792721505079378056) (lf 3342687) (lf 14899216478) (lf 792721505079378056)) (node (lf 130304812884109) (lf 1135043454868357240) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 882803942651101196) (lf 1794255) (lf 1794255)) (node (lf 7449731119) (lf 738667310071709708) (lf 7449731119) (lf 7449731119))) (node (node (lf 6862900449933387776138) (lf 116561319952468) (lf 8781650087062056714310) (lf 6862900449933387776138)) (node (lf 11363716799950966136882) (lf 1144019868133081152) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248672326) (lf 98417297195044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040562678857908) (lf 7305703364793423233038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7010483411371519295630) (lf 878297596123529256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1126004373065261234) (lf 8486511165991677591580) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298154428528259072156) (lf 122052099571763) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140203773386943) (lf 891797397205205018) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1106053) (lf 8658034785) (lf 10738073632) (lf 1106053)) (node (lf 88521357631633) (lf 878300894926897196) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899919687724) (lf 8265006123018195828766) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918371161129118) (lf 5903588682303826657288) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155211) (lf 3522871) (lf 8781641061171104284708) (lf 1155211)) (node (lf 15503515783) (lf 1035933476740448320) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 9298167936022699835476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 8707745983091911983112) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954862087250788484) (lf 3473779) (lf 1071953475720052784) (lf 954862087250788484)) (node (lf 131404458745999) (lf 783713206245113886) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465167) (lf 846754799298174990) (lf 5436465167) (lf 5436465167)) (node (lf 7315529777) (lf 7305793435686459179020) (lf 7315529777) (lf 7315529777))) (node (node (lf 10537361549) (lf 1116999920173121560) (lf 10537361549) (lf 10537361549)) (node (lf 1515699) (lf 6198817663272125448220) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 1048627) (lf 16711950489) (lf 16711950489)) (node (lf 8523833451) (lf 78073916162062) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1089541) (lf 3227913) (lf 8117450185926272122912) (lf 1089541)) (node (lf 123708011454617) (lf 864786795295408174) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 9150368781461153497132) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321377) (lf 8707502788712033533960) (lf 15101321377) (lf 15101321377))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 120958896275516) (lf 7527046286980976582794)) (node (lf 101716168319113) (lf 1008923973604081750) (lf 101716168319113) (lf 101716168319113)) (node (lf 954875284410613892) (lf 693629112828510216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960235) (lf 8781641045777941495816) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261038684137005078) (lf 3539325) (lf 8117459212916736180292) (lf 1261038684137005078)) (node (lf 11215908654132681343016) (lf 783720902826508332) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 990876586591281178) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8191345237617185357836) (lf 2056419) (lf 2056419))) (node (node (lf 8117414157133615939724) (lf 1008913529384468508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543157) (lf 7822194192156302082076) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 990895284127760444) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 96767358402586) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13221798021) (lf 3162395) (lf 999887086797176864) (lf 13221798021)) (node (lf 55528894308389) (lf 963869285632622644) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 9298113870836938735660) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 8781370829800298774536) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 97316511015053) (lf 3473751) (lf 13288603718) (lf 97316511015053)) (node (lf 59927477723173) (lf 1144037463741677664) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436383241) (lf 990866690986631176) (lf 5436383241) (lf 5436383241)) (node (lf 1135037413930598604) (lf 693631317019148300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715631349897) (lf 92368641548328) (lf 1062957272789778500) (lf 101715631349897)) (node (lf 864788446778294416) (lf 837768496401563700) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832804051) (lf 135800424103968) (lf 14832804051) (lf 14832804051)) (node (lf 7852564533) (lf 738668409583337486) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 963857191004717086) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416524441) (lf 8265006121918684200988) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 990900781685899334) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054572732) (lf 8117414153830718210074) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 8707709969688055742500) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1026922978950807610) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751483038) (lf 8412724199592309817390) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845))) (node (node (lf 5570256915) (lf 3506533) (lf 7231970450385677025328) (lf 5570256915)) (node (lf 1062952877965025420) (lf 1144052853146370172) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925315) (lf 98415686582284) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 103363488743436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539877081226) (lf 123158389719136) (lf 1062970465587003472) (lf 8043618172539877081226)) (node (lf 12685090997) (lf 1008923973939626070) (lf 12685090997) (lf 12685090997)) (node (lf 14430134471) (lf 12616958003) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 7231970431693979353102) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843072142) (lf 864783496760524840) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 9298185919634883772444) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 129754385449040) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148553160883421374) (lf 1071941381092147226) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1597573) (lf 116061638510497148659564608) (lf 130852622024736) (lf 1597573)) (node (lf 106113677910169) (lf 954870334929666092) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 6862963506918730334248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 7305541231908302716936) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1206980094170578948) (lf 3522875) (lf 1071946879858491428) (lf 1206980094170578948)) (node (lf 10920724719606218145828) (lf 1135012668542779456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 869298094524989600) (lf 9298167937122211463254) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16711983273) (lf 8117459179931387346952) (lf 16711983273) (lf 16711983273))) (node (node (lf 5838675991) (lf 3408249) (lf 999895882890199088) (lf 5838675991)) (node (lf 1071961176731410574) (lf 954849992085504030) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449862223) (lf 135799216144398) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 8707745985290935238668) (lf 958563) (lf 958563))) (node (node (lf 121506572230797) (lf 1144021517937393688) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023609) (lf 8264852999531353325596) (lf 2023609) (lf 2023609)) (node (lf 136353804877976) (lf 1112496871911751728) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599019) (lf 6051252716781923729434) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3260685) (lf 891800692518862880) (lf 2483134469)) (node (lf 8265006124671624773784) (lf 1008913530592428078) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 7822257251347178405932) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 84671522357256) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593105863866925062) (lf 3162443) (lf 108864805060676) (lf 9961593105863866925062)) (node (lf 12416589993) (lf 1135024766928781398) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 806234502379896840) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 639588118269378572) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805780631) (lf 3441023) (lf 990899676335702084) (lf 10805780631)) (node (lf 106114751783081) (lf 954857688666898476) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 1062947928685772826) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8781650055176219508748) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 1116978478823964700) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543145) (lf 9150359765465805717532) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 135802840023108) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 10335420442) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 108862657576996) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 1026927929504596020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 9298122878036193493036) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382180388) (lf 7231862342004387381256) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 88520417976457) (lf 3195229) (lf 15972810832) (lf 88520417976457)) (node (lf 97318390243469) (lf 1135032463510175844) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 999897532694511624) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 7231844329804901122060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 107214061830190) (lf 1062958370958999622) (lf 1269787)) (node (lf 417827) (lf 864793392700719162) (lf 417827) (lf 417827)) (node (lf 1810645) (lf 11006271524) (lf 1810645) (lf 1810645)) (node (lf 16712114389) (lf 108861181181966) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365609119) (lf 1026907585788018718) (lf 122608365609119) (lf 122608365609119)) (node (lf 1531963) (lf 8265096193911231774748) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 1062958375723958342) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 8117450182627737239578) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740061028098481635332) (lf 3408175) (lf 8191237164420267802660) (lf 9740061028098481635332)) (node (lf 1368103) (lf 1135009370007896122) (lf 1368103) (lf 1368103)) (node (lf 70922862567473) (lf 9371954898024021098554) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705543946405) (lf 7305703361494888349704) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403111059) (lf 3359083) (lf 8117450194722365145136) (lf 10403111059)) (node (lf 61027123601455) (lf 774704907478728732) (lf 61027123601455) (lf 61027123601455)) (node (lf 8634058124478226382986) (lf 1062947927746248716) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1076488969238724782) (lf 120955675049996) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129505521691) (lf 126456924602470) (lf 1071978764487606352) (lf 51129505521691)) (node (lf 12685058213) (lf 1117015862554853472) (lf 12685058213) (lf 12685058213)) (node (lf 14430036119) (lf 13289021510) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 8117450176030667472910) (lf 2023639) (lf 2023639))) (node (node (lf 35736342749213) (lf 963862688562855976) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504365) (lf 9372062967922403770396) (lf 33539064504365) (lf 33539064504365)) (node (lf 105784551419033653416149022) (lf 135805658841168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841345) (lf 990876589007536154) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 548869) (lf 70927023611969) (lf 7305649331493499338784) (lf 548869)) (node (lf 35736342732825) (lf 1116985075893731368) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860061) (lf 7822194193255813709854) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025097375) (lf 1071977665580089436) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 756688309476966532) (lf 3391797) (lf 8117459195324550135844) (lf 756688309476966532)) (node (lf 11745435815) (lf 954870336271843392) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 9298167925027583557696) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911075) (lf 8781442887394336833544) (lf 16040911075) (lf 16040911075))) (node (node (lf 12147990681) (lf 3285391) (lf 8117459201921619902512) (lf 12147990681)) (node (lf 91277957943850287122137102) (lf 963856091828633628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 135799082319884) (lf 14832738445) (lf 14832738445)) (node (lf 7449976913) (lf 7305703363693911605260) (lf 7449976913) (lf 7449976913))) (node (node (lf 51129505521677) (lf 139647641542782) (lf 8707863122861712195676) (lf 51129505521677)) (node (lf 466995) (lf 1144039659342381156) (lf 466995) (lf 466995)) (node (lf 14430150809) (lf 14764703795) (lf 14430150809) (lf 14430150809)) (node (lf 2040053) (lf 891790796914212878) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8191147090228696973344) (lf 1204363)) (node (lf 106113677893785) (lf 1116987274916986924) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 8265096200508301541416) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329633) (lf 630578723212591112) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 95117487743109) (lf 3408193) (lf 120958090969136) (lf 95117487743109)) (node (lf 11342766245) (lf 1008922877850550356) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 16644882600) (lf 990866690986868744) (lf 16644882600) (lf 16644882600))) (node (node (lf 10671546515) (lf 3539321) (lf 8707746011679214305340) (lf 10671546515)) (node (lf 3288719405) (lf 1134993977180651550) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 846775146571595802) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 8707754992490189996044) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638221) (lf 878296495806578716) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564823) (lf 6862945485923151052828) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 990888681219186736) (lf 6241869907) (lf 6241869907)) (node (lf 17114816699) (lf 8117288053041151606810) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 1062937480238071840) (lf 11074084997)) (node (lf 15235063971) (lf 1135014320159031342) (lf 15235063971) (lf 15235063971)) (node (lf 7084401006900703232156) (lf 9371783753541599313964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 8781343808202534502408) (lf 15772442787) (lf 15772442787))) (node (node (lf 6420178585566483398790) (lf 3375445) (lf 130855037943876) (lf 6420178585566483398790)) (node (lf 33538393350181) (lf 1035951072684589152) (lf 33538393350181) (lf 33538393350181)) (node (lf 963883583311200390) (lf 846775145363636232) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389501029) (lf 7231817308207136849932) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893321) (lf 83572548526104) (lf 8191345268403510935620) (lf 10268893321)) (node (lf 106114751766673) (lf 1135001673762045996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287651155091538) (lf 10737836064) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131109) (lf 693632413309550606) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 756691608145297438) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 7822203199355556839452) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294557) (lf 1112518863486812228) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 7231916395095520575514) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10134560903) (lf 3326241) (lf 130852890460196) (lf 10134560903)) (node (lf 125906229436579) (lf 1135014320561684532) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114341567) (lf 9150620983040286703660) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 96766150443016) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 720655664502898824) (lf 3211615) (lf 14764998748) (lf 720655664502898824)) (node (lf 103915460010125) (lf 1135033563021803622) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925325) (lf 1112479277309526028) (lf 1925325) (lf 1925325)) (node (lf 8523735143) (lf 8781370831999322030092) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590957988797898440714) (lf 105562781081664) (lf 8781641079862801956934) (lf 85232590957988797898440714)) (node (lf 1466515) (lf 1008911879311720512) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 891802890870874148) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592731) (lf 1144001176099864606) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001394393243) (lf 9298122869240100470812) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265136760400524181660) (lf 135802974634054) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457101795695841518534718) (lf 8117459189826991996954) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 8658067553) (lf 96767761055776) (lf 286739)) (node (lf 10625756967207516225564) (lf 1144006673658003496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 9371720695450234617886) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 1062971569863491678) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 106507) (lf 3522869) (lf 1062939679261327396) (lf 106507)) (node (lf 15503515811) (lf 1008913531800387648) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 9372081002112122585152) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015))) (node (node (lf 810733705035399300) (lf 3482023) (lf 990888681219424304) (lf 810733705035399300)) (node (lf 131404458762415) (lf 1134992877669023772) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 738668407637180430) (lf 5436465223) (lf 5436465223)) (node (lf 7449747505) (lf 7305757406889440149516) (lf 7449747505) (lf 7449747505))) (node (node (lf 88521223397517) (lf 1008889888743620632) (lf 1071978765695696990) (lf 88521223397517)) (node (lf 417831) (lf 8264843990133075312664) (lf 417831) (lf 417831)) (node (lf 16711950549) (lf 15839158380) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 891790800135438350) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8781496943784004911136) (lf 1597587)) (node (lf 123708011454621) (lf 1144008872681259052) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021037) (lf 9298167911833444024360) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010214945) (lf 639585919246123016) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 107764756545596) (lf 6346382602072256233604)) (node (lf 101716705222821) (lf 1135023667417153620) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910645915652) (lf 16576544819) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 74775381278728) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429642887) (lf 3391869) (lf 8781541995173441486908) (lf 14429642887)) (node (lf 3288703017) (lf 837761899331797032) (lf 3288703017) (lf 3288703017)) (node (lf 794705) (lf 1112497969947000858) (lf 794705) (lf 794705)) (node (lf 2007219) (lf 1062926485121794060) (lf 2007219) (lf 2007219))) (node (node (lf 14832345229) (lf 954848892238331932) (lf 14832345229) (lf 14832345229)) (node (lf 2023575) (lf 6420241642551826022428) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 891816092325429308) (lf 6376087579) (lf 6376087579)) (node (lf 2072701) (lf 738675006653104154) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 8707854082677108604960) (lf 13221601413)) (node (lf 29139809902627) (lf 878307492533633076) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 7305631303900850290696) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7600842271574514024582) (lf 3359063) (lf 122059079008326) (lf 7600842271574514024582)) (node (lf 59927477755949) (lf 1135030264486920288) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436399685) (lf 891811141637423112) (lf 5436399685) (lf 5436399685)) (node (lf 13429788191944845590572) (lf 8191048000041778364428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12416393353) (lf 86871083409438) (lf 8707863109667572662340) (lf 12416393353)) (node (lf 797232803100295312) (lf 1008901983707070510) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804051) (lf 891800691847618592) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 8781370833098833657870) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615247) (lf 878297595452440606) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526441) (lf 9150422815860589019164) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 108863664291910) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 8781442897289941483546) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 792723699739787300) (lf 11208351879)) (node (lf 125906229436549) (lf 878307492936286266) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 9372080991117006307372) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 9127460872) (lf 15906676901) (lf 15906676901))) (node (node (lf 792721505079361672) (lf 3514795) (lf 130857722298476) (lf 792721505079361672)) (node (lf 846773498580074636) (lf 1135043458626453624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925327) (lf 1112496869495832588) (lf 1925327) (lf 1925327)) (node (lf 69826438324271) (lf 8117306059743079727116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8043492070650799079562) (lf 117657408987222) (lf 999907977518104646) (lf 8043492070650799079562)) (node (lf 11363716797751741530148) (lf 1008922874427998292) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104422856248672278) (lf 135800692539428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991351) (lf 792711605111881742) (lf 991351) (lf 991351))) (node (node (lf 8191075032088930599054) (lf 810740301231980584) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 9150593952646429409308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976408625308) (lf 122057803939920) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443678942) (lf 990876586591518746) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 8658034753) (lf 120957017227296) (lf 1138821)) (node (lf 106113677910173) (lf 878304193461829676) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919687708) (lf 9371954882630858309662) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9371954918370892693662) (lf 76974940848136) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1171595) (lf 3359035) (lf 990882086565675044) (lf 1171595)) (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 869299194305118368) (lf 9298185950421209350228) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16711999717) (lf 8781532959386884407304) (lf 16711999717) (lf 16711999717))) (node (node (lf 954862087519223940) (lf 3539315) (lf 8191345257408394657840) (lf 954862087519223940)) (node (lf 855780697969049742) (lf 810734804009386014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 882803942785318926) (lf 6375989319) (lf 6375989319)) (node (lf 8657707057) (lf 882782498147827724) (lf 8657707057) (lf 8657707057))) (node (node (lf 12684861595) (lf 1134990678310223896) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 6346391615862070296604) (lf 1564857) (lf 1564857)) (node (lf 136354475983060) (lf 1466496) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523833403) (lf 8781641049076476379150) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 872488965) (lf 3178765) (lf 8191237162221244547104) (lf 872488965)) (node (lf 123708011454609) (lf 878307492130979886) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472885) (lf 9297942734051098345516) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 8781289765007005958152) (lf 15101304993) (lf 15101304993))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 122058407919676) (lf 7527046286980775231620)) (node (lf 12416524453) (lf 1008923977362178134) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 806229004821676040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726115) (lf 8781713103371979554824) (lf 15906726115) (lf 15906726115))) (node (node (lf 1261038683667218440) (lf 3359103) (lf 8191246189211708604484) (lf 1261038683667218440)) (node (lf 97318524526761) (lf 810742500590780460) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 990890334647713818) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 8707854071681992327180) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 1026906486276390940) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 7895981168451274506268) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 1062952878165819452) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366109) (lf 103364428267546) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3195163) (lf 96768029491236) (lf 1105927)) (node (lf 55528894341157) (lf 1008905281906409524) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 9371900847131911159852) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382426180) (lf 720650715760164872) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 88520417992841) (lf 3490135) (lf 14764703824) (lf 88520417992841)) (node (lf 59926403915789) (lf 1117018061242564708) (lf 59926403915789) (lf 59926403915789)) (node (lf 180325276221448) (lf 990890333439754248) (lf 180325276221448) (lf 180325276221448)) (node (lf 1135037413930598572) (lf 6051252709085342334988) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10805780617) (lf 107213659177000) (lf 1071964472044535876) (lf 10805780617)) (node (lf 1466419) (lf 864790094165835828) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 990879885126164512) (lf 14295916741) (lf 14295916741)) (node (lf 7852433461) (lf 8707601871202370748430) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326807) (lf 963877533244899358) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622825) (lf 9298023790048298139676) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 1112510067527876678) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548160517701820) (lf 8781496940485470027802) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7305658333200028598407) (lf 3506473) (lf 7305793448880598712356) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 1035935129162006586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 9298167915131978907694) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 130851011411976) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1237139) (lf 3539301) (lf 8707709976285125509168) (lf 1237139)) (node (lf 1062952877763625100) (lf 1144052856904466556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 135799081926668) (lf 1925339) (lf 1925339)) (node (lf 131407143362735) (lf 107761535320076) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1286173) (lf 125353990381668) (lf 1071977664975962192) (lf 1286173)) (node (lf 12416622757) (lf 1144031962760986710) (lf 12416622757) (lf 12416622757)) (node (lf 14430134423) (lf 13154803780) (lf 14430134423) (lf 14430134423)) (node (lf 2040055) (lf 7305757407988951777294) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140077751713934) (lf 878307491728326696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 9298194926834138529820) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 135805524607056) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 84670985928730) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 10738466848) (lf 1138823)) (node (lf 106113677910161) (lf 1008900883859898412) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187765) (lf 7822194198753371848744) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 630578719991365640) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1206988890263601156) (lf 3277117) (lf 103365904662576) (lf 1206988890263601156)) (node (lf 10920724715757726105608) (lf 1135014321366990912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 565315) (lf 9298185957018279116896) (lf 565315) (lf 565315)) (node (lf 16644882660) (lf 8191246156226359771144) (lf 16644882660) (lf 16644882660))) (node (node (lf 5838725143) (lf 3424633) (lf 8781713125362212110384) (lf 5838725143)) (node (lf 8781505959783715618958) (lf 963857191340261406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 806234503587856410) (lf 6375989263) (lf 6375989263)) (node (lf 958515) (lf 8781532961585907662860) (lf 958515) (lf 958515))) (node (node (lf 121508719730843) (lf 711654512359882780) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564851) (lf 8486213928416270598172) (lf 1564851) (lf 1564851)) (node (lf 136354475983000) (lf 891809487940640816) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599003) (lf 87971265249306) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 8117459193125526880288) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 1026916381881040942) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103915996946589) (lf 7896044227642150830124) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 7231817306008113594376) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961593105864873598986) (lf 3195211) (lf 13153992772) (lf 9961593105864873598986)) (node (lf 11879653513) (lf 1144031962425442390) (lf 11879653513) (lf 11879653513)) (node (lf 6912925767) (lf 9127223304) (lf 6912925767) (lf 6912925767)) (node (lf 1941613) (lf 8781289767206029213708) (lf 1941613) (lf 1941613))) (node (node (lf 10268893321) (lf 3473791) (lf 999906875724660804) (lf 10268893321)) (node (lf 97318524493969) (lf 963864887921655852) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569875) (lf 1071955127940530202) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8781713105571002810380) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 1116999920441557020) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543129) (lf 9297933718055750565916) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 990899682174271556) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 120956614574106) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 11006509092) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 1035926879670681652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 15906676963) (lf 738665111048454152) (lf 15906676963) (lf 15906676963))) (node (node (lf 97316510998665) (lf 3277149) (lf 1048656) (lf 97316510998665)) (node (lf 130304007577765) (lf 1144039659006836836) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328519692063621130) (lf 1062947927477813256) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413527748780) (lf 7305631306099873546252) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 32437673631771) (lf 98965711314996) (lf 1071965570347958342) (lf 32437673631771)) (node (lf 417811) (lf 1008908580776837178) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 12013830180) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 9530114062) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 1116979578335592478) (lf 87421577519247) (lf 87421577519247)) (node (lf 11585104751533025091634) (lf 8412670146501176623132) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218701) (lf 1071965574978715718) (lf 139103322218701) (lf 139103322218701)) (node (lf 70927023726687) (lf 8191237158922709663770) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 92919001391241) (lf 3440943) (lf 8707745998485074772004) (lf 92919001391241)) (node (lf 3154452519) (lf 1135014320964337722) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 9298113881832055013440) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074083391570215076) (lf 792708306576998408) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161207443) (lf 3391851) (lf 8191237171017337569328) (lf 14161207443)) (node (lf 61026184060943) (lf 783712106733486108) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 1112518859728715788) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696787118) (lf 129751768203276) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 33537051025421) (lf 136349106659448) (lf 122054381387856) (lf 33537051025421)) (node (lf 134702859460773) (lf 1135030261064368224) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631447) (lf 655411) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 8191237152325639897102) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793629) (lf 1008898684836642856) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504349) (lf 9372080982320913285148) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 8590590003) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083961) (lf 8781650062872800903194) (lf 8658083961) (lf 8658083961)))))))
set_option maxRecDepth 524288 in
private def p36492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c21b843b00f6257c138895904a2397a91ac027003e15ec91c51fd812e0e846688317068247f2918c01f09e200ac3bc84670fe6476c3f887870f1a48ac27480170d2e1a1c37a868f096e48c491d92350a5e373c2688dbaa46b13a400b802b096e48d291dc027003e1d041d885732473075c0985231901e025c04a849b092e039c1a7843b130548b691587791592167c4c985a10d4e1aa440787670a6a18fc297807b15da33443cd8740a457007c00b8086a453214409c84670132025c00f801707a248a40a38157010a07b424d8497068e0d04918922d1592203c91552318ef213ec27887f30fea1ce490d86fca45700a400b89df144e2bb421b843d14c209c44de825103fe400a914c139244a2144233877912fe163409087f30f3625cc4078982a44b025c04a823101cd048627c84f10132025c0158029003e005c3088121043a07b2428c139012e025442882350b2a47ec073897ea4371a3c1d84851803e005c0438139012e025442880e712fe21442338027002e1e342c7849723de044290cc095012e039c4a351ef804e005c21a811490a308dc117897f004e005c10dc58f022104e690d9225043648a431a863724561e1c2c7858923de04e403d877913164864408834d2446265a09cc32303f21de4918881113162a1454483c10eea04742998139109a21444178827119e21d42b882a1097e09fc54a8a350dea11c43fa5231a47248c41aa5239804e005c91bc22d022148be3bc84710fe61fd439c830b076147be04b809501d247ba915c7791532264c3548333102201ec576879b0ec21fcc3e884710da20d3473352298466489e2ca897ea44b007c00b920382ae021a10dd2250f3648843c3921b0ef213ec27c84f109d2489c914834d06a6488c10d87f30fde0e7c37e86870e82153c65ec1a50bcd086e91284f909e213a40158017043632f4239823d0c22178c2bc84b52456206c901898ea457262c901c07b240532f6912879b0f0e1e343bc84fb09e200a400b87f10dfa1a1c34b868f2456153c3a0836104ee32f440d8a91149a09542978d6c997b0d844c78ac314ae095403d8cbca45713a400b802b096e16642bd83b1245e206c4c78aa524562b0a917c4e9002e00ac25b898b150a2a44915c4ad00f63322914d2250f361de423887f10fe61bd4185922b0f1a13e427884e90056005c10d92291036263c91786110b0a15e42bd84b5076201ec91accd1199248ce2678ccea45f009c00b81d7042a0ec41b0810ea4531e34546898b152a13c400f84c90a5e01ec6688e9b076212fc2bd8a88843713e4278821b0b1a1842913c097012a03a4915521b8ef2489c238921b244248943cd87f3245248b627c84f10132025c00f8017010e051c2c681ed0c2148a604b809501ce48a404a809701ce259a90dd227012e025400f8017245a48bc3c687870b2a162404380e706aa486c4b388112465486e23887790fe61ce490d5233812a025c07386312463488c4c1522f88e21de454c881115da1e6c3f886f50d4d48b604b809501d648b2913d22706a648ac916c97f23df13c4274802b003e005c2ca858f0b1247bc4b384b5098e0ccc8fe8e7f1cfa133c73d522b92ce48a640d8972a44f025c04a91fb01cd4896912881b101e2a72912ca8d10222b32911c79b0fa20b8c3ea52219532206c564521f8ec218fc3bd84fb09e200a400b8341068e1bfc34a83a1074a1d0424b87c5086e4876138867ea437026404b8027003e11c43fa81f3061604c41d8521993162044402899713361e6c23887f2a42f1dd437484bf0d094856417887b0609484e4148852a42318340fb520f89aa4822906c3630ef21e9c3a0520ba0ba0b5c8685207a40e42fc904c4d12195481e26a920589a642f2901ce6f1cd6133c7365201873e1d028ffc361070947be00f801723de02128fec07b128d47ee00f801723f3054404351f7812a415e82b90a905ae3bca8fac2d9213d47ce22c91f18f260f7e1ad83dea3df021c04b809501d2055c07551ed9272233a8f5c79b0fe10c7604a8e1d063a396270ece1f1c36133c70e431d85ae39d218dc31b074a0c728f4c637029a069412051e7848a0a5a3edc5b702dd1f5e3ed87290fad47961b187a107e112761b183ea893312741cb8498a3c715942f351e188ce1fca8efc1a123bb025402580b0a3b715e426351d9812a0bac284804d0165240e48188b1923222c28ebc3a509294756283804b035e02c28ccc04f2331132625284c8a3a70254027850301651f9616e80b2860f1dc422f87e5060e24fc440c90f110147461b381272339048609181210c2213e401951cf812e032a8e6c0970192032c0428083025a11bc1ea919ca3970f1c24b51c9907a471e48388dea38b1d843a051c38d6a13f2436c8eb10d947062dc8740a37f0bfc05e51bd8b7a13f2435c03d10d6027a8ddc7b90d9d027e047809e817b024405e51b98046006c8dbc2bf010946d61e8849a917324a445c51b388c60c828d8c03100461a3426451af80c202f28d6c2b9010946ae239879b233d46a641b88439252210a0a1c1430761469e4948854a34b215c4958844a3472414475883e90d7097441d891910d54686299856ea33f1de430487f2a33b1dec14583b0a33714b406751998a0612da8cbc7790dea0a4c34a5195857a0aac1d85193876a0fdc24246838c7a1a0a3c0c76f0f01) (ReplayFast.packedGroup 6 0x4da492c7ff027104ee448813902761ffc4cd477f8bc208bc8fe413b827601ec929413b82720f1451a8e5b004e005c3bf813b24ae043c0888137086e0f1c2c1849708ca4982429c6190c7104ee0fc813a8eff04e41e2876f10a620a4492877f0e921e123bfc89102721dfc90852578bc247f23bfc8531052249409c83c5146a224472d877f0ede1d8c2ee87ff0f0a1d2c3548a6906c210dc1e383850cde1f5a8fec099012a47f2929c89102721ffc50752118ffe2ac251ac891027228d43ff8aa0946b205c09c48919cb6009c00b8891146a17842ee8110946b04e44488817146a27d49378027002e10f4536c437021d28d609c8e5b112228d431a8609102e484454e926f131602649298a4d088610ac4d58a6d248f07ec923525387ea009c00b83692486043c2228a18a4231e6c013801724a61d8c90887d5087a043a929c027002e49bc21e8110946b1e6c3bc91e10fe6113c236847308e22a749298a35102e262a929c81713e928d608d83c524a61d843ea87d10da20d3440b83f5146a286493892431356110c52652538ede205c5368a3515220d6c13f874724e92a7640b89d294cb24e448d4891912204e4522c809102e2a72505c3c30ede495a487c90f10e9224609c8a6511222024515489188ce396c09c8891132e494a4f1c8091559265e11b8a45012e0d0424d8399062d22462338ed90272265c1e287791cb61dbc9358809064e29f450589e306b6116413f83931122224c417882510de21fc150830500f21b844bd87f4a4d7119c76c83c50ede260c4b18745080a1e4c22c83df24d6225a92ec099012e18240f74ed981320d8c3d383f2932f265c09c4ec39db23bf40be8ec294cb2994219843924b949de40489c0a4eb0e4c448926b905e246c3c2525d802e009c0874a658272265c53292599012282a4cbc809132d299609c846724ba396c53283c724b2125a930c11d02362752532ca4504fe299440489e2a4bb025c19c831707321252522c809148929961e192290ede29f41ad845907262244417891b07861dbc4048a650e961e1292cc23724a720244c14e5b827249ac92e926124ca287c933879b249610ec3eb87d50eca496492949e3823a046c55d8e5b13c5497609c925d24c5247e490891ea4e711cc2b98610a4bb04e492e9264a4e3026404a8325214e3ed40c08ef2a4cb202440a8acc94fb202453e525d827249ac93283f5086e4974921881514ad497692e8138a4cb2054932526f804e005c3cd87d50ec61d9408a526d8db21d843ea5265a4de49949148a7324da27fa937d22914e627fc04c8095036a49b64d984030ffe20245698acd24861e6c91a8a56a4d704e427c84e9004e005c2ae85e70362069408a925b078e125c2339269902a499e3ff8ad2a4cb08ac4b95213a4262492931d24b24c3205409c525f8e96494292ec81513fd48a604c83632451496e40a924aa4b30d1c4b9525785421e1492ac875121e248a929c0950052005c17786d104ed49461b6924f910e4936411891d0f09492e40b8a8ca493198c13a524782be3e7a922d24314ad400e801901b05ae3b62921c3c30ede0d643a5825124831e141b5923f95da247291ec47303d907ce2ae811683df07bc1d381f2a477082c91cc839246f24ac4314e5b88e6396a91ac7650fa948c63b2879b0fa948b6233849aa45311841f552118ed610dc2ee87d49cb7026404b812d242123ee48788fa826b396c09a484f9262213a90fc84d0269244641789110e4947b68f6884c9cb72bb442748a7914e2bb64988886940f1e9c3f9498f905e22441c94873924221ca47cc93911f125ee04b80950c6a039a09cc139140e263c576897b12a92436487890c95db1ddc2ca858d13fe206c40789f51416119c3cd81210fe525ee4c787870f1a13ec2748097012a48ac07380e915da27fc40d880f13ea282c2338341068e123c3cd897b0fa61a5c36c4aed804e007c2c482370c6e18d411089f5026220449178a0b24460d324c7c097012a283c401880513fe27d42ca922b12aa08dc07341398272263c5788803100a1fe45648a9915da25fc27c84f109d2025c04a802b004e007c00b823701ce03ac91586a70d520f442c8858b096a1504263921e931f025c04a8027002e263c9128e5b245a20149148a8ca45b025c04a8027002e2b4c914c5950b1e48ac91b80e6a44b206c4018aa09cb7259c4028986931f263c2ca8e5b2433261c40189729cb747ec912498f8132025c04a922b1cb64864073822b043e0d1c2458237091e127491488031366276450f898f14e548a604c89c513ce28bc4c78a80a433026404a898710061fe44b989830b1e3edc11785e123fb10f40da4fb7804e005c0884e5b812e0254013801701d2261c4a388030ff225cc4c1858f00f6396c24c822f0221396e0148017086e10ec138895f12b209441978e5a931f057c2018fb692f71de427d84f10052007c37e82970fea1fc491a88518e720ec209cd2292456214409c8467245a25ec4c7807b243247f404c848f093a29cc4b9822b043e26cc4ec815f1c79486604b809501d225ca8fec097012a039c4b9497ba456203c4bd879b132e14bc03d8e6e92f7203c3c6922b08ce1de43f987f1246214bc27d84f10dfa007c01591db23fa48e41a0830b076215ec91a921900f63a6c4bd84bf12dd48e604b80950052005c24a80e9128e)) (q (ReplayFast.packedGroup 6 0x257e143833d062d04ee09d84e909f610ec36c8017086e00a413c843d084a0fd404c895f13c6265c5648a79137a298456b82570d923ec4847815f0c5e277c4bf900c932f20545398a5715860d6c3a5899693c7289c40a8a1e92bf04e409d84e909f610ec36c8017086e00a413c84f1012e02543bb869b13c627cc244895f01d20ab418b86fd23d627e48fb8a1f100628ba4fcc7170e261c348c0495f802e00a413c895f12ee256412b86c912e627d6297908e93e7005c014827902720f3c04b8095003e126c07583a5058627be0a8808293c713c434d877709f6121c19e83490dfa47ac90c496386b21d2c4b149d18af218424e3c157047927162a7874092ff087c4bf499784ae258e3b783bb248125560138017110f053408743d78f361fc4900879b09f213c449192730fe104ee09c813b06c20f243b2838504d609a427d84e90db21f4c3cd8886827704e427d84f909e213a404b802b0052009c09d895507ae1d6434e89c512c6265c4b749c58eb21ddc34d879b0fa6223c2a0857313771fcc49189ab88e21bf24cbc09506860bbc24a8467110d258e00b84e9005612d404c91e509f600a436c82790fa6265c3cd8803145e2b7c5408a6915620ff436484ad224d255609c897b079e258c564880312aa2bc24b1c13912f60f3c014801724d226ac2338495068609e44b1497ba4b648824b1c09923ca04e44bd89ab1592200c4b18af0935704e427d84f124d2205c40a87790f362a341e784670fe2125419e89a38d321bf24bdc9a309d213ec36c8a7914c22b5c4bd8a26934720544cbc4e909f61b645398a571586287c4bdc25707fa1b2483a413b8ec604ec2f187d50fae1e6c4bd8875a4d221d24bdc13909f613a404a869d0db2221c177834312df4894546880515a5221e04b809505720acc074921882771d8c09c84fb09e213a404b802b005204ec443879b0faa1f4c2a7888f12c748841e7895588ce12541a4897e911f1de434d869d0c921b643a0839f07421fc437e8337062d221e0138017021e164c43acac910062bc209dc13b0f3649a209dc76324b61f4c9348139079e13ec27884e90ef2119c3f88495067a0d0c37e86990db104e609c8815027509f63b7874923421e1453288ce8277221c43a827d027604e44ff888f24ce0f44233849707ea10ec21b9245143d223e09c827d2495221e13e813924c604ec118827d027220544b9487584fa499409c438b89d200ac00b8587096909f609d8139071609f2413c46d1db10e2e04c8229012e0e2c0f7858b0b22041c0a888270e921d2c5284827904e1dbc43a89f913fa27bc299924d06b2026404a888711920db42a383f50b8a06d243ac82709e2007c01584c70ede025c04a887513a2294452a811f0a661e1448d891d105e208c46788c9234215c42a485f909a212fc2568a6914be296c31f9197146609fc505832301ca257a43ac76f06b221d444783f524a1223e04c8095036a17142f0876f12c6202455d487586b21dbc04c80950f0a2474411888706da0fd40da85e113c50e2e114858b0b221dbc04c80950c6206d41fa810702a225ec413838b14a20d6492f438b904e1dbc3a488750f0a246c41788cf071615b452a48758e92209c3b7924e905720ac447482787860eec4f7456d86b20db21c5c5f10ede46841c583910e921dbc3c2891d1046221c1b6895e84fb04ec2c8827d135e162c4d881390e92268c1e1876f0f0a246c41788cf029a26ac93b427d827604e413e82350466205c4b3427d8276162c2c8813904fa0544413856d10e9248e3bc879b0fdd21d604b80950c72039c2e2887512de005c274802b096a25ac08f876f0132025c3a485330a8e231c41788cf0ae23d348fe8fa3099e3e922b6c02b09e2007c26385f112f625bc2b6895490eb07f44b3456d802e13a401584b50ada25aa413c13b027216442c58151002e13a401584b5104e25ec491894f0c12265c43a8a8910022afa4cbcab110022a12491c9c713ea18244008a0e90eb17c4278801f0056131c2b6c3c30a661d243b78099012a1e1448d891d105e208c46788c90ada152426884cf1c3a39040bc8e50904f026404b81ef153909f609d83d104fa164400b84e9005612d42c584f1003e131c27c8099004e054408b84372452125c23384650c32209c4fe89f3141e271c0af85f91fbe3fa42688e44904f009c00b813b0b22045c1b083d10eca10dc1c2824d092e118c232846709320c8c0a8858b0272025c04a89970b8a039c4b583c30ede1d243c2891d1246208c41388c910ea151c14e853304fe28ea4cbc4f909e2214a13ec13b0b2204e427c84e9004e005c2f6811713c604e45228139027649642c5827d0ffe1d241e1876f15ea2afc2e789638a661e142a3891d112324c4464427d82721d2409d85910282054c1b092590786054400b84e9005612d42c584f1003e131c3b7877908ce3b641d8849b04fa0c8c448897b132e1fd453e84590dc21e1490a891a9123119c76c925d0132260c4a789630b9e057c4488e42935714cc3b78e5b097e26ec3bd9211133e047c8d085f10bf227143cd91e1102e26aa908c099012e07bc091860903da27142328801135547f608f81c723413d367a684cf1e95396e04c80970ae215b408f85f103de267a492cedf1dba133c770489181323f742688fe6827704e4448813b124a202457a4a35a426) (q (ReplayFast.packedGroup 6 0x2a1603280ee9503025403280d1019129f62518503009e19d425b4a79813229ce07c87da94db025c03280d7019129a607c85bd02dd299662680a916d52986283809701a6297e0d480b094af00dc04f4a558efa1de430c4a518efa1de43074a4d8d1a1bf2522c2b5010d1e263c48740947708942d04859920e21624b7c049010d241618b870290ab2404482892911d6215441f896e94670534517c5610221289e1b383650065287e14d825894331a34264488391d6220a507c0270032142405b4a0b940e0ab41d84a078582053c04349ff80a613fc4af49fd83aa07641d849f385021a0a4efc8eb1209274e28180b68c2f015425c46138c2e13b430949a389de13dc30847f38ef211b450343eb8ef21fca1c2c42f0f421f4a132c363084e0e141f5805104ca266e07c8032932f012425c49878f221dc43fc86eb0fc1233e04a88cf130e3bcc0c090a6930f05dc27c84e9130715742f6496787360e5c0fb49478d1e0a5a467c0991f69231646284de914f18dc2f5487587a6119c24a4835923220d2417c8a70ad90e2e856838b03f220bc09d8982905f025404b80ea89e315740da438b90ea07e404a809701d625cc4b3838b128e080c46789968717261c4b38875012e02540fc80eb12e61ebc27c84e90242161c1c585e512d61724417910f21fa1354740412189f213c409084670c1d261e0fc8099012e07bc4cd899692cf21d404b809503f203ac4b98967102642b243ac1f9012a025c43a898713a6266c4d181f909f213c44ef849b08ce18644f989fd0932025404b80eb1296160c8f749fd83f2025404b81fb01d6251a4f9c9a309f2274c4cd84f103f2277c24d846713c7162c30c49dfa15a0f3c09c49d39346265a4dec46707a6126a1f0c35b02be0f824ddc35b07c1268e0fc809710ea0254467898781d6259a467c099012e233a43ac1f9012a025c85687fd10ea4974075898690eb21d44cb4937927224da43ad0ad101a06dc0fc8095012e03ac9138874932f07e404a8097132d266e04c809713363f340dc8f709337026404b81bb03823d0a4cbc0eb129d264e2d781c702c5262e1d3849a92ff08bc24c497b84561262444c889013d25be04e800302c522be49588ae92bf156425a48cf88ca126c1cd81ec912f469c41b488f8aba179a444c841114622da43ac94f0402251a417c017003e27ba414c939112d209623783168eff047c13e4531885647921ebc88907be209444c436d830238ea103c027002e0534088413b827604e427d84e9004e005c103877f06da1d8c2c885dd0a621f543eb873907ae043a3a9c46312bd0f5e1e783d7070a09a436c45318efe009c00b8a6c87af1d841e78361086e09ac1c2436d8272081c1e7813b0efe009c00b8fb7046a045c1b08765086e0e141598498840f081c09d813909f613c4274802b003e005c1b689d323562a843ff8a990d36163c2c4869d098e12d454a86f9150a2a2454884bf0dce12b489c436d840e04ec09c84fb09f213c42748097005600a4013801f002e06dc1b68a990d36163c2c4869d098e12d454a8a8515120f5c54884bf1542186425685f9226d0db6103813b027213ec274876f0ffe2a843bc879b0a621d8c2c885dd0faa1f444c583f5078a1d4c31a836d0d322a4436c874708821e1418e8a4c8ea7160c54484f1003e00ac26385910bba1d8c3e887d509f613a401380170aa61d4c41486d90882043a3a9c6990cbe2a543a084bf1af914c63cd877909f613e4274802b004e2a142988a890a82047c3a985f10c6209f41dd8a4d0eca1f543e884410db20d84411c65f0e811d4e5428531151214cc015802709f215043a4876f06da1d4c34c87651522293425683bb0f0a208c48e45318e921e6c3bc876f0b1618144c587f312460db41e283a70d1a1a643c285811522247429884ad1047208c4648548863b48fc2b64207827604e440b8207063920a627d84e9013202542f081b50fa21d0e22286d8840f1e6c3bc84f909e200ac013801f040e1d8434e869915c613241b686310c0a1f4455c865f097e35f43a085530a810db63cd877909f613c44dd420789f613e427884e9012e00ac0148027003e0f5c34d820723b61a344914207904e29e41ad8ad709d2005c01584b70f36081c39687430ec61d945548a61095a0fdc1b687790c0a1fcc1d3858086db2aa455c853306da223441488cd0a910db61da836c840f2b5c3cd84fb09d220bc2c885dd0b06264c3ea87d115720efc08e83f50db211042228a61137a1d541038135826a15b2417cad70f361de427c8099012e00ac0138aa9095a20bc3f9875308e615044ef858b1326080443a86371e963e8c0e3903690eb13ec2748027002e1f543e886d908820452417c4fb09d2009c00b86310faa1f4436c8441088a045a3a9c79b0ef21fcc491839f0d0e1d021ebc79b0ef2192434f87590b1e16242a0888f0e821f441cf86310fe50c764028817027604e427d84f109d200ac00f801715e21a6c2ca858f0b121a7425b84c90df22ba44cd8ab1157e2b7c3b9863d0ea614cc25f811d095a15c489c88cf0e0a20bc4788656827704ec4b7801f09e204e409d897b0eee1d6434d84c9005613ec014869d0c9213a400b84b7012e0f5c37e8471050e0c5c15982bf066e1b6418e8a1f1036286218ed207063904ee09c813b0d3a21d427d84f1012e1de423391eb1346) (ReplayFast.packedGroup 6 0x16942e9414382aa050a45bc8b7258b210404e52c38afa04c2960c66f04e94afe33786d8a57b012495dc56109694ae641c809ca56f1d8c3ea52b58a0219b436c52b3809a0b7405752b180d6020a093c127025600ca957c8430175216642c884901754ab646588a6a557008404152a98e7619fa953c68d098946f629491bca54b01ac01952a38b0e131a950c57909894a7e088876904da0f2c8ff529d82ae022294dc503009e02c294cc059237d473612391cca52f063493f52958c6a1842949c78715e94a462b484c0a51f0c341f6528d8b4a2312945c24500654a262d58164a50f1a3c37e528589ba175233ec18d14e519a6334867d0e8149a60289268a503469c2d5928102c54a0e1c9893ca5030044416527f81f205ba928c48b24a149f601b809ca4af13fc0299256a4f746541a94a4d8a4a293293cc059017549de9288080a4eb0b4452b527386220332938c13d02960ec28edc525098d473633191a18d0e19228c9c0db062214b40664ac980b202f255dc52700e2033a539c0f90221282e15c8086940f1e9c23683ec93e70bfc8d74993838e245c4a1c009017524e603888aa92630aa415d83b0925f149c03880c892570114505492980ca473242ac09310a924860228a06923314a456449178126264a48ac77313e5244e29191da8fcb02543f246838ee61a0a342c7730d0912be24f84ae87c70d6c1f1456f8eea15ba47fc77523411e0e3b787828f0b1dbc3c245718eea15c23f1c7710fc51f9e3b887e68fc31dc43f044c1894213020b0c09302c1059e049816682cb024c0b241638126058a05fc091017d0dc61ac837086d70d641b5436f86b20dba05dc091017523f62289192813b023c04e40a1811e0282051c08f014523be0c68a7291970d8c55d48ab8a4a286244ec8ab113921e6455887891832484460439392420e4a418c9211061228e49088ca90b7228c42d484b9146212a449c92b112521a64958868904323bc41048d791de235a466c8ef119922ee47788ba917b24c445e48f3926224ba475c93111e51ace49c86b280c724e4031487b927221ea42ec93910b923964758942914323ac45040139232004a416c9291059207e494881e918724a44724725922e1c92460c9130e4922fe48a87248d6723f435948bd91fe1aca26fc8c109bd224e45f84de9067230c26f482d917a137a1c9c8930725018e4168062906320c403148219066018a009c8210025207e40f8012a3d7063c05884e502dd46be28d8091235d265e251899693a702544e9498788be261a8f0c77923d5185e2518616a3ab1de48f047db81321f6a0b8c09902e105b604c816c82e702640b94175813205d2266c4a50999131625284c4818f025c063519b812e466a067c097019d1fbe3bc87ee87e70d8c1f943f186c60fc23f8c7790fe105be04c816e8a83129c2a040b5812a02d205bc095016d02be04a80ae896b128c25a47f58ef21fd234ac77b0d29132e25284ca898f1294263464989521922259c4a3096512ee25184ba8973128c25c44b7894612da125c365049546c629291b0819b025c06640c9812e0322059c095016502c604a80b08b031df42c040cb8a5a032a4ffc4a313fd466604a91d4920f128c8cc48e9920e23a2937c0e300d649ae0a48045010549a61d8814b06ee043a933c2b304e9499631b91e2a4c7149427e52218b6a4882930c4a513fd478e27f91e2a4bf18cc4e8c52313a129ce04b8a72a4bb138427685e6a4b70c241d852598cc219c43a052578946156425d52538a5a0c4437e524582924912928c491249548de0719236a49f014413a524b80ce492a926c48b061e0d4a920c0dd2481492e03483b0a48b49140884a5f812a03842838a5ea48b00840405241812a141c0d48043016148fe16b9058a46f055c045c2bf0113022400a808aa4531d843e952278f72175213dc2b7076109ce13d801b04e5032e04b806f0626032a249c493078e0f4408745378a6e170a912c1df076148862d987409f4b0b041d84f4d9f4a06147a64fa59dc205fc7d24895872622ac44a48579256215a90cd219030606247d25219a08605ec7f75215923e1e0246ed23711b9484e35486a70c7e1a52908c7590fa53f5602382b904f53e8638a90d09db71c4c38a916092bf128c27f804912bd3b167d08edb1d8a05f47884fa19f4205e40c38fd49f4340ac0c08fa0907324ac41c520189061ec45b551fd894e13f28fbc4a300aa12da895d1250f6244aa534c09914d1237e46f890711653b3e8fb8f3503063b3a8fbc17f03163fe2539c1cf14e53e9e3d283ea9dc70194022808087df0d8c23583ee9d833b040c2817b03123b32760cee30316060c7604ee39dc605fc7d351ef815225a2893c62d0ba940361cc83189f9b14d43a0488f8c62223a532ca6517ad3ede025819501f2045a7dac12308de07b27b8c02304e93d360bd8eca9e97150c2f64f43907a3b66432821291a724844694e5b850e0c621f6c36307d9391603280d1239d38ee032804301a20212433c8a310cd2bd635e86bb0e812bc623d820e95d3128c02484b695c70bd459d48c986ee0ec2427c84f11912b5e099811095931fb430a4abb8f420fb255cc4a90e812ac630f85d495530454550c36904c12a761e7849495330ddc08a4a958a86175a44fc907113d2106451884090cb241c4324a8d92562372544c5b10c29)))) (q (q (ReplayFast.packedGroup 6 0x20daa2ec64b0971516e4a18162a8b3010c06e8082a8af47242e954558b4a144444945ef8b0a131a2f4c5e909ca17baa29c46f063151460bc82d101410fbe3d083eea89f00fc9f8544d81060214143815aa72f010c9cb544b8fbe17faa24c0190161511e247835091bf237c2eb544582961244120538183be4e020a7c14f28870dd408752df81c64b7aa20c181287f00fc04e543d8a5a473a9cbc509272d50ee2968e44a873021c2c684c68dbf1d1c3c046d78dae139c36f54378f3650d630291d4a86716f40b8428d8066289c14683b08f3b1e743cf84fca863117c3f0542f802a008c13c542d8a0e06a42f3542b8f361f42a14c74b0f0926ee3cb89baa84f1d3c2e787bea84b08bc21a8496a84701c429391cea8431e443f043ef82d20fbaa0fc6b50db550763cd83ea9563169455853cf8122071c2d793cf0175506e2d8852909f9506601e82d7013d505e000809ca82b18742d285faa8270b7405b53a1a74224caa08c7af0bc9503e355940d8f5e1b6aa05c711217550262a0930e8fcb01343f254079346183c23987f09117243c4455399a73249faa02c0db03b608fa9eec5b127b9500e27b86d8a803064c2db85e6a7ff0bec8d753fd89ee179a9fdc04b035e02da9fcc54f0ab64c3a9fbc5bd27eb065493f53f3806e4fc60c3809ca7df06a405a53ed831a074c93f53eb8eee1a82986c6df0db21e7498653e98cda495a984c5bd26114f9e15982df06a94f96009883aa7c714ac0ed80c8a7c303848ef53df837202ea9eec52b0c214b362d58892a327076c8c94a4583b64b32322c12d006605cc322828f08d6092c1d8814f14894f6e28f81c1017d4f6642193baa7af008404353d58b7a07d29e9c0df25654f4635a86fea79f212c4624a6983ca29a29e6c4ed018a49fa94fc04f253d4ed63b493b4a797035495953c987da1ea427e53c7826604529e2c1e901914f0e0258503257520ce4ef8832a78316ec27e53bf8082194c25753bb80c24eea9dec52101754eee28d80baa77315f42634ad78a862b5a9dbc4af0a864da2447c5b1035e223a94fc0f91f6e4a7c4e953b584da47fa540ca8108de39129d9c5fd0ad2131a9d8c2ff017d4ebe0b9932b02dd4eb615c82769253149c03584c91252131a9d5c06b27354ea603588aaa37f14848df53a78a0e067405853a58f6218b42ec53a387761e0a9d0c87305414dbe9b787daa73f17ac2f387630f3a1d029cec07127371294489446d8f4e11b43f8539988d605ca5bdcb75097e2dea9cbc0df26870b940594677838218849a146658cca19dc3a0527381aa49ca9cad2c7267a4e4e42588e2a723146c0dc9278a71f013c281938d8ab212d29c5c28f0c8a092a9c0c06501b2496c4989380a71318c42f25387836e49fa9c2c36904b14e0e1d89381829e3b8a7d2c2ad1f49056e0ad81470761496e064925b239d4dfe2568a92a6fb0c4c18a83b0a6f7155498753798c62179a9bbc1e903d60ec292dc46f24b54dd62a192c78c424b1a9b9c19926e303e40b9536f83c64db627e81730f520fb2554c13300f62aa29b5c4b5096e19842af536981e2003c08b836904bd4d9e49687bca6cb0ec43c686a884cf099c0194725913a1c929b1c39703e14d860dd85af02c52a660a98a98a65b01b403783b08cf7140433d522583c64892468c0f924fe05cc0f1932c8adf14cc2b78547112223429afc50125794d763af878d23fd4d6e0419351010d4d665038174a6af014c9aac50125754d4e2d581b910b2058a9a8c2bf01d54d3e0a7924aa69b008c13b534b931e21bc150534995ea46f29a3c15302820ec2931c4a524c54d160db80baa6874cf4105934190ca21228fcc04523f129ce0cc8a72a67f01d41d8533d8a3e070405d533b81f24ce602293378aba054408853358ae61502999c0610a3606e40bc9331817646a404e45678a0a1f242b385eca65f1ad48dec09923794cb646585eca65711ac46552fda5fa1d0233dc67b25cd4ca630f85d0a64f010c06e80b0a64b1a3435153238a120bac02680b6a4c71ad493140b58a12038417280b4a6431a44265531f8592027a98ed311235d4c6e071808aa633147c0e380be84c7026407c810f04c600ca3b5c10f0ed6044298bc1db0a5629b298ac0d70a5a032c4fe8a6ca6270f248ff5311908a20e404f530f8d724c3635b8740a617043c088876b23fd4c260e9816e9543150c2568aa102254c1e91087410d7213f297cc0970a5a1ad433792f8a60b224c47353038946140427e4a2f80a628ba08cc50102314c0635a8a4ca5cb147c97252ff8e821a2432452fd81f6150297dc02d04e9046633d91f68227046400c8112a5f3473497952eb8a0a19e433392eaa5ef16fc3a052f581b6464c18880cb03b207544fe919509220d4a979c5050daa47f63e487c3244247f43a052f1839e4a5a977c05104ea00b408852ed8a0a19ac32f92eba44217ac2f387c313894ba623488caa5cf1ad416f86d89467014c51952e5838e02ea971c52d15014b8641c80a2a563012495852df92620202926c2df24994b76422883901414b6e3368906a5b320dc05152d7a39e085406748238cd6208a96ac4e109de1b62969c0c900da0ec2968c0dd01654a662909298a59f1ad436c52cd8a561852965d2b525931ae435b855f8aa2157c3a052778b56059a926c04701c60ac41a7924d06aa0c2c0a19276a58f) (ReplayFast.packedGroup 6 0x15e495348c98f7e2322760c05926792b7e2d285d49573129c55c4adb803200749b74acd85d61b72561c0d528792a9603e800b04b92a462e080cd251e209a53ac6fd0df611cc35e919e94b716f49f64a3f8b6e064c9324a238a0219b42594a038a3e4eca4eec049096926de27f938c92ef070428f86210b4a53a24aac0f902e925162bc8598919f147c05d48a9809602da380c21d293510be21792e88df71c0427786fa914b142405b482781f205b23dfc4a500ea4a2a341c57b0c2111263fa87f308ce1122242c7930f7d0f5e04c809507273b0476242f585061ba4341424f8f2e0f7a0e2d21512650236046813b15b607143fc8ade838b023409d8139104e29d40e283cf08ce093c24d897715b613e427480990456087c11b89b713ba2b0c2f5815f0b9a3efa127c08d027207141a48976838b023409d8adb10222a42046d1e51446251404c8095011a025c6ca8d991e063da47e28977038a41a401e82f514b62554051883707ae0c8c1a283470676280c5488a3f076e093c467827f08a612144548acd07250f5e17a8955136e296c0e291e51446025493382f307ea10e421684450d7e2a4453a8adb08a21d443c987bd28e20f7a17ac0991f8a025478191e5144613e427482f524ce10fc22089b702f2060480f88a721cd0bd60e2897723ca288c1a2834706762a4451f845305ea42eca8f8441084e229456d8a75105247c217ac3f526ba1aa20e2c97701323f1404b8f69012a3c0c6cc8d9523ca288c12682f506460b6c85d83d7154a280ca35833b106e28fc42183471522114c0e243d78052005c52d8277119e0d0c54842f5849a4794511926707ea0ba417a8a7506fa296c4aa89b7087211145488adb08a20ed43a8879307ae0daa4aac0991f8a0254781817702f2255480f5267812a3c0c856897701323f148f28a23217605fc4db897b1522233c52d8aa50666280a8f2c0950052005c1628f0323ca41a413c9267215a0b341be90baa4cf0b1400b802923ca499c83451e5812a3c0c16284fb09d20b5c36c90f0919f0fdca8c445780f60a8217ac82715be479456d8791012a0bd417983f5084210b4213824d152226dc52d8457119e0ed43a8836b110a20ac49b893528421c243de552388d20c5a3c1c7450f05548613f829c8adb1d442b6551f86460d1424283bd140554761e3951b8eca47faa8cc40b14ea479456d4393872603cc40f4fb58132025c7da551785ae417aa8ac2b104e9544e23887f4aa2311a437f550f8eb2488aa86c515255f4abc93e51e5813210bc8f2550b91e62472a6cc5ab29b2225c05053bd8bda192c2a184ae8fc71e5c3f14acd80ba017c1c9487b88ca125a0e2c3bd04fe0a74437887b131e0c140e2805d27792ab6051841b113f227c41e487f872621fc1824aa589f613a404a83c904d20bdc8ff87690eca1b524d7c9af159a173c55249c18f9e1b6a4d7c9af0b96173455649af935e17244e049d58be617dc4ea550992ea25cc01951eb839e063c8f580b10042138406441638006058a4f7c04513dd53a6a7485fcaa0f212c47643d587aa0ec2a82c43909314cde02293d7266d540e0c380a0836706cca7a5501807a4c7aa7fc7cd0e8153f60388032a9f717ac2f384fd0f9a1f1c2aa8ab8a9f30dcc15b8270a3bb06548ee548d8a3e5232a7ac04d29e953de0f180f926d953d617380b6a543148c95054f38af252baa78c0e3253953be27a8032a9db01740de80baa9d70544044543d862250f27b8c0151ee153a6476884b0175539e0ec9194834f069c17080aea9cb141c0ce9498a9c703f40e6816ea9c3062457854df86fa09c2a6ec19714d1536e07b813f022953660c08162a9af472405054d58562038c1aa46798cf2199c3a0540389ca500aa69c43b0fad534635a850528363e9c27e54cf8cde142417592cea99b16ac0be8162a997010ca5c544d831218842d292269c8b3914540944ca767169446188430c424cf40e0805727655326168809ea98f19bc36b54c5830e4b162ea92c511c5530e0808540a983225c04e54bf891a0d32a5ed457014152ee196820e91ff047c47f454d8b921d3c2a6532180ea4c8299fc073267d52e628184b4a96f11cc0ba54b5932620daa59c1e502e952c626a90b2a95f16c4291860e953b0d2454e54ad82fe264aa55c04f097552a6016801b0229529e92a87848a8f14cc2a354a588ca07c41cd8496a94705e4a1f54a180e2527e29384c6a54f1494953549d86921aa2a4dc3d1092d526602180b0a92f00549a65495868e1262a49c91b0f0552460168276a91f12641ed548d838e49e2a45c2d30145522658284ad1615521e5b784ad16f152160d88112a9071d243c154818bba1d8c3e8547f8c1211cc3fa547d8a0e06cc05b547b8a5e2d02a3bc2d928ed07ce1b0836703e551e603884c8a8ef0b4c8324c2b84fe0a0c6155465807e027a970c5150179264e8d388430a3e264a87bc65f244141d698c9465108a000c9704129825200ca835c2d905ae41aa838d07521ee0b4c8385075859a0b2483a493b8f2250843df88f3127551d628a80bea8e744fc0e38f7aa7471d2c9d15471905224b2a37c4f709da51b63bd87790df151ae0bf80a0a8d301cc264546780a2043aa32d319234b469448b5463a496021aa30c4b50cfd244e00c80150261039625293ab122601c4072545f8d8620b2957c059255e)) (q (ReplayFast.packedGroup 6 0xd6c1ac82bf239a0d3c1aa830d1ac2232c5aa4cada6a6361c6568013093e023c15f88971a1a061c9f292bf80ae47e2656c0d924ee0afc95f86db09de32b29a9c4e11b0e4c7c9a8c0131a214cd601f809d107e22841ad835905a6368c20d864b0f5e1b5a98fd27719594b9e1be8272995b036403280c9239e11bc1ab8d21195a4e0295fc35b06b20d54212843716a94aee28f93cea53f05f49a9528181264a02224c923089149ce0c094d8a4bf01aca1c4cafa53e32ba50fc2df2a4d00e601c8a1e935f05dc4d7478390121e0a91fc2d928d541ae168906aa3eb0b448fa414f808a053a90bc2d9247d47ae1e39424a39b0b7c95f42838506485a380c4650e013d2e02294da9ba7034c8f541a781c2069a3f1c45d0fc5373602992ba9b630eeca1449bb88ba26ea6d3c5b92669367e2969272911f141c4474d6b8a5607ac23880ce9acf141c9fd41b38a0e06ca6b0c4372a39335602794b8995f140ca554bb18d76473220bc4ef0db5004e01f849f01220d7c1ae84171762105c009809119aa192c98f85050f9e1b6c27b8d67195d355e36b86458f9e361a20bc03f093e02441af835d082e1914162809f106e207c0308d7b275236446b8870d1b29191620b864519ab004c98f8a798f9e1b5a322c64b0cde35744e08d70882f024453c84e709ee4c7c00987cf05c61b5c3258caf00c2015c27782bf112e0d5c6568d471af6105c69084c9033e1912657c03f093e0d7c1ae881f27ca22b40bb8f4b095d29e600982e313364c7a4e0c03f1b61266e28289c0912f038c2478354882f0d7c1ad8179112d004e6ba803f093e02441af835d082e0b3404f8837103e004c6b34417933635c2009ccd5002635ec035841709bf0ae48fc441780f23354009899b1aea105c35f84df14f2355c6908d7b195e351a6abc03f013e20fc450886d070e1c841c7871f06b60d741ac81850d66106c2098d6108fe09649d087ba9a6b11f420a4cd5933635d420b84df007e127c048835f06ba34d46d382cd013e20fc41b88a1103e1acc03080591aae374c66a8caf86ae098a53cc2d31ab9004e20b803f093e02441af835d00c2146c00993e5108e05dc05d81b714f234825d8c2c51761266e4cd8d751afe4c7c2828caf1aba19bc9739420995f00fc24f809106be0d741698bb1813e367c41b499ba4be0afc5d882c505be127c01f809106be0d7404f8837103e015c6ba8d5d1b46192c20b86a31af612943448691008a092c690809913352ec615f925f1aea105c1ab835926a2549ca218caf1a6237346b585b700d60b4c0cc89210ace4b7c8ff8d51030a2ec2a93c505057e011c95f866f25ce09d4122824709de008ca25c6a30d5250e434a5443a4be0afc9a88d5d0a0a35d46d1864b259e50866c893678e1636526d1c03f05a6368c04f535189be374c99dc06b23f1497e2678d7e9bb3118ca4d4dad83324cea666c12303e9105e20b817f1ae9105e9a8835f06b650fc41b91a7132605840b381b70b46105c6c584df24be361a20bc35f06b650fc41b91a702ce168c0b081b7132620fc4508091093e4f9402c806126a2137c1ac8dad1ba633346ec85050c6605240d2823d0bd611dc3d78416a6a30d7c1ad93511a8e225e0dc943f112e05829a8c17902fe353298fc4df1b0d0c7e231831ea6371f3c9f64db1a63e0b246d1c83f10da547a6cfc81f1acf016465f4d4f85720222695c5a50bf91bbe37785fe925720dc46185fe8d831bac2ff44df8d8254ac26f8d910a4200fc24f809101720d7c1ae815112563734030801327ca211c0bb818b030e46fc05d8db11aa2368c0db848f01c608e2495c15124ee34c4022809b06ae01ac131935a8d8354ac022809b012202e42678151125607e4360935a9a4b12b4963492b82a2133c93b84df1b2224ac6a7931b0e1e367a495c06b23f205440228083013602e41ab935101c6098c3878d2484c701ac8fc84a502a2011407c818d0ed6098c087892123fe0644495857d039a04c2495c06b124224ac8ce877d099522f630f944a90fb06440a7924a8d8b054ca2146b3859a508226fd2771afe54ac26784df275234aa26fcd7f099e54ac04884df0d661b0624f805700d64f940c38d4e8d6754ac022809b017205449ad44dfaa5635fc28a86e1007e127c04887210e3e1c8c0a4952714b6150c26f805700c249ac07186c510fa20ec41e88411162471c25788bd0c3a16942e888c50ba61b0438b86b303164d9a45ec8ab1bb121f602280870d8a4c7c45582b91acd1b164558d9e89bf145401f849f01220d7c390838f071a1c7c391835d103e004c41b88ad108e027c25780bd017606dc94b85a309be1b1435988bd11e221f432c931f060954ae6bf952989aa32fa93bc1812882225c93b5527808a052433e527786be0d6c93b53e586be0d7401f93e5287d26ae4d586f8aa2b011ca8a4645898e0114252809901f216dc32287daaa4b18cc2f352df81f205cc93f846b008a0524a7192dea9bf0144a6f551f86ba0d6401e825e93a7013c4e95519833229e250fc35d06b2287aa10c35b06b20614a1054e98b6a1992a10c47b08254e262d89388a7db16dc0cf85ec832306441f281d102d94e3635a86fca5231a049488610a6df1a54351533782b6021a947c151266d4a2e0ec8fa4a36f01248db52678a4613f290ac16f09da03228f8d1a92919479608180329d8b) (q (ReplayFast.packedGroup 6 0x35c62968d709c770ae471d5373835a02ba09fc045027e03dc08842b5856a0a941d8536995ea1bfa9b3c19702e5105623e87b308294d4e09f80f70261391602382b51c894d461be9484a66b05ec57848c9812e0664a8c80f9022e077c0f188c8903f149c40f4d578a5607946ab8174a5f716ac97d531f8ca625e2983c85710d24da49b04aa590da20d455252fb82fa174a963c4d11cdd4ab638490dca4ef0c540f5919aa4d7120c313820ea3cf1a3c35351b985ce537a13dc2a704f5415626a8e6ca01703f40ba4f9d8b6e17b2771c0d11caf01944f74e558d1e479a722c37704e137fe4ef86ce8bfb06ec2d785fc9bd306ec7de4db381f206540884da381f2065ca334d8b8b6e05c20e5c0930395361e2de89549af74e7c27e4d75925e514ca114d7180ca03440218e449abb06544134d5b9a8e179c3e692209a8f17ac2f4855b244134c60c2820e909b16dc4264d258b6e4dca690c62d1a2311fc1074351812e01940238a2684df0c34066846506a1099e137826699b7006497d4cbf830a062c8214cb985a6417a65ac95503692cbe8e480a294f301b49e24a698b5606042ea48ef83ca227e8cd802102e921de27284f70db52176037925a90630c34066482181b601c449781d524b5207e3bd877d00e2133238fc2df0cde0acc656827306c21c7a3ded02f031641420ecc1cf0b6e064c3ed817100424ab406d830d03b2031a3ddc5130a224622391c5130a1e3a8a38fc0db25aa1c7c184830d1a1e1c8624882bd06a91c7e06d91cf019a0d3c03694e68d670524771465985c629e2322ce550e16395a306c4d5099e393a20bc6090c1a166a209c06d03d215ec07b814102610e4630e862920a90e3e3bd84cc871b0b8c4cd43878a0a4c1a1afc187258d0d66270841686af14440e5c5af105907262d585a51fe105962d781bb02c9059e25685d8807318ac01c416186c20d8c22540e586ce0d8c0b94063a01606047ce40398c4a18bc8c540138026344401c80e51afe072c162803f013e20fc450806302c235d43d7835b06b21acc534841508fa23bc6ad416183960b1401f809f06be20dc8d3883f1142018c28285c500260e44390838d0e3e0d6c1ac86bf0c8a07e41ab8d750836104c23e87bb125a21741ae8d2102ce05842d781c886bb064c93543578c8a00fc24f808f06ba0d7c0e582c5013e20dc40f805700c614140bb8d7502fe49ac1ab84d5196903966bf81cb058a00fc04f883f10da19646ae951f0d7e0d641ae87230e3e0e3c1c383910026127c047835f106e207c25680e48cb30b7c6b840e5807e027c41d88b1107e21b426a84af099e208443b88f50542096432c403981ca49dc0e582e9058a00fc24f808f06ba0d7c04f8837103e015c41f886d06ae00e2072c0630f9e072c1718505058a00fc04f8837234e0d7c04d8d7f1a8e1ef469081791b664d840db8d8b099e35ec072892e8f7b00fc24f808f06ba0d7c04f8837103e015c2db819f27da17ac2678d7b0b06527a031cb2f00c61ef44188de92166227c3da8dfe906334c4a9481cf197229b23dec06303960b1459782e91a6200fc04f883f10da336c06b80399aba00e465f4063965e018c322cd470c8a35d2031cb2f1b0e072c16280130d7e35fc26a803f013e127c047835d06be20dc40f83f507221c841c7871f1a8e018c267883112661c5c3de4b2f965e35c40e582c501b634c466dc03f093e023c1ae835f013e20dc40f8057039e032465cc4ed25e12cbe6988d7124ee072c162803f013e361c24f808f06ba0d7c41b881f00ae20f48e382df1aea32ec6bf8b2f237232e265dc52b03ca032419d80ce9973135465c8cbb19b634946d151b980ae025c06c931f09d603e402291b9006549de0e582e31ae149ae2db88a68c8b00fc32241cb8026072c6884d958326073c3ed8d57804203226a6c2b501012cbe0c58b2f1a9935460cb93869a8703e40cb805106fa045a69ac5c125ed2706032835781ae49aa0e5c1cb0c9627041ab4d319a4249dc6c34aad89ee17aa1abc3571ae127064e0866f1ab929a6166835b06b21ebc20d841502fe11f46a1485f89ca13dc36e41cb8396217a44fc35b06b200fc166818b1559217e36b87af06ae0d6c1ac803f10be027c41f88a11ae235d469a8d9490bf35c41668d74909b025ca8c819929ed191616686b3113e027a0e5c6d70396500c6ab927725e234820e5c7cf0f5e072c6ff8de91aa249dca2781871a6220f40cb91c714d22ac46f641cb8f5e004c3228d4700c7135493b8391070e0e3c1c6849f011e513c0c3862b107a4f9443291c70baa133c2d2883100c6217c42681cb026e082a298c7a10eca14c4a8c87d4a5bf14ac0ed80cca5a7007401882709b670d7c1ad803f02f253040b0437386e609ca68ac76923fd343e4fe92d29a1b153c2f64d098efa04b41d84cad8ef64faa1abc3572a5532ae1e3887a965f06140c38db2924f12341aa4879827e3b8a1abc01310f232b4687801310f232ac9a88d1506be0d5c1ae803f093e023c1698da3266a027c325817702fe061441b94031a12343440f805725bd21e69a88cad01b2141403c8323070e0e3c1ad8359143e0afc9c0834f06aa1ae418683ed165e2d54150935d1ac221e45b18b65124e1e0a9a8d3511959343e50f8d0ea6a31f3c282941f1b224d9c6bf4cada6a2361c6569353263e13bc9c0c6db01b2) (ReplayFast.packedGroup 6 0x11fc20c55f3a7aa05ca21fc43f022951dea3b90b8abe3153c2a0558984e6336cac442af8b622742151c2af05460ec24a1c1b912865332af7c2d3217157b62118174997332e485955eb851a0a441d855c5ab8a39daaf4c70b2175579e2ca86a8abcb06044c955e3a67a433aaf0c7590fa9577e07c818d02e540b685d862f0c4640b297ec5050ace17b43e192fc912f0afc1718896aa4b16c40d29524abbb00fc0c58b2f2bb5059e31487b502cd576e3da8ab0928b18d44a24d1b8a0a3494a8c846b0cb20fb446586b90da9346668c8d1b0e815766ad586fcabaf13dc2f64f998a263e62aeac2bf2675491602280e3248917663da85d8aba703e4ae8c18d021d413e0c08f9e9f53413c0c08fa8ab9f06e4a6655cd8856045aae5c1511b4557263378f7109bd394e337958093071f3c282887713050c16385830486db0db472955c7a7f61d02ae2c70b1cf1570e38590f0ab8307049dd534f808a02149a780889bb30d3c6ec8354ab7f079c48c55bd876256ac1a995bb88ce1bfaadcc46b03e956de9ae8114ab570c2cad5552f86ce54ba06cc0d91cad56d60cb927eab67121c92555b18ef61ddc35355af86c20d9413855ad836e4eeaad5c30f0761569e03684652b4d56a68ca834eab4f32b4ad35365891a0d4a995d19526c93e76a8c8d2526563e72ad3c2772a8f0d84aa355a587020dd49b483b0ab471c1c73b53698fda4fec9b44e5580de3952ad0c71121a9567e388901eab3b1c447324e398e2238e2757d59d22c21344757559d899e3a9626a8ea4ab371ddc33f869eab2f062c0bf8feeab0b170c27e41d99b2a13840ec5269831a49a2a02cdcf09a2334296fc0db25be0c3431a81db2a5a4f8c037852b24e2343c2489404a0cf0b5c83354f78e0e417a904d05f0e0e419a6a0cd3f1a820ec2554caa92afe56147378aa90566565cac284d11b0a3604865868d1156149495393250d4e15d4339878d15ea567a8d8c2db06992aa6ac292371cde12ac01f86bf2362565cac2923729ee566cace883f10da20ec41a88b1277e48244558021002a015cad082991cde150c554807cab434a9c3be852511561a3499286a70f1a1e1c33f873d0d76567e4d5933eab3b46c4a32559bab0a417aa7bc64b0ca6397c6b78d6d09a242143468525254e4c94a34869f0aea46543c394f6ab0b1354a7cd2372b09535638290dea963008ca5851b185b20b5c16291b12b2d52c600d8082a36346c4a58959aa36353e4247959d056653541a68e6f1986330418784cf236239b2aced59129f3123c26884d520be0acc1a68d851b02432c18791b1915646c4a7c559ba46e39a2acbd597246e5614737559980d6132aacbc4d521be1c1486e559583ba1842a7cc01529f24cfaac9c7370fa1564691b8e58ab1f1de437d558d8c360902ac5c7111ed151e61be9478ab1310ac0b95587805a006c08b55858e2239e2aa4c6372a9153660a681a50aba5364aae526981f249a2a3cd47929bd49160d29244ab0711bc0fb558185b64b9aabac48f2ae955fe07182b1253955f699f939aaaf714bc5ee55799a6a05d2abbd2371c5d55d616d8354aae755b43b086a8aae3068c1be9478aadf19cc3b28272aadb1aa4353863f0cfd55ae32986ceaad3054c2b185a0938b156c4e25567830e449a9c0c179037649aa893c7b1224d4d869b081bb270155962db819f0bd5368e1be8da2aac71e1c1c185630ed93e760cc8f9caac3150457a4adf8c422b7a0aac06501ae055498a555f8b7a23ba890c1b10bd1286650c91212149362e0c98d8aaabb18dc2ae85e8aab7118421288caaab3053431b81a50bd208f46b08112aaaf03dc2c043db8f1a0f6aa93c14d0aba549a54cc0511531555628b81caaaa7489455d54c182f253049b055518906084aaa7c4a9048e00caa97c361022944868908a190e26437aa29c5b702e94e169c28114a6c305e49b051219432436a7d0c57b1225286650c8fa128a6448488f4fa192723e82a2fd45f0ba93e8626790a31433133c26a870f0e2a2864a978eb694333e84387871521de149c0328a189f43133c7d0554d82a24d42aa5c1510aba1682aa4c1ab0bd1551e1e383b0a2431c2c89051ad808e46b2aa1c78d0b3d41961649064a42b019426f4d75a8460a4c6ba4dd3a42a374aa12c51d039518ce31985b112314ab6aa19425255a4292aa2c1a1021d550ea1290daaa8314ac0ed80ceaa7f1e34353553d8ac60e0c08a553b8dea1a82a9cc1a1015d54de2c6823eaa6b15a40db8d2aa42b005400c80d3039e063c90a553383420902a98c939219d54be49c8ea0aa5b1df43bc8612aa5709a408955299f4a050c0445527834a04423c4c3b104f61e24350551f829a54760d1837d022553de57a89aa9a9b1e341d84155808e05546a654e788c61252a6dc7770b3d5366a8d8112a973118c18c490392061b3aa55c47d2095527e0db9518a37306b41be91b928f300b4a3345198d5a1464416546b88ce1fd29fdc55327f54d462ae93509193014446454538e0e42aaa12d42528874f1ca1cc711215950a62b9874087e31ea41f85425a78e42a2a10c1bb0b5e17fa9fdc0fb1b4d4fae33f86a0a78f1c549e353e5a73643aa9e7c62521d5464638b870f23214f1e38b90f0a78b1fa43d65371832a4dc29d0c67315e94e7e2939478a70f024c1ab5381841603c49e347038fba1c0a505c0471415))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce28a81f312a233f467c817d0b5633b446d91271a0925461cf83a302ba07b467880950372145439c872f06ca0d8c1b083671a2e037c021895312a22c6458b803300ae02ec4228d1926e61f646748db49a332a3428a80910c5605f42d588930d86175268bc1b90a2a012c68b8cd70c5605f42d58ced10c2236c10585d30266150ca974d179a2e1c447054d178a2a06e493c8845151a0164048862b02fa16ac94f85d500221b0c4494cf1837233c406f8cdf09aa4f0c6e24cf180961ce4397836306c22c6458b93731b6e1f64674c401164d07ce659804b03e51cfe6a480f51ae60e841cf8395074633c439f8ce91a2605e40dc8d171a320b1405088371086264c9dd8d8d275635f268cc1790396357c01e9333013a35f441b8993275636320b0c1b102c1345e0bc81b92a1a3302676c843234e250a39fccf11ae6352407a873e99670e7c1ca83a3074233a2658c39f07460d8c1b3816d27aa0392477c2df03951cfe1b1873f1a4a348a39fc73f196232cc9ab8cc919da36fc47781872a1932ce6588cb326ae33b2659d3571a5236fc47780992cc632cc6dc8d0ba7b220da659c1872a060274162803d03964d5c6b14cb1996213540228cc09963135428a8363196632c465b8cd711fa0264a2784a5106e289c421805719bb02ec99e81b71b0e3372659c4cf196657546964cb3899e0264b318d7c8e7f4d5c68b84d50e7a1ce4397873f1966342c0228099099e4a9468c4cf19ae633c49cb84d5198133c696d8d7691df0d8c1b381b70372070469496611b851e6635a92b486af0d8c1b38d372cc2380a0f9c1af03e5072e15895ae81eb35246b980f503960d5c3cc966909a6376c47789ff1ba923be67893f3107a471c9ab8ddd29aa377c18888ef2ace378a477c3630b4616ac4778d2c927b1c4468241618f9e05821abc0f506ae35ca47ec4d524651e669ce8d8c8bfb4e6c66e435781b20d5c6648dc3273a134c6dc435781b2135466e84cf273a333a0e5c0f51ae603540e5831128464f0c6bb84cf1af9072e06a809706ca0d8c1b381cb11fa3844b0a8ddb094a01c4025803283970e7c1d181cb03e24e746d741cb9b26035449796151af903d66b9839f074617c46c481f1257203d406a8d9f125e466470296151ba903d6691966907420e7c1ca83a319d203ce2d781bb0c4a144401b8357298205e400880f501e649f441b883d234e230c0e5886502ca17f42ff8799041e114440287e109a624f44698570a5730e7c1d185f103e2036404b836506ce5814b359665094a01c40198053257232dca06c4d51a514ae60be81bb281a12943128511257159ae06c84d3198159963128361199e33c4696818724fa135441b883d1b72469c43280530ac24d82b02c0d51b3e24bc6d7cd7d2c2a364a6c4cd732cca36bc6c4538d862214b49c6540d812e0e841cf839506ca0e8c1b384a500e200cc0258ce89b5f1894288809706ca0d8c1b3966909a613546d784a500e200cc029804b19da24e40c392b924fa37240db883d29aa05d44978abb238e371427284f70676503456f4daf86c20d9c6dc80530ac24d5c7db81171bba33c40bb819724fa36bcb02883cacd3036466052b9812e0d941b394a100e215a40198d2b006a4ae447356678c721662b32c3631a494a961b28367094a4a92b2dc19d2cb5598e252836506ce01149524d578aba597a47ec5bd1aad20be0329610876b0ed41fb882f11f959862de8174acbf01140a8952e87130e241ef565d85da2292b2dc5b701c9596608883cb022d595e17182b30cde531c2218272acab141498687c90dad594e3358386aca305e47f3564f87320e9424b564d8c7216829b3c86104150f9e07c83e726cd592e19d8abaac930b6436756478ed21d02b17d17f0c4245e2a6ac70729a958962ba95f0ac2b58bcb129614a1ef19ac87b5615ac2a58be269962eac8b19d4b21c0530ac212e2b20c70b219158fe0bc8fdcac77014416d82b306fa58eab17c4d12c5e4d5c85f563d89da17b2b1dc117005a537ab1cc04b26e5394e1598e52ac6f1c2c8735635899e58ce2698e6aac634e3c74a562fa9aa436aaf8c1012be158b630a85830c3158ae0f280cea80f13bc3188573280d580eb01883aac531c2c80f4da78202369aa08d2212821589e33a86a8ac4b1c2c06c8e78a9ff1414a7f52cba596288aa74c5b329d1588e067833f0191588600c8da6ac3f0f740ba561d8e163a629a1c5092685586e31081bb0bfd586607c9366ac2f16ac0be9126abeb1eccafa53a781b239aa56dc507012e4e9c2db819d15b5585606c8e6eac270f0c14e528388f24a0a476c84111d958462518049144d583e0bf948a86af16bc0dd8179011e1474a60809d002220dc46183570dc617faa45c03d2915583682d82d71ded582e50a82551449582639b87d2ac0f42bc169905a924f0b8c493537385c24dcab02d1c7289929e62958a7899d333ac67483b0ab5f011cad75603916212ba031c18700c53fee0bc8ffaac03048c98555ff8b3616cc2c055fd8efa166a9c1c1b1267121e643c93829f7f05e40c38fbeaacb3454a8d86d6a9ff1f3cab247c78f8e53fa9f5c7770ef61c9c39993eaa8ef18b48b948518e622142816d02d2165485e90b9476888f068c1be8446abf7155407d811086db0db40c381791c8557e65818805162132f62828cbcabef068c3e7955cabeb) (ReplayFast.packedGroup 6 0x3d46a94df581ca37d29d8c1b129f54db604c936c9543010455053ad8f4613f29bcc845107254029bad239287d4dce9d98977106e505a9aac1cf01b624ba8dbc0e3236d4d3633a8996a64f014c0a685610cf94c7e0a69532a61b00fc99952b98bea42da95ac51f0122210c416800d267914662508518a557060429081b9250220dc9f8800100064a7a952c06b057219d44b792a395d2265c27092a2a50b01ac8d6527d82ae353a933c65f2ca548ce06a8a18a3bf1af49b551a383424aca839d43d00da0c4413795a8a0e322ac00a9354a0db0bac36c506b93560c5a7eac68d24c6384637c89ab1f4d383e24190ba9c1713bc36a4e0591561a345268073067e54fcad54c9b8a424ec2096c07301fa131c09687da990300649554c7f98fe32044088c9a98ff1fe44028c7e9c070b4483246c7968e1b1c5a14de38316522a6efcfc721fe071c7b54ddd803200840424ddba0d641c26eac2c905a2424a654c817195137163ff88050ff2322a654c8111951312e3ff88051895370e01f9603014522de01f88b7095d36fe2db81990bcd36e61af8187272a238c0008db790824fc21f3c5c107cd349e69393ec8ba7070430e85a50ba6236c471884310ce52ec05f459b8b02166a6dad1e9034a2e4c6b0955c9b5f15d42634d97aa0e17ea6c9c5b10ab24de26c7ca1901d1363629486fc9b1332d4a194d7d8b7a026425292669ad30bb4a3e4d5f80d6132434c80849a8b00fc24f808f0b5635126a4c5652a493516416883719ad34fe9cd8015136d34f68d195029a77150c1af4d37833653d2696c1b9277534a6050883f107a277c8e392850d9d349e0d880f92b9a3492691c1a101ba4a6a14fc36b11160a7a68fcd1f059a0b248394d1fa1ea0b4c8364d1386b21bfa682c3a9073e4c32652cd051a2632144028ca49a2f0b4c84f4d139006206c6464d05902e20543ff8c8899fb01441be8278824b048c09280c899f31adc3244cf1894613fca0d4ceda39e11bc0644ce9808e4d340434cdf83424c9a66ec1a101d92086293882099af060404e4ccf8c5a5542663c04d2825233e02c88ce96632cc41968b2c99831ad48634cb788ce2f4623087ac979b03943888d96972706940a6894e8e7f011439f4b8d8a06477a39fc36106ce0524ae840a58cde0292072c73f01ca35da4a8c04712a12dae28a8ac8929f157408940e581ca13544a78cc0816b068405a436585be0acc3378272814b0d941b080a481cb03946b940a5a3b20bac99180a504f12d761b08367009655125acc68d0d4d2d5e2848a8581a6477a4e5c09706ca0d9c25294fc93931ad4282941a92a30d941b0866f2759253e91b80f4927b036450c482f96be2d642008b7e8e7f014c9aa8d8e8e5f025c41745a38a5a466c54280cc86af140433686d4868b0ba43378fd481eb03d4072c7171b2d03061b1836702da039406084f3144d080e5cc80a9162907fe0cd8cb083f707fc10181fb17a907fe5c981ff171907ce1b1836103972d5c5ae840116d503d66b980f51a921cfc689851503e60d5c0dc81792a1a0d140e585a3287e02746648001000627fc94f8cd683970b140e5872f1abd1cf68d4943e8e5f0b5c6c7434583e60d5c0bc80a10b4614540dc8837108602ec02b883d10ca0e7c1d1815d03da0114397873d068a021c099852f04151cf64a9894f144d1cbe4e589c9144d17f602282bf010d168e1ab81b903e605e441b8515108602ec02b93bb132654342fe8cce86af07cc39784a100c22f342d184d3196e0d5c66f45a3979a1cbc03081f30a2a1cf441b88430b4602ea39ec951014205dc65845a383e61cbc5e68061094206dc0e0893d19e20d5e28a809106c60d9c6588177014220dc41e8843238e02ec99e81b70e7a05d42d18356979b1cbc0f984d31b1e0b1416b8cc10396357a397cd230e5e07cc28a8091073e0e8c6588177179a20dc41e8843238e2f446638ccf19ba015c0068ce9273607d2674c36306ce1cf40ba8cd70b47168c315945e99bb0d8c66e4cc78a2a0d8c1b380592a1a2b2499e81b705f605d427b85bd1bb61c1c5268e1097a3337c02c950d267a06dc49e4bcd82ee49f40508cdf032e0b64663472f83e61cbc41b8951013232c40bb809d014200d401e82c5254a072c6b449519a7a506468f81cb05b60b14693818501411cf61b1836728a51cbe421851506c60d9c39780bb267a06dc676873d275634ea49ec36306ce34f4b308e0e8e5f24f43978d3d0e7b0264b31472f80ae1cbc4a896108e5f1cbc38393a91b911cbe1b283610e5e1cf43299663002e026468f82b104ed1cf604696628e5f1cf4397867f008e4a944a8c0991a4524f66ee87111bc507ce39e872f03e624f404a8ce912a2037c02192a517a22f3402b80612c22289c6ee8d690cfe4c7c6dc4ced9a5a59846ed4bcd8a2a210c05d81b7267a2f346914bd185ba072a5e6c36306ce33b24a8c1f3127a25445e6819517a133b60ba85bd1b192f460f98d22979b32c465b940d1a6e34f439c872f06c60d8494d89d305c20d1c3ec8d270f7206245e88bcd07ee2f5a674c951127a07cc46d8ce919da32c4678cd3d0e223512676cced032a34da676c177032a34f465b870709aa134c69f8d291a5a3b1466a93751a7533a649e81f319d206546584ce9812a010c9528d2d099e34a458cc5032579254649e81f32cb6348a49ec93d19f9)) (q (ReplayFast.packedGroup 6 0xc1c227860d205a3d343118625203d18365c08b750bf22c82227d0b71e9a14bca4395b91e350c1e5cd8b1115fe2c24375925084cf0f2c8ff82b30216041c3c081510cce27fca9f8d2502060d841a383411ace039c5d382670b1a0c1a133c10b020e098492e95b10796040c8ff83610d521a9c33192210bce138c13395a900e257cc37f9212860f098492e85e90566165ca50870129361f4c06793dd089e119c3c78f710dfe1a5c183871b0c1a06140bd8e1d1d8e1344764460d9e9a2494322860d02fe134c7ec471ba172502c859430781720c8c5cd88d70e361f9c5ca8b9f17322e7413f86e9060d1c6e5ee8bc72af6200c38d48d797e62fe45f4852f097e432a3f3c0b90646235c3f388fe91af2f246158be50dd60c1e40183068fcf235c4a087e72c2a53548b54ba7ab6216542c586a90d4e5284a4d8663074a119c34a92210a5a558437f466787961e04081810723fe042c1b082df0a0a199ca0185e72936162c2a08d048ccf199ca4d83a924424bf4975478182a21e025d0c66f0d511e06b29949b08c6119c1d283a90e020f2c8ff824d020e0c8ca9f810b08ee04cc92495cd2c221aa4b13826d0cde0d3c3eb96610c36162c8958bd321761e045fd8bad17fe2e845f18be70786047c2fc827c8f033c442028bcf17861e045d34f11974a2ebc5de878184fe1e025e9cbd32cd23c4420287f917813c4685c87b120563c449ba8212a2571f5cacc96692cd644ac85c566b8f6a1ecc8a4566997f61ffc5ff55998fae42ec8a691552b323c82b30d1ff0d5219bc3eb826d01ce2aecb328eaf229a2ed4b3090baaccb598c40787f917e5598e5fd881517e15986b308f212cc63b72b30c2d921895846a9f810729360f2c1d483a508ce118cb2992492b9a1c04081810923fe042c2c6859517365844309966105be19bc96a834f1ee2033c07356618fae119c1d4966109ce5992b30c3612cc2599625a9664a28f3ac48b184d1228d5996b328eb122e613548a35665a03243b4b31c7b50c5a2fc2b30c4e52c06198c30b850aa4930f2c0818109020e47fc0858361198e4c8c16e84e109c6139427387d70dfe59842c69603048e4922b30d1ff06c21aa4353921304ce198c261960297a72f3c3ff8bd2aca70f2c15991feac4b13b442e52fd8b164bf2a04c6db10ee5022ae8c4652ba158463098b9b216d214e25a89ff09c213944295605819a131403b56038a821eb43a055f38ef2119caa355f188c61dec1499546aba356bc0f655cd88ca122c4138392ab7342dc0c29036ab5f57cc0b655a9851e0a54144553f88c254fca4d52558b9e17345b74781ac261d1492a87809a0733fca6a8d02ab330b643dc8bbe9a530b643dc8d28aa7f087411384612a7e49fc24e553f89da13cca9f559588c20fb25cdcb9b2b2a2f942fc8bf2ab2b17dc2fa8be897372e745cd85f3174556160378309018d55a60378288aac7557458485c9160955765878b730b962dfa8f2c3c304f92ed65dc8bbf0b922ed2133c2671a290a2608491e4850b0a2414240d381a62e32aacc15700d651629b3c1b913264d9aaaac6bd09f936de6db88e2aaa3345408a46c18382169428a862b108a239c36080beaa8b3e94a3146c38d862b7a558c7b1156154fe272947caa7b01644bb553385d609d2a92c84b1d814c4601f9311267953f64d5941c9e874fcc0c38f42a9e349c4aa14d198a2a06e494f80bb0022346442254af8086034405943d58382326a092c52d00ca032c041808519da04941ea53fd84d22752142c285006549464918b111006463a8e1c7a30fdd3e8615c94ea8c03194c30042bb812e14b48e142a98c6216c42bc939b13a252bc039923c847f055ca7882bb055208fc0ee81d71a12536c498423fa9e2055c071952d047e494424580831f4224c2130c4e727f9096e2f0843d0fad0016130800504b553ee321824a98231ca439a867e927f30443758c1a8c8f00c4125873b0e6a191cac2490d8c1207c238dc6eb0fc21c6c486893ea97712fc75148a9835a22a2a3ec49d07da03e42e0936ca7930e941cb82c29a6f16f49fa937103ce34dc9e449458af2148c0a6863527f64e6c4a292a10b3e158c344878d0e824cfc2dd9594a8bf1574a92492981a224a29b9c5690a3e061c9b9412daa3234940cc812d2b71514e0bc8993106e528a9e0c2ed01524d74089424f9052093a678c465092931660278ad30a0614a462c48d995ea33c244ac4891f49180616b8dc28b5b2254416860111b216b42b853a38ab64e228efc4e518b1317e3c6946298b3128c9e0936a95a7139c8ef4abf862a466a454c50905da22a255accd713cf0604a5a49d98e6a1cdc2c083ab0d2927561e4951a936709a49ae474b900a329a18ec74b063a4e8a4d8c9b115a62ad42fc89d89363275455f85f513cd267e4d8899f0bea26ca604cc0918b2302c2fc8c649813317c60485f3181d317e2fa85f718bd3bd690b8ef4a82f01ac02492b1010a161c34c95989a93140c06894989a2f13fc6a440c1813203024e5c2c91a2d24a64e589289cab0a9c72a478b8f1655a2339c6732ac5504e2509554a81b0144a9e48218aba55621c8c62b07211cfe40f882084c71cfc1314caf832a32ba9ccc0f92731093e22e824ea7db16ccaf853d98b7e5892319c1dd0c654f560d2955ca6a7019c9a946b381ae1aca9d9c2df298d1e0e1e187829aa7) (q (ReplayFast.packedGroup 6 0x370405b84e302a22d84748907b011a43f4165829b18420a1416148c7821212e4133837d00c63b3c5ff8433086a231c04a80af016e138c59f91491b8244f45b0871521f92d8613384870692551cad486a2967f2cfc5a1d17509aa05447594b3f8ca6422c0a884d51cc1231e79b8f190ca63bba3a3d05705963ba236fd0a7059641822e5cca30b963262127cbe3284e1e44623406380c6099c1e5837d049e1536118807f07130d246ec424f84ce15341e583610712042425c826706fa040c36f8063046215347678bff086610d420f843707ea0f2c127874727d60e0404d8435083e0d8407780eb0ff6025c5b188271756119476f4747975206040c3823101361d1c3fdc0ef127a03aa3a3cfa3173e2fe2127cbbd17762ecc5d2874707861e14916891b049e2f0236fc54d17fe099c1e5837d0136380c1b08389890e3872031cecf17fe099c2198435083e10dc23b81330712186c11a86df0e9a05442c5810902060df425c87fb030e018c41389252942406c16b90051c92134480347fb961e2c2ca4487fb0d9a00f483f47fb961e2c2ca44809d0d9a20f476c903880c7061c03182d71f511d365a38afd0b9e2cf236fc54d04ce10cc20f843707ea1fec5a28b43168e202461443898a9a099c2198435083e10dc1fa838917522d145a18b471682202c36f902a8713099c21a843716520e2236fd50b0dbd0e263a6854d1d9e2ffc1338435083e10dc1fa83892292042425c43898d922c2c5bc8b8316e22d841c48b848e9b15341338435083e10dc1fa948729122dcc3a686cd17062dc45b0838990161d143c98be3126624b448f88290712520a3a6cecf17fe438a345c79307c251c45f1454d84ce10dc21a85950d162ca42c68ecf17fe10cc20f810906fa12e43fd8b3f16862d1c59c8b3d16821dd4299874d06b61e4c256854d20f64524463864d12211fee7678bff21c60b5c638468b8b1a16543af87771d9e2ffc1338433086a107c21b836104620424081837d09721fec24383492a8e1a8c990868f0d160a3c14a8bab1ff23f64b018449024256a42758611124a40b45d6920b16ee2bfcb0a825320ce4262816cba9134e289450e84ad16c51fee133823106fa16342ca809b1d9e2ffc2198435083e10dc5f5846508ce209c3098e03175230246158ba917722efc5e087fb2315375627684ef2c05199e1d686672b0a31ce49281f10a562172638c26706fa3b3c8304c67a1ce1c4486b4c5193a603b4919905a96eb10cc21a95f3093611945ba8dd513a603b491990c096eb184c6048b74986b0f2c1d2814d093530a65a38b4520561d340e245cd8b9a31dc2e58c728b9b173c2e68c7097bf30d4af88c66976b1c448874bada0c20b5c8714b7796ee2f7a5d4cbb5175240b46314ba98b9e17346284aff975a2bfc2e685c917512eb66148c2f0b962eb26eacdd51e6e0b2c7774babac320f9c97b4aff95fe2eaa816c5cb18a940ae5a38b39168a1d142424ff989f653ba7ecc4f909e600ca767c1511d9d387670e86a896e72dcc2568b849e23099c1be95a92a8e121c82b4e039c06415a76fc4a906c2551c925824900653b3e1b083cb04ce341411a837d0b2a1aa46ec84871c3b467434f4dd9a792126a682c267086a10dc08585e8854b0a942274c9f8086229264bc37d04960a22593cf7123592c965938b2493c7278c31c485d875a21725b1d63f20692d7e0378c2696532ca4ab14b27964e2d7c0af8b0910162c3a5afcb6510162d7a593cb2110162c9a592cb0d16c6057c5924c919612202c5864c27874a0eb46134c2ba09a3cd40bc8ff8984f025c14691ce8977140425d4bff84ce10dc21986d697f308d424d4beb8796126a5efcbf517be17245f54be989d2138c142445b89f613d414243e188b60f825f1c40709092f7637586e917f12f4e582874916192f3e28084b297930f0ca414bc78572336a5e1c6210c3a408a5d3c5b70bc92e7e2328826973b142436a4b9589c258f25bbcb770b96173464b4b779922173c64f4b75a2e61c548c3426784ce053424c4b2982ee4954aae4aff984e173c617494b89c2139430a460d8c1a252c59485f3163d25ae76790b6929717d42fb8b76843b08744a0c46503e124c623182912a8d249610e95d091ff2024b3148d7830a05fc7d1444f848a09d21ebc18903063e7a133c3d70462099c04a809702a2039a1ebc267021613a408384f9013202544a5896b07ae179c4b985cb0a5e3fbc859817f1e550f5e133810b09d2041c4a584f9079608d41eb85ed2a36165422747e784fe584c1e18749294d1c6e77396151dbd199e4138173043a5894ae846638d9a2c3a208c4e72bad099ea9f810b04ce1d943af8769020e198c692871b0822199c354834906862bf45808405161d199e33386d721721aa41a486c70d922c2a208c5e9046a1aa41a483430dae1e04208940b217110462088b6508062d1a208c411080e2ce23c0cf4d21651c6e8cc83471acd198e13387690ebe52743314701a32a1aa2333c3430d51198e13387690216042425c81070ebe1d94393953f06c21aa41a191950dae02bc23395cd291244aa183c931269d099e0a683cb23fe1e043338267089e16342ca8306889f0acc35486a704da57c41a74307aa7e0f2c8ff810b020e098492e85e925660accad889ff1a4a0d84380949b0fa60e9423384630b6a3764ade860f04da) (ReplayFast.packedGroup 6 0x28ac1e587792be6162c62e8785123623e408481032b520a346348283186d197e2e282350b9e307c6298c3d0f0620243c9891b105224dc1f08c070512315c30486388bd305f40c08ce48b931da43998ce506fa1c6a0aec829126e05722b7cbbd0f062efa1efc45907bd0576133843707ea11743cb83e113761f8c3f0815d0be2087449f95f10dce3062144c9bb0fc605742f8821c849f1d3c12740c58b2a0312124cefd214e04861649060818b099c081810b086610d420f814d02a215bc2e480c5124a209c09088a913a609240be8fc51f7a1c447e142499c96404426a9014824310d421b85e90cce3b0a062c267086e042c2b781210b9217344d7843508662ea41b080630ed21ddc081837d0b1a1ba40a8814d0212107c1e580c50492190c144806f2a8e0b0c2328aff064a197c3309057015e48cc810882702fa3f1a124c3cb029a03149168267086e042c0908435086616340a8837d0206042403187690eee107c1b08dd50492551c23280cd160e1c6e45489d30cfd092661a80c580c61634a508267086e15bc08585c9135e10cc09083610ed21ddc081837d0dd20534084841f090e1a74aa3834f00de2d7c06a8289018a09245d5821d27f61d042dd860f0fd2199c38d817d1da658547644667830e413a2e4c56f06c2099c21b843300c61da43bb810b02060df42c686e9029a10d42f48109083e0f2c2e48465124a551c04b94a10cce01bc062828904922eac10e93fb0e8216ec307922d0fd203544cf96151e723fec828499fa07e594479245c9824215bc1b08267086e10cc03187690eee042c081837d0b1a1ba40a8814d086a17a4084841f0796209c4cf84e109d2139430890e10b922294583860d2be648b4142834e8b93099c21a843300c604241be8437021617a40a6858d0ade107c41381030242267c27084e50c22139c87086970dfa26c42e48449181126c6133810b086a10cc21b85e902a2274c63391751d6613548a4499f886a10dc2f487690eee10cc1b080b7281212d434b867f182219042e4899f1856184c2338d8d0fe1267e2f891d5181117265d68efc824315bc1b08267086e10cc03187690eee042c081837d0b1a1ba40a684350bd204241e58463051a025404c84e9024226bc7da8c2b281212d44d88c1107d515be1b08267086e10cc03187690eee042c081837d0b1a1ba40a8814d086a17a408483cb168617242b795f112620a3426584e90242267c25a91468adf15bc21a84370bd20df42198b07115202dc34b84e109ca139c30886fd08922e6c8c391730e0e4622583c0e716be03ba2b7c435086e2be45828b0f160e2c2408f85f50e9e15ba2e4c267086e10d408585c916510a36231893105191ba625184a909c6502433f45c984ce10dc21a810b00c610cc2c68151029a04243bb8b6301da121c1a095470d2e4c8407380b709c2139c37e86e916c22dc425f8be10b922fda5b8cbdb0b922f9a374cbe517da12fc3744b6384ce10dc21a810b00c610cc5d48b4306fa16340a8814d02120f2c5af922d0c262e6c5b1846327921a5c57f86fb065e446c88e902717ba18b45e54b63829a2faa5afc7690eee10cc21b848706820d2434b954700de033c14b84e106b20924a304b4386c2099c21b841f086a018c3b4858d02a2053408181090eee0f2c23289252a8e025ca50806f0cce030c0628b4309360d2434b8297006209245d5821d27f61d042dd860f0f461fa427e8b612c2a2d7c86e85010a5e134c5f88eb90f623ada5b0c6e90a5e40f431691608dd32f2c5f686e921a52d7eb0a90dd09a6133c74b4667924a01bc232858d029a1ddc59f8667043a48b4295860f09e6309a5a1c267086a10dc08585e921ae099c20f84350206249421b810b0bd205442c694a1219a2c2e2698e70918f1ad4689474d85a2429a331c7a523810a963898bb480c7042c031408d808e0a9203fc80b1681018e1338437086a10cc04683cb0212040c1be866300c602dc463807f0e9a3b3c11884e109ca2d0c5858bff02a231425a1c6cd0935231e1338433086a042403180b709c6025433184b906fa2ffc1a493eb16c101fe03f8be905851d360318267086610d408480b709ca13843318231011a3b3c21b83cb06c22ddc36685951c391b36232846713c5018e331808d04ce0df421a84370796153403195e716ed018e1e581090cc6099c1be854d011a12e40318433086a10dc3668eeb2bce2c2a366cbff00c6099c1be81090972198c1188b4307961534046874d2bce194c2198435086e2ea43668ef10c5a12b464a474d97fe099c1be8063021212e4463874c96172ea41298afe8e9b0f2c331826706fa1534118806317fe1fec24395470d461a3c34881511e7e3c9cb0a80e68cc7023408484b904ce0df4081806317fe10cc21a841f086e0f2c1b080af16be2c2c4638b3f0cc61d345b994890d9a05f476846639d8e3c740be86630e992c2e1338435011a10dc5858b710b9e2e125afcb5f0212099c2198435015e12e40318edd1dc2054426a8e1496bf099c21a808d086e08d45944b439dca3b743298ed6918f33fc673865319dd023608484b904ce018c7678433086a023405788c71e312cfe4139619124a489427684f316bd231e795815109aa3882046cecf17fe02345a18ecf18cd0236463808d021212e4133837d0206018c7678bff086610d41e58f192292)))) (q (q (ReplayFast.packedGroup 6 0xf3c14382c28e3710e424b46178cea185a374c1012af103ee07d805103620df42aa81168d9b407c38b90148acf13dc2b3937a8d6333b40f8469380ea1a4c264468b8a5a41ca333c2d714ad197e3dc92c48c871f143a046418622395429682b3287a03341a980150046569a31fc9370f2a244435887e08c77177495b45e988ce3e9a2e6c49710f611840b845cb888648d2097c435195504a609781288b9310dc24a4137823a04da2b7c11d0a6615c48f681368a9b470c49186da8287050c03480672a51050e0418085055a050a146c64b0519152e42188ce89d31ab429088c48987057491b8d7286cf0d8c1b385bd296512de2d2861d258912168d488ce88bb2f346c0445b8f5e2a521e1c17903722be21c4cdc51952323a133c0d523a509263108d2a838b161c25a415d81ea3602084cb5b07ee2d92081c8ab002a4a9c27386bd096a12dc29a9258818b18a4316903280c70f2c1338437086a10cc0318769018a05740a8845b00fe08c4084810b06fa040c0768dd90936093c1d2846508ce2aec07789d3114a02dc38d923312961cec2c081c504920e245ba90fc87132ea457f85cd078618b41928388849342b48a68e9908ba420a0e2d66517364542081c10308b6439c0a8807f0462040c0e284770266092486f862b203d092673c8f43203d040e0e2807f06820d2413384870462040c22d815d018a10d420f843702721214261820d0cce0922242c77b0ef21becb3284851ab205e469c95af103e13a2242c1871a95071603f826704620df4085845b02ba03140318769086610d421b81c50e661de42e4871b19f6341c31683c30419071603f834904ce0df408480c500c61da42198435038a12121e1c3c30b96173c649448584ce121c03f8349086e10d421980630ed203140ae823102120df424281390986083422d8ec28987551c03f82310206018c3b48267086a107c1b09619175656bc27986432ad11216781834903890f0e40487ff194d07164e988a52ad901fe22d815d018a099c2198435083e10dc1e58361029a04240858103015e01fc2438b2907862cfcaa381c518e63b345928f3a87871de46ac8e0d1bd618bc5be8b7f0fee2e020e2c3610796099c21b841f086a03140ae845b029a0424081807f02162ca459f81c504933efc80b41c5890e10d420f843707ea0d848ca83c280ff099c2198435021202bc1be810b08b60574062841f086e2ca41248b3d15fa2d1c59c8b4500fe1d240e28be288bb0a6c57f407f968e01fc5a243c387863244587445b82ba34121e1cb29160a2bec5878bd3161a2c04242950b17910e268138bc320490a3601f8889095d083610688ff17dd083640a880f17f507b63d68ab882bb0544031815d079609ac11a8dd905560f2c0ae836104ce018c13582351bb2121c8ce833d021210cc21a8389015e162c20f83c3051a164430d876908ee04ccaf995470df61ccc33f84b513fe214c27081b703da1314681820d09d10f0e69282830c710a361338433083e10dc43b961904ce10dc21a8433046a16441e5815d043a21dc1ac8103021222a430d847702660d841e184e717d21b3431c95f32a8e126c8ce858b02a24a8437c8619036e07b42748ceb041b0a346a5820d10c620e49f98cc28787099c21b8435086608d42c883cb00c60574135821d10ee0d6408181091152153430d8477026612d436d941f0d9a18e427d86ab09ea190422d86990936162c0a892a1192e551c19e960500ee06dc1e1828d1a96130c22e84e99c1258546eb44c39a825854697445d841a218c430883925024fcc3918cd2878733cc67784cf19ed0a361468cfb0bd2338a146c6671f7e3562141c5bd2c310576133837d021208d42c880630ed20f2cad8815d0936119423382830c7e0a3433f858b10a50a3603183cb046a099c21b84330ed216441be95b102ba126c23182830c7e119c23283a5020604241b0828d118e53ec36d94090d2a130c7fc415d84ce107c21a810306460d8421b843300c61da42c8837d090e162c0ae8925012e551c37483c282bb04240ae82350b22099c219843508ba128c4e984b510a613a43bc82830a023c4222ec26706fa040c2c880c500c61da4219843706c255b414695b128110a361338433086e21dc1ac843500c61da406282350b220df414684e909c6278caf983c3ab520a0a146c41113fe266cab642898946138c36d867e85070314353421d8822266a0aec235018a099c2198435083e10dc1e5815d177a2efc5d98ba50ede0f0c57e824f175e15bc10e891a849f118c1a0849a843b24dc1ad898708b209fc5e0898f0b1608745db811f172d05762c880c504ce10cc20f83f502ba197c1278c1f18a630f43c187451012542c5f1424f84ce0fd420f8433018a16440ae865f0e9e093c2c5821d050620241448783123a22444798be30a8e30fa144cc1d0d163002141c74f018a018c1338433083e0fd46218c5b06b61e4c3ba8533181a0f8444c889d1146230449a863b0f821afc3b4837d0a9612ac33f421d88ce18241f583e70439093e3a780c504ce10cc20f83f5049e310c63687f908ba24ec37586e717bd093e404824f126624b448f8829126e1e0c6128c1d0f220a241f08c0082bb164406282670866107c21b8c2318d6315462283c30e920a0c63787ff02ba524a141c267086e16442198c55018a31ac3a483c3145a) (ReplayFast.packedGroup 6 0xb1427a84eb134e269411486ff085e0cdc60389f704aa2a4a114c4f3003a00bc3cd8a07256e301c08a8117151e08a45f849a7973e2ffc91a49a5973e300452748d788ba13d427186db094e1b64411879b09460074275870b11ae1bfc38e869717da0d040598ef691af128c863443f887e128c857443f8946117427a84e3239a2e7c252843f20f241dc46b86db09a639744d2898501c60d1c802847f153d26962519079094a41dc5cf84d31cba1ed460e907a91af13d427191cd0946129483b84a9005613ac3d791fd20f6062c46b89a51ea603642698e5c934b18a427a84e3239a128c252907709e613ac01780a1106e20f442191c7235e4eec534870b05f606dc7d6908126b21bfa46bc4a32c0d10fe61084a3173e306427584e308ba12a427a802b087e47f406282d3007a473425289a7142a269423f88d71c99285627a84e3094e1b645fc879b1045269604f883d10ca20fc45087af01361b445f0841d083230941b483dd036e26924d3c4a3173e306427584e308ba12a427a802b087e47f406282d3007a026c8e6935d0eb22ae43d0879b17c6028c41f883d1142219450a8c07134e1b444d281b7184b128c1078c251c990316062913d0c5e40d2612c4a3094a34c446bd03109a640ca21fcc19013613d427191cd0db610fc46b4c1d973e13cc271801d004a0afc60e8be9010e164c6124c1d857e00740128347010910fe0128bc9173e307427984e3003a00bc2ae843f184b16542f24c2389ea13cc1e98cb7092d30766128be9004a13ac19c8347239d235e04d8b9f094600946108c23183e18e46128cbb11ae06d460e4c2581ce2f92611cb9f003a00bc611858f0b2a10fa611c4a3181a1ed40628ace981b128c6068e90984300945e44c1f98122b2c4048ace983348dc60c4c1d938620244df4c19894639ac25190bf094612949024c0d8946129489e84d322693026407881515dd301e5cf83f7142e201440b8a832a1e29ea50ac7af173e285420e8c01900a205c535950f14c52ffe9ae879b17d9201e52c880714d52fee2518d7897f328c43ff8a2897db2fb4402881715e52fde402881115ed2fc68d58cb4934b13cc2518cb5135a416c1a189a497db2a8c3ff8a9a97d701ec4cc4be997d22a7c4048a9a97d3205c4088aee97cf205c5654be5930220244c24be389e6128c017817702e6235a597cb2f0ba92f8627984a3005e05dc5f093af224a06047e84be189e6128c0178177031605fc9d78fdc934f2e7c2798a31134e286c3ff8cb510f60f4c5144bdf83824cc25eec3cf06d52f6e26a8e2697a70074012935a979b0184988428b85161a525e5c97d0dce26225e4c2bf23f12f0e271801d016602c49a19504880f47bc1ffca6f135a101c1ff93fd149d2efe9bf8a8687f30fe450d83fd149d0fe61fc83f714292ef61fe8401145924163bd83a9075a1de44824bbb89c60074059843901612ede27a84e30cde41b25dac71521e12ece018801d0cde54ca5cfcb9f21bd2ebe21f85a0975b13d427182e3118d2eae3c6925a9753055ca2c4b9f8946432425284cf21a9101e4d68a6f080e2a7a5cdc52b012e16ecaaa4b97859e42924c5c39b13152e1603584c697071c44385911e96ff1cb4b044b7583a650ca2ecc6290bb12dce42288af095d2dc628b8061038202ec5b2d34115e12d8e2f2810d0bd52d860e6900a96b716945ad4b5f802a00642ba854109da131a5adc61f258928d651a8c650ffe318259ad10314563e0a2edc5db0bc24eba2cbc7770b2d28d6401881518d9222e595832b166910fe08a843f26b9213e3cd92108bc7178c95b463b8f3610f431d478588ee0ccc59847498f421f622a4ca47101a290a1e2c3c5146a1522066c46508c603322a4c7490f09115608d8455131d04de2998137109e15221b5c463067a126a192c75104a20dac4458324826b0ee43a8840f02692d0e19e8722967f4c142ff4b2588824ff2583c3cf06861252192c3252a412c1630f861d1fed26e699680ce93534d4c7d291f88adb0ee42b649a5934a26a412a89b8960308c48da413d878e10cc24a407f827a01fa57fc77b05260ec257dc6f905261bfa54ac03d05a6027a371c50109691b062d28515012218ac36094550dca1b8c05f95070bfd2a46229827f077a4d2a38ec6b50df119762d085990f0e50a232dc65b0e3a1972515c2ff218d1d1e3a38e031dfd1d1e701874693771df4a6d49b189f20aea154d39d055119a617486d68b6b00fca64421d8f9e087207dd25701f619a22b3c5b50f3a17b210ec99b0ace08724d7c5b50bd9267e2ac9548930f1c2c856493fa53a24ee0ea928a851b150c14649379a8e356c2a787c6926b48846bd49338efa1dec262485fa9d2217a496d1a9237d249638b90ba923f496492b491b87360e5c0fa443f887e0442488c05309fe159469344f98b6613e4276926691ff0f1c1e7827691e713d427182ed118f227436d48c185d233f218ec3bb0639228e2ca8086913b1f143e58ab8912316943d8932891131424025819523ba1e5c076485383360b844e947e384fe0cacb09429d84fe0ca414e47e1857e53aa3e0ca8d1126503c2ea479785ca22923cac0e123451e462de816e847f18d411f4783833216dca8c939903e91dd603580868edf03549a147458596427a133c2dd04cd1cce97881cf031a036c2768a908c1714ec30585c28e47)) (q (ReplayFast.packedGroup 6 0xdac1748407014a0a645cf84f509c6128c00e8025094a2a7c36a880f151e14c42ca9077010e0a6c746436b880e0fe4052832f143509b620383f9014a0a64251826d14360cb485782c720b50cb6018801d258109b6114840f05de0cb413684f509ae0daa31ec4a3217d135e196840707f2029435f8b9f095212943688a9306561c3438b863d146e093432d88f111ea23e445d8915152e465c5f68aa310062a3c26b859500f62632196c0a505320cb4207822905dd103e1fc80a509ea138c25184a505d625a405489ad0c7a293c32b86d5153e103c29891228caf128c3688a9304aa416a31ecb9f09ea12a401584eb06c24d745f48bed0da2269c3bc92f28a93582c128825314b914c654f8b9f17d21a5c4078a97151e12fc2c48a8a880f128c11490a087f3128c11490a1066602921b1c4a306c622746ce8ccb053635921f7c01d004a480a1b1cd9b19920a6c6b1432d806200743378276814b08a435f8b9f09460cb41f780a50eee1d6429884070b1e1614610889d15720d8c3cd880707f2206c50043f9894613ac34d871d07f218f2203c4070a631d643bb8361113a2ae43cd843f100a284221fc9b31669101e3bb8759094613ac203869b087e14c455c879b0e3a152431ed1290e1a43d22a4c4a308fa43ec38591028a63366c23e8da8887f1afc2518c2487f30fd41fb83f914ee12fc5384407803a00bc40d8a010587165408a40a5814a12a425284070586465c34f42c3858610265f68b9e880f0b0c5cf8bed065a1afc25184a70ef21e6c610882287df0cb41618b9f09ea138c25184a713ee0fbc59a8bed0ef21e6c36c8d7710450fbe16189f7173e128c27584a507de2fb4551869b10061c7454b8a8f0dce162489c84bf15150fbe161832d13ee2c9452786d115261d5405286bf0952128c2528779232e1e6c54b863d0cae23ac48e8db115361d646108ab8865b0b0c5cf83ef06590fe625184a521f211f4891432d85862e7c1fc89f6814b0b0c5cf80a513ee0cb41fcc81114190cb65cf8229058602944fb83f90eee27b42518759100a0cb45088d9b17c10fe64fb881714110d8e3bb84f509c612a401584eb0f4247f4af040a585862e7c05283f9146e101c1b18548880f2e7c4028a490ef213d4275889d073e478437e88170d36290a1fcc0a505862e7c25183f9080e2fb43bb8c18880f128c3bc8c1887ff11cc8f043f9858608a45cf84a3004a13ac4d08363018a033c1fc83ff15de20644008acf28fe2bda1ffcb9f102620343fe947f15e50fe65cf8a9f15361fdc4058aa328fe2a3a052c2c3173e02941f7cbe906c713d4271869d0da903167ad8a2b214102965cf82c3014a0d8c50388cb0f420ea455c875917d902960528b9f04520b0c06289d509460fbc8578407094625721f7c4a3166a0fbc85783f914de102452543ef9436205c51440c589460bbc46b8b35176e286c51489d5100228c45038a1707f242ba052c229014a19bc06282b909ea138c36a8a0706c62e7c01284eb11961e841d4846b1572033c3ac8bf8818b13d42718031003a0bac05b8acd04f20fbc29840a5856e0a9c15c866f058608a45cf84e30952128c018801d004a13ac252872307fe0baca6780b3016e029413c86951ace0684062923501da1cc43cd80cf26ee18e45638a3d087e2b521ffc723056e0a9c15c866f0d7e13d427186d927fa0ffa4aec47d21410ffe251802509d630844ae80cf239e03bc4fe92d71b3a36ac23e83fe92bb128c074896912ba25944b0832d07ee43d2391c66f09ea0dae27186d4858708a427a84f309c6129c60083cf05860dac24a83a9073e119c23087ad10461b521b5c229094642845fd802f18020b0c5db842109e610e40b982ed05d20f3c1148b9f094635dc77b8fb906d612246038287062e1c8c98a8e5a980f128c4d0870d218d268627a84e309d61bf434c86d486d70f3c251802509d6404424d836b02f211944d080cf03723d6a5dbc4f509c61b6a161cc01079e08a4161849509462fec60c4b3589ea138c34e86d8858708a425484a3004a13ac25283a508c6119c23280cf27a21a541618bb7057203a45e58b3512b92fe60748ba993021ffc4c442c3873e0ea444e8b9f04520f3c1d28467093200945fc82c317520bba5fcc4f509c61b64337869d17f2138c251801d05864b4446b4c01983a28446038c0104522e7c251802509d61ffc5048777184e118c23293d113da033c3758b34984f08a435f84a3092a309644e8c2181ca36ea60ecc07180208a4251877908ce125460ccd771139301e6008229173e0e741ca839707a6227450484990ffe20545088a010c6a5072600c229173e283440487f9101e28245088a0107a630049164bff97fe2832409c80d10262b2a600c23712ad2ffe4048a0897e30e648eb4be38ef22f863cd8ab891af347c7868f05058e3baa2a4c549146d1bc634e8270887f1bc4863442f94862024523422984522fec22e8bac84532e7c27a84a309d608a46de946d0e16372a114c4a3217e10fc27a84e3173e235c17282290daa128c2528f1509ea007401284eb0e163c7c2178be90d2e1a7437e833b010a26962698e1a885f128c3858f1f09ea13ac19c83470dfa1a5c5f24229894610fc5cf88d705ca13d427191cd08ba12a401584eb23fa1b4478c86290e163c7c114833906864f4491187590d5108a62518f0d1dd6) (q (ReplayFast.packedGroup 6 0x48b43bb845d175a0dac2c9875d06da0cb425484eb09c60fd427a84f3003a00ac01784a52762043c0d6871b044e1bc437390030d460f048cb899107720d8a1b6c01d004a021c25384a90eba483427183d3245a13cc0178435086605cc2f58407044e0df480183c1132228044da807b06da3b0a1e0c62d0c5e435a1b5cb9f010204741e98755134248b43bb8467092e11745d6803106d61c8c16d869d29bd0dae0528b9f101e0d0e4058aa6865b203c52c4297876e0c9213bc1c71f3d07b62a388cd1119047640c835b014a2e7c4078a8f0b1e16242ca8a87151626342568533023a2a4c34e86970a6227dc54b857107820a0446a88fb121e1a14386845681030d6c5cf808111ae0d6c040895d01020d6c400858f101a04f600e802f022102064008081045e00bc2c7801d046a0442040c8010eaa13cc25384eb094a02041d3839f08ce119423081ed09122b5454189e90c2a1d7c2c08a6b1582100495c4081810220041e98495027a0cb45cf822709ea138c36d874706fa1bc2113c80f144104f6040880107a6125421c813d0cad06a64079508810302945cf801d004a12942478277065a101c0d480e126860d0c11380810cb509de5cf875513421174247848b10020f4c3bb897f0fe21fd491b89a7232a21441b589ad014a2e7c27984e30062007401284a506720bdc14b869712c209da4d6c4f509c600c401286db0daa0ce434b8296934f13cc27581d70d0525fe40084f509c613ac4bf83390dfa1a5c36a880109ea13ac4bf83390dfa1a5c0188343091e13cc271801d05ee09dc91b8b63134d25fe247836b92fe0daa4d3c0a5173e129432d49a1901e2b524bfc4f509c61b6c40080a5173e13cc25286f1246e25865b1865b8cb61ed43d98eb309a2459232dd0b921661ec4267840d89aa3a721b5c4f509c61b6c22e848f091620041e9875509e613ac9ae840d12c2089c10b836b0b0a184432d946a92c3123c400935d0cad10365188a6b081a3bd24aec22d12d120064008809173d247648e822f046e253248ec031003a009401789b50456542248ac461078e107c24a480186b62a6c5cf8915183d1d565cf87551001245611b898083db13d427983a908c207b247cc237093520063ff87f915dd1d563ee8b9f0eaa20042c788f90ee6245453380a50b12165455e8999095a0ee456e869d0d2e28342b78ae68ee7163c1b08772922b1fe45cf456f80f612fc2b748f98ff22aba400c7f910062b3a3b9c77709ea13cc00e802f0b2a1d7c55c87ad08c247ac088475586b62e7c3fc8a9e86b72e7c1ad87dd17ed114655784ad15b90d6e5cf847717d2200457b8b9f0952129c47c869d0eb61a5c506920d15ce1d541de8333050229fc3b985890b2a0d6c2288abd133204744c7886f17d60a8247cc801014a2e7c56e8755095a163c55748f795c212b455948f588e6467a405c4ad15891ff640587fc91e3202c54748eb803a00bc2ca821a91af203c54748bb8eb220ae22e8be28eab20443aa481997d22e7a409c4f3005e05cc136816e901b08cc4b4480b9036201456a46f1806200743788278900f206c5f3480190222e7a3fec80315451c8e25484a30e451d5640d8ace8e471d6c33f46e78952128c33f869d25a519ae3ac942a8cb71de42798031004a13ac0178611026248bc1d89195128d195e5cf801d005e043c08b82350b26307a31ec43723951646b0690c489af13d4275813588c656ea052c4d7014a04d226bcb9f0e2218f2207c40f0e221c148a1440fa2821c2c8a9440789c600740588347016d0fbe516836f901228a21b1ca21140228f452c8325159d0cb6271801d080d09b630487f284530074017810f0b22045a09ac4a32189029635f84a3184213d4271832d0daa19ac1b1826d07a61ddc36d80a5053208a427984a915720dbc219843908421eb491683ef026a351c60683f90462164c59443f9803a00bc08741358866165409a436f87a613d4279887517a2125209ac3d309ea13cc21c84210f5a48b40fc8237044626144b08949129a04d44a9436389ea138c19686d50cd619bc1368229094e0dbc207836317f6208a1b1cb9f183e0fe424c91ff046a0d8a207c6bf094630821fcc4f509c61b6c2108b9f183e13cc3d68467093608dc5f24135823604d21b7c4f509c61b6c1368229003a00bc1e883c706c610e40874363973e307c00e802f12fe043a196c26d014a0a641148b9f09c6128c00e836f065a0d8c1fc839d072a227450a849911ae101e05b822b01650fe61368407014a2e7c197832b1452284c4ad8815049e08dc510436389ea138c1b786d9014a0a64196826d080e08a400e802509d60f4c34b832f06560fe4509895b1356539c580808706c50fe613683d30eee101c0528229173e128c197832b0e1a284c6e4889d29cd0dbe13680a5053208a427a84a909d61294368843b17e20dbc1e9887529ce1bfc9b7436f845209b421d8bf1014a0a6436886bf173e12a427584a50d420fe434a93d108c6539c09e83b3081e0dbc57087ff15b10dbe12a87550cb623dc415836e881f298c3ff8a6a87f3029414c86d1195a09b421d822909ea138c254802b09d6119c3cd813d092a0e541e891fd256e0dae00e802f022909b620383f9014a0a645cf84a304da0dac2078bed0ef22fa4195870d113a1b4451b953b1b91103e3bb826d0d7e128c61283f904da) (ReplayFast.packedGroup 6 0xacc24d411f877613d425485f10c0a2af408f896304fa09345578767051109b604084a9094e1e9c90687f304da50d43b385f113ca2af43bf8aae885f0204042823708ce0d1ca8284211602262c4e1881314fe2664923890d13c9100e60f8b9e87bf0204533835b0ef214cc3d38a7f0ed22bbc25484a5078e0f7c1fa91ff276a09341358a2d141a1a9c201832f232e270c523810d0fce2aba1efc3c708ce1de429987a714fe1e3c3b48aef010a13d425484a5173e16cc60f9197046e10bc24b849b08660d241448a0d07be093444c88730fc516ce1e38085173e307c11b849b06921a9a2b7d243141915b6484871885871d84415411d823a2aaa0afce4f099e394208ec4ad15b102165cf815f010a0074017811d12d2205c4c0858f058514c63a18228823b04741b0876517c62e7c0428969100a2622212c3610eca1d02203c7772bf90e563cd95e082bf057c5cf4297900e2a3c40a8a9a82bf057c4ba425b880e23c20afc085103625a2042c297084a0e541e38495052e04741ca83c707c22624212808512da042c0af825b129a138c00e80b109e6129c27584a5074e11949cc962d0476254c2c085dd0a6225c21cac15f04b60e52212c15f023a096c21b8395803a00bc443415f823a02144b6876304b6253414b84e3003a02c427984a709d600bc2528499086e109421d817312ca256c1ca8be3131615b424d84652c5a254c2c0815f045218347e0456d887610dc1ce83cf113a4b4c3a34395852e0e541cf849a867b200c3ff8aca852f0cf414b8b9f100625d219ec45d023a15b43b18be313110a5e042896d04b6047427a84e30bba08a421b8d61239a1f5a12dc11d003a00bc21e8297173e117419e825b178600ac8f5949b092e04541e9863b17510cf619e8974805710f427a84f309c612a401584eb0752118423291fd19690cf619e811d087a02144c4879b0bc625b22b6c08512d9135e3b18be286db13447544297823a10f40bb808512da24745cf88030bc61e6c4c442278ffe205456a4085823a12a4018801d094e00940178b9f010a1de43cd82272a12117440a87410eb22602113c11d010a46ac4a9943712e2047c233941d0be21e6c3bc82970952129c22e87410eb247944c04085814a2e7c14b82990a8613d427584a513120cf44ba87ff1302165404285891292089c4b8807b0d2e1be44be8bcb29750cf64018b9e852f150c08e8957052e0db44c48b9f014a1ffc4c0869d044d0a5e4ab854309ea13ac19e82970df10cf626b833d079e047427a802509d65074052849b27c61d4c37e8699044d0cf627a84eb067a1bf414bc699052d151e26885468a9308d48da4547899e39fa299c4a9094e0d84b2345318bf225aa261cfcb222a3dbc88881c7139e122685282ff1ebd0a2e25484a505150d6e1ad8081153d1166040875515ed115e36586c915b9021600e8025010910e62fa8ac0854316cc15044078c361ff21f7c75b0dcd0ef638b8b82853b0ef414e43e188ce17221e0c7790cc50ee62848acc842f2014654407f846201fa097c217025d0abe31882ae876f012c6d943b3862639521b7c5250d250db623391e086d7130c66240818f5e02021b1c3612b490cb60bc9360864b0ea49b443058b663432150c737280d0a06ad8921284a70624690425191de49320d4c08106b62a7c0d48341130906a65cf8081159e0d6c54f8c0909ea138c018801d09d61bf434b8add0daa1a6c506811d068e28b413a86c904a627d208ec98501032e7c0d48c1f173e202408e8b9f0eaa06a419684670102094421782810932126c1fa83b3079e0f1c5ff8a6305420c9403c830507de2f9417680ee860b06a404080a5173e01e45f2829f943203b2140c1a913020c8c5cf81a904a210bc3aa832d023a13d4271834706920dbc36d8a090d960d8c13f83f506d629ec22c91f31136436c440830484a306a408e825106822602128c1a9023a2e7c3aa832d08ce1de404080a50932126c1ca825100f22f9407780ed11e648ca128c1a9023a2e7c3aa832d08ce020424d83c714c61d4425284a9232e2b941e78bff05020f444ca83b309320fd44c5802f053e09441f79505084226fc53d87930ada221441483e113c22f9406195d0854306a408e8b9f0eaa0cb4233808109360f1c53183d1132a0f3c5ff83b309320fd4195827f054221c4576856c86d7119c3d383f30846204a1b1ca072172101453d432d90122bca14bc227014906a60d4858f023a0f4c3bb80810eaa029414b8c23092e0e7c2338ab90eb623da12bc549140a27c412b89ea852f06a42c7811d0eaa029414b877311ee2acc535869d0d2e16242ca8a1115d62b044ce83b70add0a5e1fa81a90b1e04741e9877701020294233922d08ba2eb41968363080e2eec05491eb049e1bc4391829686c7020408e81a907ea0f4c9168777014a11745d6832d06d6163c1b1836d0672089c0d4811d08ce1d6c37391eb11d50db63bb845d175a0d3c16d8723044d0d8e040811d07a648b40d4858f014a13cc271802509d6093c0738347019e51fc3048a750c721a5c2f6812f052f0d8c256829686d7007401288a2852f29045028a25052e29721b1c9fb1472287414b8a52865b163c052869d0692089e4bc84ad12d906a608e83d301021d545cf8031003a009401789a1245a089c1a481a8844f2e7c040811d0eaa26841e98467092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4025937102de4e640fa891b024604ac3b58265021d0cf62a3910509aa39f218fc44129090b0e030851b253e000c9994295803a06642db80f9275e4e64a8c91990a0e012c9b685eb279a181c110891b2c0207d2147c01d08da27243f9426b879209ac68a4289803a0a3c14a803284db00747d393ad07d5096e1df8455243d08b60bc8225a5ba34b210dd1f900ae4cc20d4c2d50e8905760c282d9014104f60c38bde823b00f499840a58efa165a00ec01d0149037634c86f8810b0704360408180c225da00ec01d010100c6b0a90d0805f0e741d4849480573cc4b0a8f22804b03946b6401d827a00c40128595005e047400e821b006100960178031094a009408e8eaf0056021400e80dd06da096c118821f04da161408840dd810a13cc2758615043e096a012c02b00620214279801d004a13ac0ae80870d3a2e7c0d4825b01ba087c30a41a9973e00c4042858f046e0cf206ec031003a00940ae808709ea13ac34d86f9010a00ac07180d701ba1d643bb845d15721e8427984e3005e047434e82b9055a05cc5cf825b043e0c7c0d486d90f8a0bba0d4c9f9077a130a0aec157005504f601888bb0101047601880810eb200ac042801d004a12941158225045a2e7c08e869d010e096c1448be2823b00ac042822d042a08ac0408b9f00621d6427984eb04b62f8c1cf941d0c2216141a1408186b613cc01580850456087c11b823100621ddc01284eb094a020422c8acf13ca119c1fc8361027a16144d48abd0c2217d41b6402b8062021427a84e3003a009425281a901020b0c015845906b610cc4de846707a628b41a48497010e1b6c21a825707de115a015c2c3035200c4042801d004a13ac1ec811d07a6093c21e887b0932033c1a4808701ce00ac0ae8d670fad057600e802f077500ae08e8085035210f424c83490062129425483d3092e0e9412784eb09ea1d6422e8be30dfe1a5435183d90b1e04342c2802b07dd0476212811d173e100c018411d83520b0c5cf8031003a009434e8087023a057412d858f081105763ac815d17c504763bb8443023a057444e4409973e096c2f0801d005e1f5c1ddc3bb02290f665cf8031010a1114a4a840907b21b443eb884f0bc2096a204c445173e163c2f1879b04b50f660428445292a00c43ac8b9f08ba2f8c19e42c381022e7c0d4803107b2164c1618409085e16542c684330da200ac1a1c34310362efa219c08508b20d6c1a389bc885f00c43ac875b08a11026161803109ea138c20487590eb61b72204c409058600c41ec81a909ea138c2ca858d0db600ae22e84f309d6129421e8be3092e21ec24c860f005609b49cb836d86da133c26a8e9e86db0db48ad440980622e7c1ad87590b2a05745f1825a858700c40d482c3081200c42c980810eee12a4253845d020e1d041f7875908a1109601888bb06b510263bb80850952129c05487fb068e11741ad87590e810b0e0188593010206a404287390e520b0c5f1835b08a226f4083834707dd0b0e01885950b262e7c0d4808508b2041c16183ef023a525412d42c3973e23dc4018342835306a4161411d8e460fbc16d811c8807096c2c7833c858700c400e802f0586045a19ecbbf100a23da161c01d005e164c08741a980621ddc25484a7094a0d843af874105862e7c19e845906b626f461188eb175a06a412b83df8e0a1c4486e433d80620b0c00e802f07760cf41ef855d02210f7e3bb83610952129c3af87410f362e7c3eb843711d6096a19ec03109e6138c2c985950bce0cf21ddc3610eee021427a84e3113a4d7421f8bb3239a03ba19ec0310eee0d8425484a70ebe1d043cd8b9f0fae10dc12d42c3867a0b0c0a8893d17a50b0e01882c3077610fc01291f8877700c43bb836109ea138c46342c380621ddc1b083bb113a0b0a1ddc025136647e219ec01d09c602dc018802502a2021c4d98b25058710cc1ad4227a43242ca08fc19b2cb9047650c808509c61fec07694f505ce0ae41614031823e047404284a9094600942758b9f08b21d845f68227046e1174018834917ba0f3c47c84990752119444e80cf01da0ae433f4031823a117408f8b9f044e02145f6823708b213d427584a52b6200c424c83410dfe593c14040318ec212a42518031003a10ec21b889d24390b0e22192d2852f0bfc145c03f263909f626884cf1cdd047e08f811d0811047e08e808509ea13ac13e82370d52047c5ee86fe84fb04745cf8227867a089c579426d84da2b5421c89e884db09b44ed85f313ad09b62fb85f9156d047e354828b0d3d047613e811f023a1aa4042835b04da119c1a488f8851323f4a02427d823a100a136c35b079e1aa212bc25709a2133c75542579d4213548ae42299f4a1aa208ec11f0ef213d4271879b0512095c08e87630bba520429887d4823b2e7c114811f102e047212bc22908ee0a5c5cf42298ef21e6c144811f04da095c52e8a4f095a294c114827d173d08a63bc879b051218ec11442898952129c212427d902a2962136c11f023a117426b42578f36047c22e84d7177e119c5cf8815068650d4042823706d21674a4d854907ea10ec1a4825712c5047e16183df08060d6c0428467046e020457783bb04da29fc08f9495153a28b45de856e823f0204042823708ce0da427a84e307ea10bc36d827d23aa23d408f89e484fb128c60892d3056e) (ReplayFast.packedGroup 6 0xee6546932302ee024c2d586ab0baa1ebc1dc433386660bc4414833305e2133c4ff87111e4120a6267882913fe3c7221cc52d0a0a1ad422b82bb28da10e2365c0970c8224f221cc43921ee1b2a414d3e91ded102631885b114a2141427582a18a0a102415042f186660bc441447398e723a5218fc71122a10bc617884cf111e0c7a426c7111d31104638a9438863f02e407a855d009646640d78d67109a0b840768151027e2034afd831f0b0210445ca859d109f1ddc34d89ab1f4921360d7804b271e134c735880b8aba054409f894f2bf616049ae859c85e3202c26782f090574e9c7ad42f1a71e359c8cc871505e20b8485042f18d7e0bc406a8f5a8ff71c543fd481381b23d42405c80b0172134c26788130aba223c6b381af2332012c3cb80ed02a204fcafd93c10b021672405c82b01ea202c426938f109e371c74a8d711f01213e9c784251eb5202e0d79199009603543cb880a909b01e48cc80f501da4e3c21291010e2e45521d7c0d1075d20ae269888f1ace06bc8cc804b0aba141c07a882b02a24ce409f880d129e57ec0168581164a16742f684110eee1e1c34e869b0c924882415c82b0f2e035471a482b81ea0a7c07684258d6a1094296946c90530ccc267938f2c824e3c8634819ac2a2862409d63112be4312406c1af251d1be649e86f890174e3c7c046f98df2286236ec6dd215a11fc84f480783de3052400d35f1f051ff69fc85e48ff74e3c73d47678e161c3c85644098f924e8a150c2a1261d0cce19984090ece1c4478147238e4602023f3c55f132e14a437e86ff0d1e1a5c3f6815b0b3a18142d047e382a203e40cb8a2e8f4f1c1c780476786663bfc204c4090ece1e7626787928eff1dfc27291dc8f271c44864478f8af64d4a3bfc19501f24ebc58747739f4a21e23b3c75d08132c64204475f8ea244023aec4cf21891d6e26791528aaf155c1f392588ea3037c3f047399f0203648804409886a133c585840909a639d473587510e0e02e43ad843501ea39a40c480611cee330c04a8c5919aa1ce4739475b90a6066c076929a8ea3018468c8e3c8813133c26987511cd61c1c38a84088eab0c4424b44099cee399c7148cc308111d462698e748e8b06542f9c0f9273217ca38dc52928de294237cd6151d6d0cce19986f9099e1c6a216c42d06991d0e00c93d68e374d7c9cb8ef68df31bc4267871a8de34b6cb1a46e78d0e33e236ec47b1c1d0cce26783330de1138e9c5869e866710d4373833326be3bda199d35f0d6a03d436e86f906663dac27188a9213d138e030818909c643fc4bb87238cee4e542b485430cb704ccb3344e38a12195c7e390ad1a5a06e49a0825286671be407a86b50dba010c284809526be054445487230e8606243a283330ea213f40ca80f909c6327c9858123072e13b432d47518e2e3f8a3a2c0f526be1ad436e8f5a8e8722a485747398a864e52199c061012218ac28784a10b564a7c69681b901e2003c001884510922a3443487c110ca4bec162820f0a860ccc9c247238e2e420a373c6e70e374d5c4d246f1899e1bc49af90a126be1c3c86346f9a6be4302378c4cf0de2134c712870f1c311bc696d84d31cf61c3c74b46e7a5b658ca36ec52d28da35c21e5c3b71f6e0f2ca8d409381264b3236cc6b50a524fec9e886fd0fd21fb434388230e821e1c11446cb8f9e1b5221ad0132b3e10d2364c48d087e1fca360c151190228ba352c5f90b85007600e8b9a8acf00742b34693803a24d2093c01d024d1a1600e95ea825300740944663803a34da142c01d05090aee00e82ba8cb70074a3e4657803a4cba320c01d139118ee00e926686a300741a8460d803a21321c3c01d070d182600e94d08c0f007451345f9803a1e722fac01d283517ce00e936c8bc700749a444fd803a46f2132c01d04c913ae00e84fc806700740194435886a13aa085c675057246b46a789970216525a2eec5930d49172e30885690ae6130434086a725261bf22e4c5bd2bda1e422d9c39120a5165e2de8d508adf0ba4a63454985c60afc0458927069e051cad545478572485407594ea8a670b7c33793b319b6500c9d745318046391227cc2b101b20b7c33793e7069e02348d94439803a141415d84f9087113d68d292e489e7010c0ca80f902a2248498544eb899e4042271c043032a03e40a88d5d12364c2a26bc151076d130e42c9288875f0074a72852d15024b8c04a89c903e20ebc212416b803a4b8c28482bb02d65262254c5a50c3a175221ac4351c964d7c80d44a7857a4d92252c6750c81109600e86b50a120aec29680951392109427c8687173a128ea7e871c892f1decac744599586005429680d50d1602cc273946c88af1ad4296938d28da1a1c2124455ac524072228c2e50f311116233941c881303d4204443fa6ee26e21ecc3d9276510ee1728d6688674c8c28482e5239a0acc9d9866f0d7210ca21cc2ef280510d626990128867172c139442f8316489a212c01d0d6a14b404b850513624bca204c01d009e2b4c2818095062214b427e8503009e4dac3d286fe8807158465743f98b420d6c2cf43ef81ce2bf21ecc52d0d6a0d9418886ff0f36394c91a43c98cde23021ddc18d104d0d864af8f7e83fb071c28f8181266107ee0fd8205040207f45c7435b8ece3f321a1c1af1ace02542db8122825700ec2574123803a)) (q (ReplayFast.packedGroup 6 0x57415f81510e8628bc82c81971f55172e0fc80f50e2220dc38388432b6246bc84e82fb0b9520363888e6501b23d623b3c76720c61c8c38890971003061c32d476790263962391c95f1cb1196e03081f90be21c8a287c411027212f421a84d32b210c7e17194468273134c287841108ba0c7c09c803d097a196c16282d705a61d9c21a880d030e18ac9f88837107a210c43291af05f620744008e74903b11749af82bf009242e4ad8834d08ee121c24682130266518a406c2d71ce24d7c871476788ba48dc3b3880199864b2a39cd2710cb9196e287831f0cb64d5c208840f007a027c41b88432b8246bc17d845d057e56c439c85cb21d21c4487647398e7243bc3f3c71121e51ce638395c28cb7143c9ab8411097a10d491b8e75097a53e421a4591a5221bf2287c4d308220c7c0308139007a143c25e90c109ea1644b038e6b112e10d40c3933326623ee40db81c1218616f4ada45919cd600f404f8837108646bc17d8591101a12f421a93332b82061c9dd81b7107a471c432883f11ca0afcad886b508ba43247dc90c30a524f4437e87dd0fda1a3c1e2815b215e1d0c17185c906991646b2090c6863f134c18f859126ae104406c840e8bb314ac15582bd087d164618f93570b21172e294804915a61f9a2c8d58b1ec90c7e18f8410878b18ac2ec87b508fe094c40e821302360f121b0c18703f217c41af8adf0b4a150c3fc88110bf6084c2b4865a863f134c415413991aa104409c82d305ae0b1407a84bd086a09c418f84d30b960d842c88505110e581a2e5d3e912be39d21b0c4d305a609c42c88e6b057e56c41b090c305420e34af4912886c30184162803d0a1e07049988177043a581a18fc0f5063e27fc2c884391eb50c7e4ff831f1eb65854660838d22510c7e8a996151f0104e601e809f106e210c46a84bd086a104418f850527d20d8426993332b824eec0db81391d2638fc32b88ea88131c2c74b4139a7d2141415f84090b96195c32081391fc5172ea8c8fde88134fa4864870b2a323f821b0c31f27d2235425e843508220d8407a84d30812585422b8e9686c34fa406c82bf0b960d847c281390e1619047c145cb81b24fa401e809f107a219431285cb0d6a0e347c28f75030a11fc10781b7037654647a245cba7d220043858f84863f27fc18f440f9cf21c4473a431f91aa03d425e843508221ce401e809f106e210c9dd81b7235e0becae084d300c2103c18f884d1d290c7e41b88b90a1e0afc9f5831f0b6218c429485ca863f0c7c8a7473988220c8c26987390e2239ac06c8f8491ab23549f488ef0821235646a841109a623bc27f845d007a09c431b92570ab219c433080a5244249942f281770356027441b8843235e0bec47882d72bdd23c691b87d30f360bdc47886fb28f61a5c51d48f1ab4639d2477c4d31019235e188849725e9103e20791550e0e455a46ac41109a6235446b845d08ae03649f488ebac3a3a5a46bd23727d238b246ac4d30822235420880db1b69235691b8e391c6923363ee93d0918f15ec2cc4411899e104245dcdad0a0a57dc4e08872913b4d5c73148598a0a18dc3e781ab25da1b523f3c6ff0dfa1fa434387e688232164208889d2141228e0c595da913b50e49af90a890b3104442c871726be2ed21e0c6110b3e1e1c1e0489ba3a200ca208c41109a6226c73d93571d09226e26984111cea1c5c9ab8e989133157c511488d8abe1972443c7cf283d22162f592ed0ec6153c3e193af0e8200b437348818fda1bfa43dc7131cf1203691b8e6a8ff71c4c83446498d0e1aec32447938d7624da27ac79321890bc603084f484e309c426784d3097a026c43d82f11102359c16e81af0aba1fec0a8952b101922060d7932313fe3a5415c880c90f706bc283804b0c6e517c2ae814d2a4e1664afd95568883359c2838b9327aa1104439d45f1042259ca6c48718e2e3ae242cc7172191214e0c793088f4f0b840d689d28de30b2c16390b884e3026c25e82710f4e1bc46918cdf0a121d72378c7a7099e134c37893c31d2920a637c87d48f4f026c25e82710f4e48dc2084819a62a0b0435947a7a78658d237cc5290df11d9e91b8e748ebf14acb154409899e134c71643b98a561022138c3332c8a0ccc1dc827110b11d6e17492e68bab01948fc42718baa09c453e96348bab1d6c53e87150ebd09c606f87e509ce138415882dd009a17541aa946d235a008c033893104e11d7e26790a08eb729f426794cf2189175615c85d48df316ec35e84ea87730ccc1dc87a714fa1c1c37c45d585ba037c1a74433a7320ec21dcc5d506660ee441483330baa0ee477f83330baa0ee4337875b05723c043af82df08651d7e3878ef28eb719bc07388710e1e1d6c16f82b327ce0d3c0288463089e0c823adc4cf1e0910cea8a808d048e4dba1dcca7d09a620641dc875b0866133c387875e8867133c74a43b9886a476421980df0ece19bc991862b0a1e12842678f83018a46bc42283b9032a3f8240cc4cf218110ce8ec843301d9175619985d51032591443948198666175440c882982323bfa40cc33310b217562ea8a7d0d7e134c41488191c7639aa414c8530d7e286441446f9899e431a2eaca7d09a6175437c8e3b1d29175626785d490e71afc43888191ded21c62678f1e90b3133c77b485381b239da414c715220517568ec80d11cd5) (q (ReplayFast.packedGroup 6 0x2e413b836b1112596c0ce85b70a0a04e431b942d29fe17ac3e193af005a283c36886e71b0a27121b5c27727d2009409c8e1f09a23c5a13bcdad014f009413b80a727d211f213bc50502721ad42fa80951df5029e09c86b51176029c162899b21660b1c804908d1f5e42440bd862716e1029e01288bb027212f413b80b9208a3fc479681b9008635a4053427781721ad401288bb027212f412c80a713360bb477d40a783de23cc24c8b1b180a03ac05380a9101509660e08276804b138c1b58025110a09621c5c4ed0bd21bfa146c5050daa0a342f2436b89c6096445d8025804a138c12c813912be42fa041d2f9087100962718259010604e401f809b0a8e009404d900908723d549998dad1f5d020e041836b049a138c12c809b02720e2c80a9501107a219441b88431b5a17c409c89491e8e4e047ca438b9aae10e2041c13921b20dac164824d09c60964282809b0d6a14a42fa86cb09fa007c00b80eb0106256417787cf0b6218c49c481470b0e184491e860e86d7138c12c813906d6257c87d436b8272138c03c836b04b20e2c81188c1110a41ba460c13909c6096403c836b0716408c12688ba8717369428286b5071617d488888c120de19bc97c92cf1ede0b145e648c18d6a14141c585f52222026c12684391ede018498882c505a6266c859487d89a225e23adc2e911f200b467e46478d6a14b4a36841307621e340a9866f04f60ddc3ad948e86f7158c1bd811489c74d5c23ec13904fa42fa12cc13904b24292012c6bf12a2009212cc87d04b225b409c815109c600840118067124211f416690b311f2417a23ed35f027211f43238837108646bc17d8d81092e20dc42191af05f61b644604647a8ca02844ba90790316191a460c139107a471c82f90d921be19bc460898888fb05449af81391ef63d54a32866f05722304674883f1f2a42cc1b488a108fa1ed40c5841c9243026c09c854720bd138e43e84e2910f210c9dd81b7235e0bec030851b11721ad429486fd27a21a0434787ed098224842b48886931b3e949a74985a0664cf489f487d92da0964a80883d238e20dc421803d049a21f44c2498b81f206349854989914642ca43ec0450d6a04e47af8d851b0201848d793bb05f606dc4c4802100ce1b6486f90d9114607f48598fbd034621f24c4cd811b0a3d7c02291f9055a226c86c81fd1f7a4a5c48684ed271624224c2c2592a0220dc421804502a2026c075808300ce25b409c8f5f1b0a360480a91af10020bec36c90d891374fec31a852902a20ab448486870d3616842cf85630af61d047d285bb1033077448c425984b20194271c13909be417a12cc2c92a0220fc4368243808a025c03286070d6a14b4a36881902a247e44c28921055a090c37e93d1019e1a6c2398d090c72167a121c0651242395c02280970c0e1ad4296946d01864df412c9353048604a212cc03d049a011404b80650d6a14b4a368e5723f2248414c886b04b2192c1b484e30dfa4f44067938b08e6226a271c0651242011404b860701864df407b93531e9600cc2c284e2930b011404b80650c0e49dc03291f908263e924c0c0650572011c1d9933692ff3e9499b497d827242924bcc139217d25d6337866d20f125c632b863503a625aa4b6c13921ad1cae241862d041d19763ea92b70e5619724b5c52909ca252c48c86110d061fa42b98fa510461a8c35489698d1e353210ac17502e62d8410a81d11f4a4a724b2c1391df5233629681b7018623342ff416b81a205aa4b1c03d2665258672f8faf211a257601b81fc92b700f466b8fbc92af335c9f88f9e92a704e480482c31f5d2536a398fda9293018409c933d1a5a3fc249bca0727a124d69918cdd23b1130e0dc84c292633904a208e8e923b0b2482f4647918242ca2e1c62116e114fe2e186470a7e00ca487c0f9032e045a486c09901f200ca484d06b0df923f628b961a91e742cc36e94ab204520ae28494ae827323cc09c479d829a20aa269c2e9259d04e626984cf027239aa342c685137110460a68da2864b14a41924139827259143ce841091f30df40d194668513553c144869491ef062c84f444d85b611323aed3ff0dfd104647984110eba04e416f82b12b9123d62ae924491e7591409c48f1830e0614898437f86fe2214075437f81123774478434585722e845d8866f195a011c17483450ade3dc466d940306fe1f14043874111e316342c9854091df1c5c7cd48eb8e2e463246ac2cd21692276337875a8cd31f3c33445678a0a4c6a226d4df03620df4ac340fb8aca159c07d444b8f9e06c4174837d0896113423083f2910f4d4c1d8473185be1ad412880e305621c9c398946d2aea1f541ac488582ae011c15c87432a4d0f26ab883c8909b18d43f48a4490571584a8e481d8346044a409c705215913e607184f8901b19bc7b8476780325242259c66509651c8e71280d91d7d172e74580d91ef1143e282855d1b7e21ca199c473157d09c622e86b510b218dc28281930b6e2214a00413989a604e20aec45d25bd04e620884bd02720ccc13892371c2d04e626784d3082204e4287905b0e4605742e5889d04e24d7c024909305863ec4b21856102a21f8c07c8115217234541e3909b0fae1ed423f921705ee31322e5c1390822143c82d815d113a03649af8f5682bb1c8c3b3880d20c2567416182bf0b96) (ReplayFast.packedGroup 6 0x336c65f83db106e210c2f593bb235e06dc17d893702e90f6ea1f90be851f009433d81390d6a0acc91b822504420634299422180c204e41108fdb1d1e257489f422180c204e425e803f044207f41b64225a39a48dc28282ba82bf0afc2a491f902a2019c36c95ab0682056e1ba83da814f25942e1815b004a1ad411282e30f32117409c815f014e14a4a36828f0a6e0c449c6955f27a21a3c1f286c90bb20d32053c139004a1ad41c682e30f3217d441e91c7106e230c14784c30a6e009409c80a721b2061c18882e308ba125c34585170b4a2b7c31087af119a21dcada415f8272009435a8225071a0b8c3cc815b0b8617d441b88430bd2057a2fac5f520f24024a27908a8beb00f480a93f121ad17a62de8d512775057e030851b004a1ad41c682e30f3204e42fa82bb0bd200f40af9033027a44fa0afc0610a3612f40af45f5804a1ad41c682e30f320afc2fa8139206644f4400913e8beb009435a838d0272435c2fa88451072513c80a45f5804a1ad417193bb235e06dc17d834d071656d22e1c5c3044917a683c84d11cbd170e01282e30f3204e485f8025112e09f20adc0250d6a0894171879908ba04e42e1815b0bd214a4a36828f0a6e0c449c693d10d1e1fb42ec94bf087d17a601286b5071a0b8c3cc81390bd214dc188852d27a21f7426181c90bea40cc7ed9079227e18844ad8517037624aa2fac7dd027200fc4ab8837118613440e48e411ca223f475445e9804a04e4147415b8b86009435a8225071a0b8c22e80b90a3601842f48953007a255c41b884311724eec8d782fb0bd606dc24b85290dfa4f44340868f0d0e1fa43f684c10ad2056c073834f0d321b5c3e595c682b70afc0ad834d091a518c48983b08bd74eec12c8139129241122f4c1392086422c4b18fee8b87009435a8225071a0b8c3cc845d0272225c3078271057617a41e08837126200dc66b85c28bd304e401286b5071a0b8c3cc889708ba183c15d806112c2256c41b8843277625340308139097a0884972836c844b25949ab8139044a0094147847c8a6f3dec2688e2e898704e415dd13d09a23a9a147c0d91ebd09c67bd84d12aed08969ab8271027242cc112828f197e32e4301883710864eec8d781b705f612ec15d415f89a20db409e815e897714a42de93d1140e255215dc139197e180c41b884300c2261415d90d9007e018428d8139027a405215dd043267a45ca147d357004a04e485f9237258d09c609c8505044a16dc15d828f1d7a018435a80990bea3cb4859802504e23b8499e81c110922194799862708fe116c10881770266346ca8c891b1a2a253a22dc6271a2109c609c8cf704e10a3e112828f0a0a16dc15d85ea851f0a3c11281392166116c0c2900927d254641699033036e342ca32445ba7d20184147822501321ad428285b709d614342fa81392166116c169908d20f2402401f8bde88b7089409c845b106e210ca4f93ba851f08941478837027232e48598a3f28ca04e454a9078851f14142db82bb02720a3c68e827088b74fa4301428f8132210c9dd91af036e0bec6c5828f0df61dec138422582723ef409c82251df50bc628d80610985089601286b505e214a4a3685e9027242cc22d921908ba08947af8311271a03649e886870fd2226423e4225827232e409c822520290bc62f4845b02723bec09c90b32432009435a8cb905e23d7c04b852d01b211f4280866d06ae014c98184bb0bf214da178c13905e245cc161904488b700942f4813908ba1ad4307845b1df61ad4012845d0c1e04e4859817f19723d7c9ab8139078220dc301445b82723bec09c90b31972116c2f5460f8a5a51b497a45eb82723d7a22dc17f02720bc48b9908d0392256c41e91c70bd619b41ab805308b612ea2f5c17f05e204e425e913f246e0db21e0c8b910861ad4294946d08ba146c03093bb235e06dc17d86fd27a21a0434786870fda13042b4863524e20f022f4c5e902723bec9f486b50a0a17d400f8097027242cc0bf8cb928be180c41b85eb1ebd180ea3280a3007a41e22f5c6b50a5251b422e81391086221c6968e5109a240ca2f4c139216617a47a6802508ba115c77d813919723d7c09c82f1211a258c82245e9804a1174282845710e5170e1108fda85e30bc44c9800325b1088626892371c81009601294cf04410f2e0a6875a8453060c7654025a6ae009423e40a782724052012c0a7045204e40128f09115242cc4b6850919be408c0c48d7302a23b8c7b7865b22224fec13b4229814e1ad411080950a1222a466f822902d6065432b8cb1193e048c2e085bf28de208c5ce92b7079514fe3038772845304e405382211152054411493fb1b0209de04a86b50a1214a4275946d0df2208c13b8b9d0c0620a495b87870b3908a61108ee3027208a47af44e38f82218a114c221014e142466f813912da22a411390d9027222a4859850919be170c80a4221804a25920a1c15101f201144b8867d031a158c2a9814307ce053c0c8874107d6518c3438fa50e3a13b4a71414381f20544022818d021e19f42a9930b26ba0e6c1cb82290b02050c411859f0b82088494b40dd8d6a13ac29f879f0f4a037436a43af8df2208c96742778d6a1be4411865d0da9029e01280a704ee04e47af8d8108490dae0219241012a019430383ae84ef04e475e8cf50871029e09c90a5014e)))) (q (q (ReplayFast.packedGroup 6 0x39421e84d506d64c0483882fb21fa4de45b5436b8a4a24cc1b5443d8782090c26a893920e23df21e0c3c1097610e412180dd087a130c28a85250a6618742d293010d1a0bec38e87dd1156015c25792a68a67145498082fb0a66540441b88430a2e02f2299cec51d05130e2928e2b0d1a540438e88370fba230c76292a71c6615a42889414878310e425d8243098618742d2930105f61494346871d0fba00f41e086b5135641c428885f109aa40447ad8059159207f442288491f7220e4474809f0bfe0b140db9297283a21da1e0c5a50c3a14449f8883711860f02261c4bb087a10e412185250d7e039435a84c3260241c417d946d09aa14cc5b58845107254044a290fe898710e425d803d04864c0483882fb09aa130c9f8883710862dac299cec51efd145e02b88aa89873b1481b436b86d64c0221cc24301ba10e4710907109aa3c6221cc439097724e41214439848612ec83884d5087112ee06e82430a4a384c28a93010d1a0bec38e87dd1d8a22ac7118057254e18742d284afa5c215a46cb443d8486149435a946d0d7e03941b58a4c85db22ac03982ec88733aec21c8ec51e3510e602c85150a4a1ad430e85a5149a1a3417d871d017a0f163ee884911d20f062fd8569254d0ebe3328bce86d71a34455830f28d20bb699f91950f1a2d62147c1831325090e06e8243004a4152121c02526ae42f20b5c6350e71047e02c813c81bb4ea422893a9004a417435f80e5023e090ca1d831306d603442968a81008605ac2848065012e1ad4a368879078229e406e4243a752090a13bc6b10191090e08f85e90d7e039413b9501059220fc4368439048509de08f828f086a09dc35f80e508720bb2147c11f0d6a0a3a176c02501b23c1c176883f10da130c12142eda20e513c7834277804a4d7c85e411fa752047a12ec86310c2215c421945a82cf0024998415f80d627ba0a1d3f1140620da08fc451004a3d74012905d0d7e03940af811f0a12025435a85290c8251b427585b9075e0bb40a88276823f145c0128143086a057c08f90cf008635a425790b104ba05dc0b3425d852a12ea08fc51702be010c2848143086a009412e82ed023e5974a0f8639007207bc21e83c518160cc460a425d8a2e00949af814302be4e5c85e90cf216214fc21a825d0312433212ec6250382010428a8af110c62184434884328ea578c866832b0016174c256825c8a2f00940af9397214512ee0e08af110c2264c7dd43c5837207047f4415f804a41740128f5d02be009486a87172145059e022880a82bf00940a184350d6a059c1c685e902be061c866415f8d6a0e3401283c50d7e039415f95b102bd0f1601e809d107a471c43288371186145421a8039219a433c1b090d482cf00940a18167086a0afc28b8ef9078a47ec32043c58a2a00f404f883710860afc1e244af8c5e18948b743c5a3f236b402b93df267a3fa20b3c025028610d42f48167030e06148964167804a43340128517007a027c41e91c710ca20dc8d38843107e239415f8515086a250c0b383c505f64afc97043c5857e56c435f80e5078a3f4c25d81e10db10f1635a85290dfe1f7421a8079078a43520b3c435007a027c41e88650c5614543f08837108653b48e3883b1162230c15f935f0c7217d42998167095e150c2f58bb9036a03e402281512b6e16822f5c533002610d4315832300f20cec1a385eb185a31d4641847f1bca2a420b3c4ad02ce36e48b745eb8c9617aa2fad0bb06c242da2f5c03d013e20ec4588533095e150c02281510e862eba2f4c0251df114ce78a9137227600f429944c389863be208fc043023d14fe85882c72145145e82e85171df1050e0128143272e5564851853f2195050e9d481428b870b34aee4549a15a443caee91108a6f0604a5a94408a671ed425b41439176050c228c0252195094617786d68287009482e802526be48dc77c85330a6e050c883871722d1050e2a4803f0d7e039435a8143058a0b246d090ad0b8618a47e494410b56060441b92c513261ebc40891090db618d44b581a304a2087c5ea41438a2a1afc0729465106e210c2f487171bce050c7f68181132645bc31a81a308a21b6417d9475017a06dc02b89c7112a47e20a1cde7028517a6a32883f10da055c85686290b863f242d58181297a150c02281a302222a8414c87428b8736840a1c6bf01ca050a29bd0cd1df214dc29945499eda1c5c7c745379396519429b853f8e2e435229bc83d238e1afc0728da1213e42b431495dd0f6a442453489711f9114ce87c87172275145e16990b089870b2485144a98a2214547c544578f9e267a228c1d70f1d0f6e0c1891686e70ba41b943d9a39212a21e0c065008a14fa147c045012e14b40328a6d28da181c49d86b284a31ad444d94ea814f1da43544025814e00942288139217e04e40538025272e4b1a112c45707b1029e1128139014e009416f82b30cde3dc433d8f1723f2134470f4225804a029c7298225014e009416f867b02721ad433791cd05663dc428283d923f214da112c28f027242cc0538225051e14a409c90b3004a029c16f867b0d6a19bc8e694c70566141465f90bf287e20dc3548843072a1d72112c0250d6a14a4a3682510cf604e411283c1031620dca1f809d006e3a3a147c0a7051e04e4859802505be19ec35a866f239a0acc96a94030a0a) (ReplayFast.packedGroup 6 0x12a48ad851f1f0d085689991351e2a448c89b86d907b20282043c0dd0cde1f0415c86a901ba19bc35a86bf004a0a9c3d287c1068a021c1ca86d509ca533c14882b9195a011c3c6854702ae08543f69462842b1e343c38a07059a0ae40238bb102ae1d0c5059463042a015c3f590bd0e82154c088817707f63be4a3288370a1a102c7c787bf22dd14368b18fe713263e22205d5dd219d0fee7878f77225a42dc7e9803f03f9021e06e86bf004a0a9c3d287c1068a0a4415c866f299e0fec3ac878f0816021c3698828810f0fec06e86bf004a0a9c3d287c1068a1d643ea87a10f3e0a4433782b9195a011ca67878f0f1a1a8c369840b0bf2143437b8fa1059a03ac0ab80870e86518c02b821508ea42f40db81cb1df2519436488371f1e45bc1c487bf93263fb2364d465106e210c05d8f892bba3e2a205c2b923f50fee06e87c105220ae433786b50daa13842728afb27a20fec17d88252a461b243d694eb01ba19bc35a86d509c21f04a67829101d6009415380dd299e1afc3d283450cde0ae4656804717621ad43c381570e82021c3a180570816154c0888177217a435416688511df2519441b90cd0f7e206a428cf0f1eee42dc83a8fd285231afc01282a70f4a1f0406e866f05720b7c7b8808d195a011c96a8291266d1b2629484e512961624364431787520c5c24b481babba456a405c2cd0fef103431787f70fb920061958b4a8fef42f40fbd05506da57747914127824e07da317c62f21651f768b08ea522751f2e251869b0f95128e35a84a28f97227406e47c1804a0a9c8659055217910368ac840d22691efe42192e11eb91d760c592c48deb550437a875c8b47507423984710b4511a63f984690df51e960728dce8f33076c94a478f808e2c9c7b8920301d51dce07f8130886b10d481e475d8c6a291239cc57702611b9e78388f7220d1b6678a818b22690b3616690b08da32d145a387f716910b3685182cd1df11b2e29e81288caf195c305462fa2461354744412982521602153c2a71d8a149435a868d09450a9e35a80dd0cde4ecc292868d127224241539324872304d41fd403980720e44317947720890cc619890ac8c871ad4a3686d70f96190a364c4cd0fda1862359c3cf06e5195e4078656807300e4b17904a8c5f189c30f9042872318bc1c8862320991ac6358861f0c524442193c32711151ac688b8623221d0cbe598832f11151a065b38805170119f640a8803171119ee99f93b907610c9e1978327165911462288817100a2e22332cafb10a1090e1b782428cbb43f40c58f048a931524784465b807e4b1232bc8151036322a307ca072a221272305c60b1946205c64345498a9243ea305c811101e202464246099036200c64746038ff2203c6444241847633c412045f598c630e42008c408bd7188c3148f3511aa445a2f4c5bb2789174e2b181128b67014404c80f90f7e49a229fc1e3157d0e3e3be838e895f03e469a817288a32da43ff8b6c88171334a36957907d212ba1fdcafb062e1bfa0e5c451216504260e5810907f6102c5aa4533845242ca266c47308de1bfa261c389217512ee2c184c6871312ec1c48f3a8977062c0bf8ffc88a3249484f4229ab2e08a4795443d907a2194698438983063b521b5c30f24624f4219bcbef0ffe2fca10bcdc50712085c4048c8c85230c3c9e884670699090e684933f23b500e601c85b281bb03742288243012a1ad429282910d1a1c744d586088523090c292868d0d6a26aca368337012a1424931836b087a01c4148433788ba0bb206ec0dd066e0094736824309860cde1218095066e190425d44c98f560fb219bc24311520cda261d2db004a130a19bc33725b6090a19bc025066e03747368025066e130e26a90bc8977142493185250d6a1a3470844af940e54441f643f783ba1fb430940b3809614244528cdd01650cde25783f7066e090c148c0950a12498c29286b526021a3421e8291121112be12180950a12498c1fb8071087b1494346871d099a1e9430544398096065445243f784860dae29286b5012a142493185bd1fa90cde12180950a4a1ad428482e524c621dc2fc926c8487090c19b905e84b7080412d433f88e6507219bc3370486114219bc9390a4a1ad434689ab26020fdc19b824319ea0daa19bc939066e0cfc29286b50d1a26ac98083f786de0c5a19fc45d0a4a1ad434689ab28da22aca34933f232a38144934337848642cc29286b50d1a26aca36930105f6037449c833701d22a5441b884308720fdc14c829b19a20cfa1fbc2d307ed10e673f8f6f00b202f428f8ec522210fde1778909050e2caa19bc24321660b4c29286b50d1a26ac38e946d2602037422e8a07066e0cfe45586a70f1a4cfa19bc2bd067e0cdc5a19565166e2ce41fb8b3a87831ed4129847f036e587c20c424384860f0401280dd1cd90f160e0818508b5090e12183c1004a13549f490bc8783090c29286b50d1a22ac38e89ab003e1822121c0dd0486396412180250782421c26a907120f50f061e08243004a41721e0c24309aa24e41e085a50c3a1444292930120e21a3417d8f530e3a0f145b543c1a0e23b1483e424381ba090c21c83c1087a336429286bf01ca1ad4980868d05f626ac7628eb10a220dbc49c84c928d20ec471880570f1a02f45ac8845057a20e4a808e80887b10e41e082430d7e)) (q (ReplayFast.packedGroup 6 0x135477b422184421eec11b8037007e3a4211bc09d106e210c7b08ac9017e390c0e38eb08443088401b803f0811088631484b7258a16ac3858ffe839709c411082ba82e3020c263858d04790426084822f044608dc0b8853302d72c343ff8b10821307dc10f822b02e214cc19b881510062ff207fc37d088e519c08995d307e614e41d48678805f03fc0aa93b301fe42b42b790bb0cde0b3428286d50d6e1ae427b94c7002e0c6c1758025039603a4017826504d204241ae83f081ff005c33782cd0a0a1b548e186b70d7213dca6393b305d600942b780ff03960c544be90a281ff03fc017c02f138a05aa07fc0e909a603fa166c119298e005c9d982eb058a15bc16694c7002e4ecc17582c50cde00942b781cb056e0cac38b870d21663cc48bb91432bba45f2195c0e9213e1524195870b1e164464aee911a86570c6c06290fd0f6a2d42166c2cd02ab055486a42cd859a0c5638b870d21b90b3684f85490272441c87c8f072bba442215bd0ad21be1c3c8ab84d51d710a9e2c4953684cb2cc43c28800846b1c5c112c1e9042b135473341e9863603146ef8b148397011c15c925f174105ae2f2822f0bd9055609c90de81ff18dc34040dd8992127404c84ea81071624263402589c2382a00bc0dd054e1afc01287a5002e089404186b50052075c1d986468107072c35a82a70d7e00943d28029002e03745d881550da614b4a36808301fe007495b81d7076605aa0e5c01700521ad40eb80dd0a5a0a9c35f80250f4a51b433786d509ca076c1d9852d176218d41ec81350d061d043c483b104f60de4a4b86f482ab005c01480dd054e1afc01287a501fe1ad40eb852d28da020c33794c72806076c296863507b21a0c91a827b04e503fe35a80170052075c15386bf004a1e94296946d01ba08941d98bb1299e19bc174864302aa03fc0e541d78a5a0c5444040ff83d201b42bf8a7901fe04c40a380ee839719bc1d8827b06e5055606e84a909ca19bc5d882a70d7e00943d282e9002e14b43218029026b15cc274402982aa1ad400b852d005204d406e82a70d7e00943d28225092a0f3c1e98ba082ab0a9c35f80250f4a03743378029002e089435a852d026a2ec4a3683b305d215bc3598643086e126c1d889fd285e021e07f92710e7100a60148017054e1afc01287a50d6a14b4a3680dd044a533c04381550b464f4418a8980810f005c29680dd0d6a0a9c35f80250f4a51b40418119044a533c4058029002e037415386bf004a1e9411294cf05d2021c2d187f3088d021e06e866f17620a9c35f80250f4a0ba400b852d0c86021c01484a30d6a51b404182250766533c9e88315039600e4077863916ce2d042288330839719bc93881cb056e09ec4fe806d0aee1dca0e5d27105d20dcc66d8f7115fe27f439c4087802e14b406e86b5054e1afc01287a528da020c08c8225299e202c01480170a5a1f2a014c0dd002e00a429686b5054e1afc01287a528da021c03283331301021e06e80170ade1ad4a6382c50a5a0a9c35f80250f4a51b40418119299e1fda014c0dd002e14b435a82a70d7e00943d2946d02324f4418a8029042e44ec4c08eae8053005c296871d0d364f4418a86b501ba19bc36a84e5298e15bc15386bf004a1e94a368225299e260418a852d28da0ecc5d8878d0f0e0ec401480ff0aee154c2a040298a5a51b41d8806d012e1d043d68265082a1d9c91280c902de06340774017868a021c06e866f0d6a072c2828669239a12640eb86330c82125400b802911fd075e153802503961ad406e866f0a0a1b548e68669010e1264a67844503ae0ae43a980e921aa1bec34d821483af1ad406e866f039614148e680870cd21264442802501ba19bc35a81cb0a0a473418b82a70d7e1e9436a8669010e1264a6790bd088a1f243e18bb10e8203a486a81d7042b18dc0fbc67d17021ffc5be41d7888a12641e986370a9e1254a73846506da0cf40eb84ad169a0cac59941d796462de42fb8b8683971ad40e58529010e04d406e8025054e0dac35f87a50722075c43a8495079e2e820ebc6b50a5251b409a8bb10cde12a4174856f0d66190c27283e1093609cca17827b0afe03fc0eb8611046a04c20e5c0dd03ee0ae40e58ba083ef021c1bf87af004a0374a6782a706d619bc1ca82cd03ee0852212c81f2aa510561f8860e85e305f4178438b89ee0e2a041c42501050876167841482c3058410e450d91e21ef2274c52b0f31006600c86ca89a7203c30444c39022180a254c66f09a50f662dd884c86b71df41ad435187420f620aac35102a911de35e85e887c30f1c1f0441d8aba44821b1c52906c50ca61948a90843b06c410e440d8ee218fa205c81f11910fee04884e887b30eac42e43ad8132198a0e5c08706d60374337837f072a1264a678025054e1ebc16682152ab611dc35a83d329ce0e2c1d68157253a33a43a1897b06d205cc77c81cb28ca20fc450841d09861b9c38b8228875b0b340fbc62f0fba07dc20643958d6a0ba43e292d523aa0e421bfc36b010e037433786b50ade531c36a84e1072204d443a8b070d510dae06e82df0cde4b5404393b306ca10dc1b5863d0e621f0218bc3ad062d021e043834582320372043c0dd0f82021c33782b90d5203745d886bf004a0a9c3d2866f057232b435a85050daa1f243e187412442287ca67837e8523) (q (ReplayFast.packedGroup 6 0x1c2c0628097006a141401780f5002e40ec8818dcb01b204e474b913901e6149c7f0860d0a0a1f3c32c819f060a18ea062c70b044203143858035005e005c26a84cf203a05ac1128a1f057e08a499d8f8c8453005ca298dad1fae3ecc1e292391529089671b8e8b042b0f140c2937482d7133c24f870b0a0a00bc07a80170f9e0b8c1c6865906b213ec3558215057e56c431d830502ee067ca1f8837270e05ac7f54215899e135438580171c6e3a8c670863b28a64f6472340258d461aa43448787070e1d043e1802482d71f3c171838d0cb20d6435c88230aea2e12043c017218d00d6385802f006a005c0b58017203a439401f85110c46021c9f8416b8a22188c81d91032296036474b8143a7e6021e41b883d118621948e38360806b00bc31c8623002e021c01a81430a1a50fc41b883d118621948e3816b042a3e5c1e29130842b1444311836082d74144451902e8287143481d8f832252452c1e280ff91ba576a01ac09b002e00d407f9119205203ac0c38197161103fe01f851105c6135426780ff2baa41047c69167057e4afc09e40ff8c8a38dc75a80ff1d4500d681d8f832206452c09c81c105c6061c89c950d1d2e0afc07f8001006a19dc099877481ff061c25b81430f5e0d62043c623010e03fc7e78f7328a640a207fc6230c7207bc07f84cf179201ac8208f8d28a63faa07fc09b01ce2c8412c8f4f1e9203cc71b4087a0763e0c8818fe1027203cc0bc936722723a5c099806b0bf900be017822521b100be07f870d005e03fc1128229010e05ac8528225005e036496390ca82d705ac85293ef1df505ae0b590b308ba429428e87df01b61cfc9aa892f092206dc38f905f1f7a16bcb078837118606940a5958d0bfd05ae22e816b1b4a0852043c225005e021c5ab8efa810f0894115802f08ba089485280db063e0c3418482e30e4236144fe8087076108ae0178229214a42cc38f8cb92bba435a114d0bf044b1c2c07fc21f0e2e005c07f90dc844724fc4974221802e42aa07fc02f002e431c855801700fd021e687806d06b24b543e28087104501fe06c80fe805f0884386807f005e4292110c02f043f005c86e402f8e1600bc03f80170e2e14248818cdf043d086600b870b21d508560d587cf0a0a18dc5568858805f005c03f86bf01ca00bc10a870b0e2e440c26a88bb1d0d085603f8017042a1c2c38b911a842b01fc10a870b002e086400b82211e021c5c09c9119221a098c29b8fce84431c5c10fc4d51d0d086638b8f72842b005c03f870b0e2e440a03fc0b500fd07de2428a5680ff01fc0b5845d005e18dc287416b8a0a1f3c0d582e310ee229a0a4c7b50eb901fe91b807e82132a548e488a280ff11740178109029205ac24790b300fe3bec86c848f21662a5441e91c703ed05ae0a4810908ba00bc0b590b300fe3bec54a883d238e43640fbc8a321ad05ae0848efb021239bc0a4810921b2435c7af861f0b4a005c171845d005e417c86e87df0a3a1344020849f00b207f40f488db002e36148658fbd03460f9c07c814d089205ac0fb85d10a860444089801b16be0e04411930f25fd07de3d784c30b9e085c2c78c7e83d3023c421882d0dca2b220b5d2c510222f620a4d0bf02130314385801701ff135473b40c5802e020e38590c680ff397c8468eed211600ec0c587b516b500be01781a1264500be03f927d00fe0ae401781a5251e01fa017c07f005e020c11882b917420f2407f408380fe011c0178149018a020c07fc7590faa1cd402380170cde0ae426f877500d24dba062c1a305d21f1407f875a81070ae45d0407f80fe03a401780830f9e069431b8b93029a0ddc120408380fe00bc04182e90232005c15b80e9002e248c06281f708a208bc111955b02d6209c299871701d20892062c01701d21ebc3ac87d50f421e7caef8229018a0f4c24a84650469031600b89230e2e03a484f86b1044a1a0410c95f9042a1972041c07f002e00bc08c82b701d2005c08c866f2806248c10f955b2bbe020c0fb8223079608d408440838cde500c10f955b2bbe005c08c92d50f5e0f4c1e5849508ca020c34d8229063603a409c880b098a16142c4947b0bd62de45a78b6f095a0312041c31b01d20c9c7b886b103d20cf42f78083290d087e02880e9002e0c6c08c866f25aa500c49187af08a21d641e587d50e6a1e84aef821f0d3608a407484510272202c26285890d0217aca3d421f88a20cbc7b8844f0d621a04041936e83970e3c33d41718aea131203fc2df0cde0acc1b28cad02e259540e581a500a201fcafd41cb85be19bc28282b328064f9c927801b034a57ec2aa82330bcd05c608c802f05be0acc337940306ca005c27c87af043e0d34110817125d242ecaef838921be072c5ed8f208397439c73c84d5006e12dc8a84171802e00bc16f866f06ca087c11082b3069a3dc496a940309f2595cac481cb0fba05c45d041cb8272072c7994171898e05c42be9582843f0acc7b88cdb195a55bc247849109161f54927807f048a0c841d8834f0456087c9778131258616144ec86a0844300bc16f82b30cde4b54a01801709f20d3472992e92bbe2e843d782b3069a0bec114956f249e0914190846f0faa1cd47b88220845342cc1148efb046e435c0e492c50c3e436211bc037007e3a3a110c7af0d461a540b88177044208dc3858e24846f) (ReplayFast.packedGroup 6 0x55c0aa806b141600a445d83048053055485683051e0601ac0ab8a0b00521afc86f80e50446207c06b422384c61c3c7cd918d231e427480089e72a01035e06b82228663342c050432f8d124e7a195c56906410c9e26f84f2864301ac8ed431f8a3e18842d2944d063e236c35692b4863f07042d2944d0312236c471884311864ad4433933d29da02fc2ff86af041e017ca18845f25050c2609c90a2860b08ac8564215a56201ac10a416d85ae05b493942cd8ef6132a15dd1f124e909c60cf85b704e10adea568837247d08ae11590f084e354649cc8ccd1b4505ee28f85af02f6097499a4269a4fe4e6409f81f484cb1aac95d424f87460e8403b8606845f437caac822e82531684094859e8287127c0a192988483211405f41298a6a04a211ec53b0a7a05ca11bc51f023d08d609c90d084674ea48c8411f806e047a117c13921a9085610a9417045d08c607c8fea845f161c57484e1098d08ae38a90de84535284a9a8aba844b068c519421f8316535c217421982f64c1a10ac9dd09c201246af84b8842716940c38621297907ee37e84cd243505b6007886a803300b400c416b8b0a1a7a0b4c06b27c9058602189288287212c1fd412f8ef61ddc34f40ffa6ae0092079c4c30e96321a015c5050f9e0b8c1c688770ff9009601290d904320096012802b002e07ec86e402b828610ec07f8025005e050c0b58161216611fc2828627002e084c10a80f3025e00ac293860c825f0b1401f8185014620f4432949f1a6103ce0a1802f004a03fc0b58213042a025c00b8161216605b422e80f319ee08ac01540f38a0a005c2a696150fbe0584859847f0c4e0614a4f80f32a32078c0978c4f178247ac2f08169187631bc2008c46825f117465c90cb0aba102a079c54d01e632245f98c1702d204bc63e83fd18f5085600b8161216605b4b0a847f0c4e1e0410a82c5043e3bec01f843d0145087e0db81bb1fca592c497421582c21e0400b90b302da14743ef847f0a0a189c2a68229043e3b2c2d781bb0bfe085447394a510ae2f6462781650bc21014647421fac2a14743ef8161216611fc24f845d0c4e005c047821f0a0a15340dd8225042a1aaca5286db0bc22f6210fc0971a663f942938071098e087c2ba96548453005c2a68c89294a37a460b4213804a03fc0a1821302d50856282854d181e2e8c2f086db18360fc42028c12842705848598efb042a3d7a0b6c47f0c4e3cc40c2943f107a219469881b7037654647fa41619152189c0b687df0426117432c838d0d721adc0b696150452147435584fb05c61f3c1ac849f02c2087c04782248453159c1ad89c529423742112c5af03762cfa10fcd33044a3f92109c6590c960b8c0b08f5f042605dc4c1416185c633dc0b04213a8a622dc2a185671f7905b617180171bfa05820a1c0ff0c4e009401780170c7205b4859847f0286126410987b5190e248c64487df21b9084e8bb870d221d050e0b580ff004a05b401786390286435c17280170a12153424f90b308fe189c2d281892bb6236c10f87df0a3a2b44644882d0dca31e41a08b80828705ac07f802502da42cc23f802f0c72189c00b82290fbe050c7958185045e0364b0a8ea722b2149c038943f107a21946988213036e2aecb11951300f630c2117cf2b030a3e44a1f92390789050e114851d0fbe189c2d281892bb6236c47188c3108217fc0e0822f02863bea117c189287e3af2114c627002e45dc79885a503121ed432d422183823b049a0845a82db009407f802f0452005c117863902da07ee38690a482db189c00b9177222a16944548f31030e0884a2787af107a21949c0872b199e3fd40db8133032e03e4ada81fb02da108443b422fa1f61c348a14229915205ac07f8025002e08a4118822f1df6147486b814381b2189c0a18e6e845f189c86b8f5f1df616940c3822e8463005c11482e30c4e45dc79885a5007e061c1178f9301b23ab49f992c5107a1ebc408886510ee083c0db81bb2b6a3fd2117c51f038224aca1f42298c4e1f7c3fc91771e621694110c03f298905ae01290be81ff00bc012901481e7153463240c58612072a012c7170049020e40f8de080ff093c231900c806b141401f9465287e0b140bb86d710ee4ef2012c035004a005c385807f215610ec00b870b02723ca426a95d51c4901fe78f843b220500d60178639004a188c00b870b006a025c041807f22323c2c81485091152427c24c86dd0f6a321c4918ca50eb21f542fc85270272443203fc70b00fd00d63858035018a44647858f732052070445480ff213d031638580c5093e1c2c07984d502d64e5c79c8ebf1e26070407fc18901fe094a0b5c5110c463a2c7128eb51c6e11fc0c4850905ca169404881c109c6083a079c13909aa03cc9cb95d51e5103ce4548e24818b3b9c9cb84d50c8900d62888f831e3e452c81d910303824e5c74b92791092219412988a9225100960628035005e1c2c0b58221007e1c2c04b80f5002e036480e8139045203cc162809f09aa20f47458ea319c22194a50818500e2149c22d8575036e18ecb11802481e708a409c80d9012e005c0798185287e20f4432845b09aa06ec7518ce11c8e08ae9ec85270c765952079c1390172141489785cb0a4e03cc3068fd6845304e406c8097002e1f3c171865906b213547518ce1044b01c46d7863a82d7))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc4508187000e04e41198017010e4eac8448feb057e16f48b8823123f20a540cb912f05a60f02015c00b046600ac0128017000e04e404382bf267645c2015c04f00be001c108813904661afc0728017010e4eac84491671bc218c42d8802b225e06141698a95107e20f445088650a5e0a848b8828d08fe1ebc698841903720f746928fea80bf001c02ec1390466005c005808722724eac1b9404f810e08cc9cb8007002e002c210808704664e5c00380170429001e387870b215a1c2c10883c5000e127c027808521d9013e0279636800f0f141f4800b0422001c01e805d27e220dc0ee90c280bb002c02790c0800f0f141f4804f0422002c83d907d010a0774003883727e1013e385870f215a0fcc1e2870b042204e428a82330d7e039404383bb093e004c01f852f00be013c035810321da514c6cc8fc500ba02649ec83cf06ea0b8c277899a80bf1c2c834405d838202440c28a95266220dc41e805d00be210c4618865017e34c418186e50dd611e42d643f38e161c3c85683e984661c2c04393971e050f1604393ab009d0eee385800b21910c7e1198017279d00d63e7803484230844119801708a9053e0d6804327ee03e42de939903c2053caa24233880a0c7c043823307750d763da835c877b06e499843bb810e0c7c09c83bb221601ac45583bc8777021caea8404865303ac942431fa886021caea83c4846b00a480740a9893202a210ad3ab02a903ee0d880fa8017021c11a821507d2002a11ad3a900150856043800b27520f12005c08712be021c9af800a8423021c103d2370051002e103800b0795081e383800b046903d624695b28017021c9af80f5001643bc07a800b2b8503d6043806b01af46dc014400b8d7e510c04380f50e0e002c9529094801703d41038707231241441dd8f97038218947038087042a3ce46c880d700d601e4a0c82d7106e20f4421886529da4cf4a3a82bf001625bc09984630422192c194886a81eb021c1dd82070e0e4a9407a901d010e01ac15f896f026618ac0c390672a0620f4432820b21d607047b340f5810e085407a8ee6842b037c483941719a903d63158d9101ea021c035810300f2085415f80df12de3cf43918d010266118c0e0831f1e261194105886310c22a341f944658ce219840bb817d1da6155c69a826888c701ac95143bb8d7e021c06c83bc855f0c8c35f823b8e260c12103d3ab010f021c9e382ae824f18dc0d291e90aba05346da8051040e044411d8a73005a119409342958042015c9a28790833b06749918294810f005c1dd808710e20aba22fc7df16a50eee38782ae810f021c1dd8717002e43ca207c71722e10ffe00b88ee87771c3c04343758c76196203ad39b00ea0054010852312660a0c0cb83e50d8a19ea1b5c36b0775052e0d1814b06ea51142c1811283b3036c0ec42af810e103c04380172b89048e28282cd055e15741ff40af809602540ca91dd015e1394091445188ba113e29189331289112628985112235101609c8404888f096480c43ff87fe4e2221ed0e3002e43920f8cced125e07c41cd81ca810f13540434437804a439a210c0251e8110563c685a081f713fc07d440b80960384a9c44098ff21ffc6354405878a4342184c56509fe16dc0cc891111a10b3631894f282071df41664087810e0c24081808721410d5e0c6814d252e0eec11d823909da2454ae98113002a12ea081c087020624e41de94a10aea4e7c3448527103e025c22e850114460d5c1fec5010d724b242594103810e0ff4292845d11561a3403a893302062422200c843118602f42fd82fb0e050ff69ab83bd877a0c1218fc711063d077642181dc87e71b0c1c841dd838207741c843a38f721f5c58741dd8dca51d2043c08703ba0e8a1b2c7a906c90d5e2af85f906ad099e5c5807b174903761f687a901b90776383870b26ae43c200fc523273615e431a893300ea007c0ee94f10cf5013e09c870b21a900ce9cf8071012e140c027826701aa3354058938b00650fa609c801721a10f86288861d1a550f5622e88d68747021c1d187e726ae43ba1e7c0ff2175007e2918635273615e44e88015003e268c8ef43cb8272434a1d1c3cb0272005c1d190d087970e8c1e2c1392b41087e16c821e87530b6ca3c43a388ba0e8629289330d1a040c4d582ec872b16f43a2438f9d8a0e3a1bcc52306f10e462d292b4871f149449983898d1a149445582ed00420c3c23489ab0df613dca5b437f802e43121bcd39b0af216f4010861908da05d21bbc63513a10dce012915686d70f949384087ac82021c27a43658f5613aa1b0c041276d0d7624c87d714c902a66198bc501522d2a1adc7b90ca64efc1ad88b509ba37fa1adc8df277d04160c4862102090d6623084651b0d0cce2de8d88820b07045b283d48067041401943158b560604a2b944081af144406b402f82723d72014c02926be0cca014c315066600a49d5802e862b0c54199801700520d6409c870b22190d6618a90a4868b0fa4aca433785fe434a18ac3330052005c18a433386660cdc1a28139221600a49d483bc868b0ccc3888028866f0ccc38b80288667429486d87130051098e3eb83e70fa100a686f82630051059e0c092730006059a131c13927564352117c183161d088e15c8ce882af0e042e94029845e00a20aac1391e51035e28a8f988053) (ReplayFast.packedGroup 6 0x67c3c9435d89aa138c2a7847b098a0d7427446458a9e1f5c24c864314c914ce0e0926a888f14cc22346438f661ee426146418e5a564a31fc029020518f601484a2885f16942e2854f000e10bc46d88e3234e2104051948b00060f6c1dd46338e5a4aa2275c0990b6e13aa249c6a509d50d6602580f906b206542494393836a0e4c581462f878638f2315c1b90c5305f4b0b88dd0e5518960bc83748c47045cb2c951a845b0f8411684848c3b4eec19442f591f60bd21cac5290729183e01b93328b9348ec050442d82de05d42e4842c8c1b15fc52b46098e12138a301c17d030e14ba299c1b90a6513260ca80f902de13246ae45ff8d9a10122fed1a9283117ee27a9333079517de0db83dd06651796049884527bd151e014849c8803194c9df82d5120508ae4fc822a8713179429b435b8a3e10020fdc49703f5096e76283888237046c12d434185aa0d6a03fc34100fd0de6762837881ff17c407f41358b7204d21a8c39906a1009e2df94c28033009c00c43c183120f021b1c49706c50fe64dd83f8887f00a42a3439f8a5610fa192c39f064917be38488128bd7060405143e38e4a0f8a2f4c1b72a3209622f2c4fb155212722e9c4f315520a822e7c0e300d5172e16c80a28b5b11ec16383348a6707041c34007800e14ca2d1c00711e5072600381c88b3f001c48e4489800e1222113c007044d163e0038b968b0f001c3c04583800e32e22bfc0072a2d15de0038cbe8ae3001c6fd456f800e33422b6c007230115960038cd28ab7001c6994557800e37da2aac0071bd5153e00390b28a9b001c7984549800e3cba2a2c0071bdd15060038df08a7b001c6f6453b800e412229cc0071bf114de0038e1e8a6b001c770452f800e3b2a28ac0071e65144e0038e008a23001c6fe450f800e37ca286c0071aa913ee0038eaa89f3001c84744f5800e4572279c00721b513b6003917a89d3001c8c144e3800e411a26ac0072225134e00390fa899f001c88a44cd800e443a265c0071b49131e0038f2a898b001c8ba44c3800e45e225dc00722e512de0038f2c8967001c8bf44a9800e4112251c0071d5112760038e8e892b001c8a04485800e44ca23fc007227911be003913e88d3001c8a24465800e40ca231c0071b7511560038dbc8893001c8a1443d800e45f2210c00722ed103e0039184881b001c8884405800e408a1ffc00720950fce003904287d3001c6c243e1800e3f6a1e7c0071f790f2e0038ff2878b001c7fa43bb800e3eba1c3c0071fe10dd60038fee86e7001c7fb4337800e3902194c0071fc90c9e0038fca863f001c7374303800e35fa171c00721490b7e00390d685a7001c86542a1800e42fa146c00721b109ce00390de84a3001c80a4247800e3d7a119c00721b908c60038d82842b001c8af4211800e456a101c0071d35077600390848387001c791419d800e45620b4c007220905860038dd082ab001c8b04139800e3a9a083c0071ca1040e0038e7e81cb001c83c408d800e4232043c00720dd021600390908107001c72f406b800e402202fc00720bd0176003908a809f001c6b74043800e3c22017c00719ed00ae15888f480173bec003c087001608cc00b802b000e010c017806501b200a4108805d00be513c41e91c702a247e4027939f27561a6c0128639231e34ec2d0405f805608cc00b800711d6010c02e803f0466004c24f82110272021c01780d9011e001c01580170d7e44648868187289e18aca5093ab106e20f442085690892446c46191c70b4a12dc12485fb06be23143a781c30ff21514206856c80bb00ac02e4043805608cc00b808700be00ba003c02b04661afc0728017010e010c191802900d6026c09c8007012e020c0428527273e528434485750c760e1c3e487870ab61db42a3838104a102160158233002e010c09c840e80d7021c119802b002e001c02fc04f02c23c02027c233002e00ac1e54007808600ac00383ff0465010e11986bf01ca005c043802f012e03641dc80ff215900ae3878087005600be01785f1046603fc0038f68805f001c7b180872756001c017402b81b2261a003c233002e021c05c80070086013c04d8139005600a40759285081e4432027c087000e08cc33782b9009e021c02f83230052010c00380b90466005c194815480bf010c04380070466005c33782b900563c2c027d32305d63dc41398107141500ae015808680871c3c4c38087000e00ae11982b105be19bc96a9515048e08cc3378f71010e023402380172895001e05c802b042207e4021809b01d6001c09c8233002e021c02f871702be45c2021c02b042207e405c8233010e013c02185c50c560214081806b02d2070431c88a9064e126436e880682d308cc00b8007020605a4043417b8406300a081c0850422010c315804f0056001c09c85150466005c886916d03820cdc05f884910ca5384454912e808708cc00386bf087a0844003804f00be002c1198025002e021c04280431ad20c7c85d918f038205ec0ce9000810b08cc003804f0016009400b8f4080bf002c119804f004a00ac856404f800e04e41198017010e4eac869402b800e084411980170d7e002c191804f0056017c04280250e32242c469918f0a2a513c41b884329da230c09c81c11b720f842a28570810b0844015804f00be513c41b91a70a2a210c4a1883d10ca)) (q (ReplayFast.packedGroup 6 0x4fac03480bd0a1603d405381b481eb1dac087935d2ad902f60a880450c621574adb954a80d30afc8fc806727d6054407a806902b656aa034d1f900ce01a49f581510e8601141b181150ac60c9462f956c813f00b4020809f04ae0db418f805909a2077421a82d72621027e042802d007e010422e809b008a054415f922b23f24fac011805700ce027c2a780ed1b5a15dca1f8837108602f417d80390fae18e4110812926ba485c17b85f5068a0d3204fc05702a21d0c022803f08ba4e0c07a810d108a20e404f82510afe513c871410d817a02ec17d81b7088e0d340cb810f084e209a020c02d0ba60102040caa904ad0106150804108ba01dc15995b127f614a45d881510fc2137c3a18067281a1d0457a87e90dfe0c3c19d82b4808300b415082b3017256c4020854f0102095c1b6831f05b2016426893110869020605c82b32b6201042a7803f010a2ec4028845d02a2137c91587430046015ca0680ed1a6a36b42bb943f266220fc41b81b71142210cabc927f017a0f7450382fb0df618e4094869704ea088c1628369021a106c2cc86430ad213b426284e3010213d2076c09b088e161c99840858172146c14840418566117404d837d05b65604a6f864b0046091426f80e7069e0c3c9a383a9295200ee0bb8543116d00b601d802d0082002c150814d16ba00a42278077a41e0c7a016c03b0082002c15080b9010a00b403b801709e6153c16f828d079e0a3c0c1827311b62ac203bc14d16ba06840258095172618dc2ae8507088257ec1c1925d080e2ec4349402d805a005c279402d8172021407681a1009600a40a6802d00ee150c0888021063e1344331402d810a012c014814d05ce0df4a8f88f90a8600b413c864b063e04ac4568843051a52341e740ed83661102042c14d16ba06840258029002e03e41db95270ed6150c2a980850a9e03b427684c509f6155c2d2805915ea13a430f87b50ba2236c12b92a70a4a1a342b4835a81db02140a683b70a86012c07c952700ee153c025814d2ba60da41db8543034203e43b5952716ba0b7c14682e307d22ec413984af11220f7447088a104390216025814d076e150c07c9527002e1044279807785be017c9df88b3238e19ec1464041802e00ec05c800b009606840708a5f034e153c3eb804109e6190c16f822f079d010602581a7029a06849f084e50f2a11744c595df2732538c1ce839907da03b439a824b121a0e3c03b403b8542005c01d81af0016010403c8307010a3b1444780ab05be09441e78295059502ae20284cd029e05a2042c0950172012c0208079053e3b14127888f0a524fdc8ee81e703c2139c268808501561f5c24c8ec5086a0674900815481573b140b4408581f2065402586c5120a0ec41b782d28083223c7628041010a0f2c26a84c509ea138c0dc85ab02fa146c12e872b09d1021602080ab04a2223c04282270352168c32241a98a9e06a41678086810b3b144478085065206740b482cb8c560552042c1ad00960b7c0a783cf00c2146c0dc8d2d253e18a4422808510d222bc32982cb06c10a560a783cf037218a4139414f864e42b469693932c2d02ae0a781070156138a0a7cbb11d8a223c9fd831f02a20ae4055874323720f2c26284f50aae37d4a0682f10e820f743eb84768157223c0a882b92372153c11385a30b1e1912020cec5017206549fb8cb103ce078419580ab020e138c286843500d6135c7d2851b0ca601042a191f916e60a52055c195017232c444780ab09aa131427d84f90aae05440a7854f0de206241ae40ab863e16f407c819502e602e4658804b111e05443b5810f06860d642a783950e924c4c32194eb0b462f5c0558c4d03121b7a1a1c3e9029d0cae9fb81e103ce02e40ca8cb10a520eb4298832b020e14341a1453189f6155c1a1cfa101560ad2195c195017232c418f8529075a4fdc0f081e70b7a03e40ca8173111e0544ae58fa1281a0d642a780ab056a1d2432185550b4606245eb40af815e178a15ac15100a20ad48fc853128c508860a880451f4a518c3c6878b2ad906be01d8221035d0c1e762825684433b149074219822e59643118d1517e906be195800a81db037c18340af8ac6350c3eb8672814f178c2b18787014e045201dc01704a2002c350807901da02bc14684f30172153c7608845151a0d0c01d8227044209ca01dcec1108a012c01d855d035e359c16282dd00be194c10c83ce8687117403c8343071e095ca2686b081db01e435986b7015f02e407686b5015e111a35bc1ad009601e4b1c82e108ba143c05b84e71c0a0db2359c0790172070435986b581da466405781ef04911ace0d6804b2c720b8422e80b709c2139ca368e05241d1ac6268819c8d5f127c94646a1802e1a82352c8e310ce094a350c00b065613cc15782e286571d4418f42498c7200e459041c38382147c42288e72776092419581c28d3f189c2418c148b2316c442195ad0b21152e41b81b70a951a566fa838f04ad1a0e76282d28d03123c2a7467d9d8a1ec4757467b912209ca33cc5a3163519a6191823a8cc722ac16945918a5218c42c889190d06465232ec40d0e2612ca30ad23704a1164642193bb036e56c429485b10c6218542c886110fd21aec37985730cb71d043c386a68cb3139c27284e10c621646030851b108622e49dd91af036e0bec2c8464789d6) (q (ReplayFast.packedGroup 6 0x5c05c80f90fc609a408a854f02ee09ac8fc8057267a211441c80a105b213ca053c02d009236e42a184b509c24dcc1904067805a4f0c03380b90a6a12dc26381c1014e07bc07a80e7049103d629a84c7014e180c29780790c4216940e0851f005a12ac4c9825d26ce070c46d820f10ae4bec56f83bf299a1d3c00480bb826e25da053ccb3005e005c2a48535005a158402980f9014e14dc760953d108a15a45468027289a153c1f38197022e0e043a086610971029e00b8549005a1f8c2a7944d151a070a033c02d271e002a031c0910a3e54943574041a776211442b933302f2058a016c0411d8a029c031814d008200b404d80b9002e11bc1bf806700f2016401b80f507c202ec26980e924ea152c1ab40f5856e07f4972854f08fe21149a888392832039205dc0a708de00b404d804100c6029c00b8067006e016423188ab071e008400a83e12a4e07f423f406780ce151a053c0411d8a00b401f80630082026c05c8017014e01e402c80bb1b1e049c07a85571bea13b426a84c503fa0f2c1ab81b703a207340fb85b320c903d600b80bb021a00b405380bb00c602e403c80170136363c093804101ea044402c803f03fa0f3a088c4bb099a0aec1ba40f580f2026c6c78357036e03d40fb810d8476103207ac2d105ae47d42088086817700b4053805900f2005c24f806300821494554845d0aae13b4346869505da0f2c13289aa814f005c0318041005a026c05c80670c7e18f40148d8f0a3e13ec09385b5027220dc42195e5066e0d5c0db85170175019e937838880c70104762802d00c6019c05c846508de0dfc0e0851f1d824abc08f8845030a05e423f88390a9e0f8452b82710afd019e086849d00c700b4086804100c6005c27d805900ce3b142764067802e138c01f80b90a3e514c09e83cb02521312031c0411d8a018c033810d017200b404d80e703de111c124406380ce0434020802d0552111c07a8063020e12a4053840480c701041548447017207bc2ae810d005a026c07388ab254e008400a807300c606c424c867880c70f0c0888117070e0dcc193858b00c61a7a07ac25108ba00b408680b900ce010415481ef0136039c223855d163a12b4591801701ea153c16c8b130a4a24cc34682ed02e226ac9d082f681eb06c41e1862f070e07dc16b963b0775019e00b802d013602e402081290a161494499836f00ce16f42bc8d7d25424e6c379801500e618640f3845d27f603e42f183b1268e0dea033c0b9005a01040868129002e019c2a7812d01ea08ec20240f5807e15dc2e588371086005c32e8ec101e904b6292893308ba096a033c25101720104033838f017200b4020810d0252005c455865d01ea015c28f811f0e9a4c42094c1990b6e4e6465895190aba1494499836f025a090c9a382cd082e0f344a7410da7520102081c1852be903d6081887b09f502f69c180bc815f29cc0a087828157061495740a785a207da020c0170081027e0a08153268e56ac94340818f1a1a5caec4067832e32c2020c041014e010403380290101019e150809f008200b404d80b901d603d428580af00ce0be46ed84990b462cea033c0af007e026c05c80eb021a019c2fd84e280cf019c0558edb09a221ea086c3f527f6065c2de939909fa32c43a382f3062e2bd408687870702054c5a28b3709360c7440b8b3a80cf026c05c80eb008a0544a7589ef055a0b040108067025202ac1688edb05160bec22e849706c6492c08a8563064904a60cb85bd273232c418b898c815f026c05c80af0a9e4fec07584990b461f5c1c9867303e60c5c2f140af807e4fec09485571bea138c05785fa8253026c21f81290b6a20dc4218edb2776165c18f825127220f3a094d3fb1ae6101426584cd02d202bc0a740f5813e0104016809b017203ac27980f50aba18c42d885290362179c094833d0b6a20dc32c8eda825315741308d5729d6552c09f884e81eb026c05c80eb0932168c04d91f515c5027e020802d013e029e24a823b09a5027e04d80b901d6027c01c8639014e02044b9804502a253aca5881290d3a1a6c5bc8b7b095a16145b740a789ea08ec0b4409f810a026c05c80eb010200fc4f78dad0042015c9c180ec80d315740344081867a08ec12b40698b8a014412680b907ea0df413881b103de111c08b8b1d162e00643ab8b1f03da0dc2020c02d008248dc04082a08083010422e802d00d2119424a845501ca121416b941900c208b441f8837107a03e4450884310ca4cf49dd846f036e16442de847f2b6a11a41e0854e80d30104016809b0172027c03480e704ae029c2a782d928ca20fc41b89df01ea142c0ad809909fa1be417b86ab0d7606a43ec867f0d8d06a62b18b3d095a190c36740f588ba18c438d859105a5029e016809b0082027c034825708ba03d415e82ab014e142c0ad85bd032e56d427e939903c21aec8ca919d0e4e566a053d3fb0a5216c4318855d0362107452882610f8e1a1c37e89ab014d03d6016809b0082027c034825727f611749f580f50a16056c2de81970bc64e64086878723ce4d1a0adc03f04fa080c0ee8435033a0ca402c82d70ca6061c33e81b90b564cc442a84db0d9d04369fd819702ae178a07ad3eb27f614a4318855d0362107413095730f8e1e3434386fd13560c2c053d5ab268e231a034d3fb08ba01140a882bf0e86) (ReplayFast.packedGroup 6 0x34945c993d5273210ac46540e985be0c7c11b80e90a9e094418f81290a42062c01b809d106e20f48e388a30b4a4c9c234849f03d103a618f8237035217fc09480f9013602e407486e103221fd4370831b04e6122422f41a98172026c09486e104e61f7c30f81a9264e009407a41a981ce18e41f387ef1701068e42488e9033309cc2d288bc82e34fc409e883682db169c2d488be82cf277cb24413d9186210c290813c82c71ab416c91ba82b714cc9a0933c82a70cdc9d58386829f0b4c99983ce82835354279413f851a0f3c1bc82d2827b18842d281c107221bbc9ed413b89de139c9b584b50f4658b209bc5511b4d04b627f863724ae156432586610ce20294a0886ce8253000411941278e7a27ca08fc54f022f13cc16c800a8223073cac28733031a123c1b58238806300c42b6410d8a9253542a64103887a585410840f58ba6002a06bc6090a75029e04b8684814319bc5e3408188f601a419a86ed1a8901a637283348003005c00084f280cf00a407180a703461b02000c001005a019c2b08635029a101c029952f082a2b4c2cc857b0ac2014c0a6952f0c6a101c9fd85291b9a590c272925910321fa43324067814201a404d8067000200b4040800701ea040c25d81c90a9e087c30d814d0ac2014cb2180d7082a5542081c0f5010201a42a7806701420adc2a782d901360dd4582842e81eb591401640a7829a1584029802901c64a744cb8c8104d60452040c0a100d2019c000802d0f3a0894053857f010212ec0e4818101af008406b84a3006e05342b088ab096600643d885990c364b12040c0a7038e147c0168001044a008407b856100a60534a9780a100d2005c6e696431156138427380190b3a1ddc040830502ce0a9205dd57f0051029e03383ce814300b40008d17005a156492b86610ce201a40008637014a019c22e922124ca06ac2a783cf056e0a3204cc7e90107117492c808312d21c02041c45d232a49643514067805a4c9c000404183720102000c01709e60abc00082e2800716f4adf400184a201a404d802d0002005c05c80670006153c2c380830b8a06d404c80a109e6026c2e281b50b0e039c2a78017074502869d584f506520b640dc927301e20544517409980d2000403380030a9e026c2c380a7010700b400b8099005a0b64050883701060b4c69f82de8107210c22e8d2d0ab616441ba4003802e13cc000806900ce020c016845d0176029c07a80830206000c016845d07420552081c187066e4fcc957883d09b2471cab3837281eb06e41d0832881770004034806701064eac05d832902aa000e2d581870c5a1ec4ab392c511b6000c8d395ce817701a400080670106029e16183ce81330f2c262895f1a7e13ec30784f4810702ec01680a708ba020c04c80f50742067207ac6310b6206c48f140bb805a117429481b70372156c1ba84ff0c6216c42ac93890c221f341b9857302762362053c17702f20dd427f8d928133146c957831e8107020c0164067802e13cc00080670a9e01a404c81870b8a026c16c9503107e20f44508865014e144c07a845d017503d600b84f300d2026c016800100ce153c04c81870b8a0b643dc9503066220fc0db88a106660f7420c82051a52014c2b0945c814f57d42fb825280cf01a404c8001013602e405380e700cd02ee12d815480cf1a0c05381870b7a14a428d80670aca29540db92ae80cf019c01640a78fc600b204cc0690002005c22e80990a9e03d408184c50aaa04e416c8a57107e20dc4508843017606dc9dd80a68177153c00b84c505b2026c05d4103805a13fc2ac8f9c81eb01a401680010132153c0c2809b002e4eac4af819d098a0b640508331107e06dc45080bb8666130c1ee810281330004016809905bd029e12d819c813316f4318819f23c5020e4af82de80d300b49e1800a80cf03e42b080530b7a026422e8283032e56d42359659145e045c0f095ab268e107c213828506950006128802d00a6019c04d80b900d2039c00081ef088e26dc1244001800201a42518545002e13b42878067005a158402980b901f202bc25d818727e620fc4508083036e029c2a787b905b2590c33086710c9655e469483dd040a1062053c0f90136065c6a18827022e023421382d707dd020e033800100d2128c05c802d00a6158405784bb27e620f48e388371086005c276927909b2559c25940698002005c2768067005a158404d80b912be265c25d864b030e01a42238387058608440af933b01d60a64158816d011901a62b089970c96257c3f1854f007234a2000c0670136005c01680b903820004073808303de03d4053817702f2161c31783cb06ea3b04930884500d220e4a0c83ba814f147c57c80bb014d03d611b831e8177005c0d8854f09e6147c15b92af066d020e2b08053017203e4057808302ee15dc0c381170a9e04e4262837d1d8217f402e408381f2070428f8561014e08dc2d2862109f6087c2a781971a8628bc041813305ae1722053d2af02710006033809b005a257c07a80a70002180c31240a7805a257c00b83cb098a0b0c05384f4800300b44af8079038212ac08686211b72029c088883710c2236c4ab820b041e2b7c00083bf0f6e02ea088c8432bca1872086c1c106ea16bc4c98041106e0674a28941926761334158805c81eb00b495e84e50ac2265c0a8806700a6)))) (q (q (ReplayFast.packedGroup 6 0x6840a680b3126a0b14985831b12ce05ea004c5ab0d5a14842f283fb0012216cae7408b84620f8a044d44d0722236a03ac12900021c2406b810500ee13b2020c2a10252050c18f403580820034008c011253d007e2de802d012a007c05c819b03fe0fa402593c327ee03e403a93990542078436282d3006a1344142831f02a2518a026c04d0a1a354c268843527360de4011807303ce09ec384827505ba101203bc4f30112017c00f8251025200b400080b90116153c0c48077272e0c6c1718489058e11ec0544077803e0944045854f031204a429080770172007c444802c811722a40164089805a22a401682eb0872153c99181770252148400f808584a201de1e785ab03720974033c25304e501060dc8093048100d607c81970d8a10ca00fc01f001600ae02082e30c6a000401583cf01c200d4030d6390a9d00d631a80e1006a4c7a02bc2d52ad500d61fa86350252148401a845d0b8a024424880570a8605343ca81a1081602d408994d3276a2ddc279865300bd015e0c185ab093e015c11f8eaf0f6a175c46d882d0d5a02d412b40578916124429189332af900ae07081d3031e2dd4015846d129501062288323005201dc01ac2a1005a140c9f08035007f17bc0944035805a4b6c279402d803e002a015c18f2892214a00fc01f02521484370802b006a00b49fd8057027215942b785b102461414318855d197a4e241018dbf020e1f0c0308337007e010424e405780b200b400f81290a421b84015803508ba019c091935708fe113c1f9804106ea01d402b837880cf00b400f935700ce0674268847e80cf007c9ab8059005600d409485210a0a18c42ae945f1b7e09441e78041054100b6015802d063d00fe2b083ae805b04a42908059006e00b41288187266206dc0158035003e00fc03393570541019e2f884d1027d00b601f802b005a00d201fc03700b204a42908181266206e4128845d003e00ac01a93570542134422782d2805b296c1e7401f807e007c015803509f600b44ff8494805b37d4268802d09e9015e2a781b7015501060bc8056807f00ac18f8129007e00ac01a801f0d5a00dc15086310aba16c427f925723c64e24325817703621ebc04e854f02ce20fa01fc02b006a007c22e920f005b18c42ae80a50b62113c4e882a903ce00b200fc01f025217bc279403d9a121e34380401f85be00ac18f84f3007a1174554802b006a04a401b809114b60a8400f803f106e0f3c2d5851905a500fe66b83ce807b04a4356803700b214840158035013609441188303030e4fcc95592af107e20dc41d83cf036e06f40df88a1108620d42de8d87159256d41ee83010a9e047c02087b90832106c23c811b131e01f44378255053900b62bc93212afa4d1caa1402b800208cc016802b00ce00fc290805f05be0a8401e944f02e220fc41b883d051a228442191a710ca4eac4a182d3079e4eec07c85bd036e56d42a78583011100b630a802c80cf019c128935709e61ab401582df0ac2265c32580412556153c3f183ce807f00b491b802b007e0b7a020c2d91a7a058a01fc251007e00b4158809b02a20f3c07c8da30a9e010441f8837107a228409e8865051a16f40428089878209ca042c2c5023e20345054041830e026ca1f950305424d7c08f403f805a0ac401582df267616ac169804101760942015cdad005a00ac0428089007e0ac499d814f04a10226aa6854f005a0ac499d802b1b5a257c24283e108ca34b4422883901d205fa042c02d2baa0214016802b1b5a257c290808b007a02bc0448434815f257c6d68085011600f4290802d01120ca415f81b902f2086a044c02d005636b40a88061057e4a3c3a181b10111022e01685cf01ca077498683ba811302f4076408582a2022c016402b81c600ac6da4057807e0ef2016c0af00520224255802d013602e4075815f13de015c04281dd042a05a44969500810b00a404480af010a0b8c255802d0466049c14b86cd030e0482042c029013602e407580af011236b40af8151007e27bc6408057270602f404280ec8077043c01d8114815f026c21f4089854200040578089081a4d5c1154089817200a404d80eb009205442b086c1257a4fec0448c812cbe265c08a84e509ce1a741358429088616842ce877d0c0a1eb492c40af800200a405780e708ca4af4280822a81cf02bc05c809b005203ac15092bd13de1b04280805702ee056c18240af8172026c01480eb0a3e08d426981c1021627bc360808700ae05dc08e405d89de13dc2f9403581ce017c146831f015e523442288af1072071c02e80e70252117429092af2c1e295c0bb81790a9e0b1401a855909fe064c3e784570bda143442f4035832600d4afb8464815f02bc1e7405d815e0f3c18f828d01ce00dca468ab5108a017441c8667098a4d5c146831f006e2ad4073805d291a211441c8667086e13120bfd23f02fe50fc24a40e7851a02bc18f80e7006e0f3c55a82de81cf02bc1e7855d051a02bc18f803700b2026c05c948d108a211c41c883501d206142a793512a3e06c409980e703de01f41e18299089a17fa0c2d23f09e503a62ae811901d2153c0bf943f054103a628281b108961f3c4d740af851a0c7c0948521017203a40c8855d0bd202bc4678051108a20e40c28567032506162a792af152a061403541938c1a13ca0c8c1930b6e) (q (ReplayFast.packedGroup 6 0x7e00f815d05c5007e0118635003e076c3098579042a252c98b831f09a237342244061994a09ca011c45d0c6a01843f481db2a5a01a40318135004501860ed952d00d2018c52285bb0b72008e030802280d3005c8c98a190541019e3ac87d080c7464c00b8a190542076c31a952d07b204d422e925903b604d41ec845d0c6a54b493b9541062649c4031852b26d6223425c84e50d0e05ac30840638c6a54b400d92590c922232030c06d002a00840ed86352a5a14ac0ac806108ba029a030c6350fda0fdc4a581c48047008c00a925915a64684446405d88c2108c06e404d83d620c2023c67523ed010602582e30ede000201ac02504e5004e0008dd304a2010496d8001054200d41fa85090026012c8ee8195279a03e499185f30182188c3b184d1008a34d419782d2808300040ca8509006a0fd48ee93cd0be616fc2e0804b018201741f48823173900d6454854e8053004c2a7831f000200a406881ad00c500a600080130a9e019ca6e831f005200040268061063e010401a801f004a103a020c00b008e0c7c00080d912be0b7c171831f0052150c2cf804080cf0c7c01480670aba0b7a033c00b0c060c7c014854300ce0a84a1f883d238e0f3c97d862d04e5019e18f8561005101966db835e808f0c7c0008047009a00a202bc5110aae1c142894047863e004c2a795cb03f20c7c005811900ce0b7c0c382a10052150ca1f883d238e0d7c02393ab02a600e418a4047863e0464150800b00c2019c16f81870052150c45b864b0026153c17480470002025c03280a10512015a033c31f002655342a74061863e00a40008017009b24f42b082a08093013419a401380260c7a022c81f02c1004e009805f242a0002020c2130519004e009855d00520c7a009c2df063e004c00080d9049a0fd402482ee802700040148561054224f4415800b000203640148561054224f4415806100ca06242a18de31b8620fc32586550c9e084c44191f9053201041718de3107e228444188410026023c24f818908f602042d6806905fa1bb446286d70b4e16a43d7808b0831010614c800100521584150893d002e019404b80450c0e0364267843d0a2216b429584131f4a0bec020406380023524a4c82a10a1224f2030c3f513960b1c02140598c761c0418c405785721774505404183d6033a014c02900020104119801f006901362418272806b00d400040499dc60002020c017127a0a8201fc4e30c4213b2014d34d009200a401f84b50dc6138427380010082000406c92ac80831cbc02486ff018651b4092403f805211cc3bc803f00021cbc7d285d5000100a6000804900ca0104a6584b50dc6138427280cf00520134143829312de015c308858d0d4d015e0008041009212d4014806509c2033ca6586e3009a0a1c4b782930b2a1a9a026c00101b2138403280cf0e8e0bcc27294b9063211c44a586190b12162c139804d13f2313c5c88c0f040208d2026c74705e6312a014c00100ca012406c895f008212d427080cf0192532c371874705e600a402b83a500fe1fd402640578002019402480d912be010425a84e1019e532c371874705e652e418c8471009b000406c8029060a18e401c8c65100a3122020c00100ca0124020919b06262afc01f872f2b6225fa020c00100ca466c189852d157e00fc3978049096a139c160946d076100fe4af800101b200a40328997028e25bc34e964d028e15ec2ce40018002091a01ac0d905c500b6a6a82148057535421e400981aa4f2c0ca82768003000411982730e0a00b4279800905be0004119843b05c6007e3868272801b0e6c1d3807303950026016800d006a002405a84f2801b00d400480e100c2002401587b9007e007c09486ad0a42024414685a5001a53da01fc035001203845c682a0803f00d43ca800880231c141b94009806a02e4025803f0012153c0d682e12c721e9c05b80df09ca094400893f5273201040fa804b006a58e406f81ad003e0042020c1e1025213cc18f828d05421ab4031401182520104094852109f60f2c03b805902fa13b494f8677272a03c456b4009807e04a4290809107ea00240c483d709c61ab4008806b009a100c232404d8f7210042e3800c802304a401f80090312138c35683d702ee00d4290809105ba331c9e989d309ca041c23293f5093e06dc93c8845109622bc44986af0b8e12a4095864b009900260048250801b127c4198056801304a40088009079e0034008807501f204a43568089051a04a42908791036e49e4424886500cd01d63dc83f5006a01d418f80df0efd01d6094804180120f3a008c03f09e500360ca83cf007e04a42798009801200342908011001100fe02580350252148445482e50f2e153c21c8177010900d601f803505c6010403b8129051a13cc0ca932311520bfc0258521029a262c1cb84c9036e068c05f404189e601dc17181291152153c146810504a100d601a807700820a3201ac041006a00ac146403582520b8c35682ff0a42094401a83ce80830f3c049812905c6025442585a50be20bfc00080b9038e01040f780750a9e06b418d8b99139a05f41fd84e28083024c17185a5278600a402084f2812704a41718093012b0bfc94c8c9b26320cdc014825881270b8c09488a90a9e04142f882ff000202e44228857079e071c0c183db01e20944454804b0052) (ReplayFast.packedGroup 6 0x1d4000800908ba000c9ec939f0d2201c4293809f03961e3401f800d00b200ac9ce87f50d1200c404440338002035456d403180ea085c65280238bbe008a015c0b3081d009e2ae80028013000449c8001007a0c4429680030b6e002401880330dfe1af437d8687092e005c22e89c50056495c48f9229004e067c11e402b80020c4400185b7001200c401986fb0d1e125c22e803d0056489429686ff0d7a1a1c00b805d24521234031405d8002000c18884970b6e002401880330df614b422e80a5007a00ac0f1868f011100f600083110a5a000c2db8009006200cc37f86bd0df61a1c3478497002e1174aad89c500c20174031803d0f9a232c2ed80210a7d00f600085e10d7a117418884970a5a029400b8af50fa6040401383e5007a1f6a031d2290ec219fc34c91b080bb495c338869900b901860008003001216dc18880310066018429686ff0d7a139c24b801708ba3294323808d16fe247c150406180020c4429680030b6e002401880330dfe1af42738497002e11743ac80610c8e1f4a02ec385069900ce3f9833f005500c6000800908ba0c4424b852d014a000c2db80330062017427386ff24a61fcc34786970056078c044405d80020c440198031092e14b4001845d09d61af435d805d00c300041888497000611742c4878727da02a2019c0010006023418482a0806300040048311092e14b4001845d006600c427586bd23aa1bec347806108c20fb4246809480c33494001405d938a2e9a018c00100120c44296800309ce00c437f40338006085c018c7f31a4900ae44f80008013000418880030a5a16dc0f2863115121d7c48c87e9004201da001c0750002002429581e50b7a4e7401580170622367c8cd955f004205bc01882a10a160d9402e808d00ee1fb400183e50c321f5c2c48216806300040f283112336005422e85bd0a562954052813702761bfc0eb80988057000405c800100124e7416940098066002404b80ff04e5002600080330012018401c80d9063e00ac031810d0b4a019c2a78487091a01ac018403f81220002018c00108ba00c401f852700e20312033c0370316197c0a484e8806700040048061007218e422e852d002e0c4424b80a5071600cc37d86ff0d1e139c0348397091a0f1c03387d70a9e0374a4a882e811b029c0aa40698002117491283b1090e118465a85cc80cf0e5c24683c70fae153c06e811f0be900ce000807508ba0c4424b852d002e47543f98467088a02dc136848d078e142c2a78013068e045c2fa401380020c4424b868b094a0bda004c00100ea018422e801301aa00242968311092e2b0c22c80cb014a03341c58021002a0b84a6995470a9e00cc3f9826d015a05ca019c0010a5a00e431c86ff09ce02c402e882e8013000406a801300c218e422e804500ce149c038939f294215f4019892f06a2033492d8689007a0f441e983f900123042033c01301410196b0a815480c7024c26240618002018401c863908ba036418f804500c612ec254853d0a8212cc03284b727e6061c41f8837107a277c45c91c7012e005c188825b09da08443d89127274a016c05384d909ba150c1508617011a15fcb3385a10d9e01a42b480670c9a05b426082f518ed025e00084b308ba040c015939f294215f401286910cda027c04440658966004c27680650e0a10f2032c00101aa117429683111b3e029405a406380020114030863908ba036418f809712724e7ca50857d0d121a4404f87f5232a0ec4044878d07f21684394854300c6329428a84c300ca0ffa031c00108ba004c01980632ad9019601b8064813f000422e8397061a109204bc273008a018401c863908ba03fc04b8ca50c16248c320941d0f3602a41d387630b35025e00080ff008a11743c3809f0fe6025c3f783eb0152078c39d86e8812f19ac3f9878d008a1cdc2e08097245e160405b80310646535405740b780021e8c22e852d24a61fac3478094813f1e1c31c80ff0072098c07940618002027c18882330002585416980010c72027c18895132942163403040b3a9aa13a204fc00104e602dc2c6809f2942040c05980b9ac2a08ca05bc001007218e43058ca5067e248c3cd919b002e1f4400a87d70ec61d9448740b583c649ea059c15501fe00b2057c001294200e431c84210a7615b429c8571087a103c3d88c77190e327410a848108a612fc2b5887f194209fc34d8c2e813f00042c9858d004e011422e852d0f0e2bd405486ff0fd6027a033c0010a5a019c3cd86bd0dfd00b6016803081574dd4105402b805613b2054c0010e822bd43439252814f000406c827c814b00041cd83a703be26e201fc00101b20c7c26280310ada138c276803f0a3a4fcc4768228814301ac01840978002077c8054095800248944dc4093a9aa1082031c00101aa1f9416e84e104de018a022c001008a58543aa851081230114b0a8510811f08cc045d61505a500c60188000811304bc9954085800201b40ef80c8810300dc5974077800207942de81750a5629541b385d9085a0fb203ac097000101a63db86510d9d018e1518354804717e48e2401f8002008c119815d05c64c5c18f8069003e1c340aa84d108d1007e011801f03b6018a034c0230a56007c03487a3012e16ec981807389e601ae1ef827280d3007c09a877908ba4964b21406380e235ac3f885bb06ed))) (q (ReplayFast.packedGroup 6 0x1332011c0030819007600184048037000c193401580064282009c00305c500460018086801f0754000400d8006010a003c83f154a20ea001c001001e0f5400880030002003c06d845d0e7e052ca5040038002153c00780db0022117439f8491003e003404d800323d2001c16f828d0026236caed827280270004119800f003e0044146851d01b624bc0db88c303310046008801326ae13ca009c00f003e00d400785d30019004600884a105a50046008800f001a1afc2e985610c2e4822008c001001e0034554801301b20c7c01b800305ae00441948215090a1ab4a1289ff106e17ac0ce40118002003416b800f1552004c00180d9063e00441e284490b5e27fc210840f0302187c00a40118002003416b824d001e2aa406d80d9063e00dc00186ad00220f846da941308fe20dc2f540118d5a000c0088001001a003c06d801f08ba036418f80370136000ca098901106e04b40518007030208942b08dcd029a155401080f7003216742708baa802b1ec40404013801e007c146400f84a2003c00183ce801f003c00b8014801f13cc00a801d00be0004006817901b20c7c01b809d106e469c01181652982003c0dd883d10ca20fc43682d700360a8400080530ac2004c06c831f001a00dcb2189ff0c96097c1b480390659008e000801300460a8406c831f001a05e401b809d107a471c4ff84bb2c2e12ca00ec015002600740118027ac8a0a82011c001014e54c200ec0150002036418f800d006e00741508561037605e404e883d10ca14b422e80230a9e116c139402380ea0fa402a883d10ca20dc8d3837d01f60cb431082de803b0004053893905a5006e000800d01b20c7c01b809d107a219441f886d06460b5c329860104be21ac3ab807b0156082431383b4802b08cc370801b002a05040008075000652842ba939d0a4e00fc22e850107fa19b492b84930da9005600a82a1004600741464023801a000ca5183ce803b000c1e78837118609cc28e87df0c4e508200dc08b00010056000939d0002023c009c001008a1174188801d0026075c929868f073d004e000845d008a007400d8311002e004c1cf85d907661a3c00a86330d4500560008311008a117400e8013073e1a3c2ec86bb0d7a196a009c0010d761af427b845d008a007400d8013062214ac00187ed24ee07ac01080151232186431889e30ae616243a080230d520d2423a83f104e6085c218815680470a84006864b0ed200ea00dc001003649dc0eb801515a5006e00083110a560e7c2ec89b9075601bc4a381fb00362b4a00ec04508ba0e6c1cb878d057a008c01386a70e021a1c00e4023808a1174011802780020af41888027069a0b1400682a128ca20f48e3878d072e0e6c9ce845d008a005c06c831f00061a9c380868704ae3abc2688329086a585c0ce8631194a195c3f48062804700043c68397073614ac38086710056008c569962115e900ae1cb839b0fd24fec041401d8002157c258801c804f0004246800d0136005c0098347023e000c2c3839729360af406c831f004e13c4133402780260d1c246839729360f1c3c680270042005408a402780020c448cd8417001a026c00b811f0006044c0da8631146a09ca009c001008a117418880170a56003404d800314f201341a8943d073e0084345927b057a129c16283c70b0e0bdc00994970542192c6e185431531008e00083110dfd0036006800b00461e5400183cf00020034005802301aa2e34006800b05420004011804b14c20b7c0008023150a13840d0804b14c2069c2a784f301aa060c3dc805f0ca60d040a685430432044c3eb827300424d741068ac3019251fcb344023800203540118003004e149c1a8845d00e207c2011c001011e0004013804501aa117400180d9063e0c446cf8ac30196008c03683b1128211cc1a986fb0d32241c9034027804e0004004808e804f13cc000800301aa14ac1a8804508ba013453c83b10622009c2a78d9f036e09cc1e7802b23320b7a015c2510d4a585a013c00101aa129a011c39b26c500361918041001500269ce800080070004006845d0006374c00481cf01b6007c088814d031a00bc28985550a1e013c11c81090d01003600082b30006036c006830d09160d4a006c0010006036c38f81cf2b0a117446b800d0e42008c02b83b0804700040018dd30e3e036c04284e1008e03d2006c0010566117400188d7039e036cac29355001a01b40a280fd018e04c419c82a70501003600080030e3e374c006867501e90036000800308ba036c0e795850111002600080090006117446b80728013000400180db1b2a13bc1c681d88007002400680230006117401382330002002400696150059009e03a800107724fa4012402380020194207400d800201d4004803f0006117429393d9273e1a4404f800d004600ac31d8088804701d4000803328460354013845d273e1a440388527013e072c3c6939d00121fd4006868900064f6401f80890c7600c424683d1068e047c2d08023081231b44048c6e806701d4000845d273e1a440388527013e072c3c68009007e00349ce87f50d12000c9ec805900661f1c2468217005500ce03a800108ba000c9ec939f0d2201c4293809f03961e34004803f001a0164013939d0fea1a24019802b023e00f41e8833901121684011807f0da1008e03a8022807b) (q (ReplayFast.packedGroup 4 0x6002801d005201e401d8017008200c40008038800b00149ab800900690016022822a800700149e18002800b003c15040038016000c128802910fa00340029357000e13e2002c00304a200a402d803700260a6ca80883b106a01f4099883f10da220c164805300f2026c0188dcd0ac2590c270864b000a0da408a802100660bec024400f800609442688028801b000c12880292c8a21f2001c00d004e000a006c14d003e000c006803b007a002c1e4854f00260b7c14685c304e500360018051003e12f42ae8637029a549c00c8598800712f4001800d054200ec28281a5003e157431b814d17262084afb85e7001e4d74aff400d93fe000e001820708f9000e0218003001a4d5c33485488007081c18f801f00064d5c262802f09da13e414d82c92a0220fc43685612c86053432584e9000a04241b4881d0a9d000eb21864b0006001e3fd80108007014c103831f003e506441e91c700060a6c015803f00464c9c3d8861f14d2006a001d419107a471c41f886d05ae081c18f8037003e001c002813306d2574c157801b005600fc0118181156100060018d750001011e0018304808b24e4000404381a6000201fc003215900f65ab8000807700040018a1880734e7c0004033a39e0002018c00301dd00be00184d4805b000c267402b8006) (ReplayFast.packedGroup 1 0x305a6001400380150076000400f8025007d001e0029357008a00bc0168705008d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36492 : (runProg 6 (evenMask 217) (s36492,get4 s36492 0) p36492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,(R Z7397 u128 128),(R u1 Z3 1)⟩,⟨Z783,Z4288,Z783,Z783⟩,⟨Z1507,Z5193,Z1507,Z1507⟩,⟨Z2407,(R (R Z6628 u104 104) u128 128),Z2407,Z2407⟩⟩,⟨⟨Z188,Z3540,Z7529,Z188⟩,⟨(R u27 Z945 27),Z4510,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1625,Z5724,Z1625,Z1625⟩,⟨Z2594,Z6823,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3810,Z7649,(R u65 Z450 65)⟩,⟨Z1167,(R Z4756 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1937 101),Z6095,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2857 u120 120),(R (R Z6969 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z680,(R Z4040 u8 8),(R Z7815 u104 104),Z680⟩,⟨(R u74 Z1352 74),(R Z4888 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2222,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2222,Z2222⟩,⟨(R (R Z3073 u44 44) u52 52),Z7134,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,Z7424,(R u65 Z25 65)⟩,⟨Z812,Z4344,Z812,Z812⟩,⟨Z1528,Z5321,Z1528,Z1528⟩,⟨Z2439,Z6725,Z2439,Z2439⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3603,(R (R Z7568 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1014 u52 52),Z4550,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5845,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6853,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3861,(R Z7686 u128 128),(R u91 Z541 91)⟩,⟨(R Z1200 u85 85),(R Z4777 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z6241 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2925 57),(R Z7000 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4124,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1384 91),Z5071,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6460,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z3138 121),Z7296,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3380,Z7459,(R u1 Z45 1)⟩,⟨Z829,Z4400,Z829,Z829⟩,⟨Z1544,Z5447,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R Z6771 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z331,Z3665,(R (R Z7591 u21 21) u85 85),Z331⟩,⟨(R u116 Z1035 116),Z4648,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1791,(R (R Z5978 u21 21) u85 85),Z1791,Z1791⟩,⟨(R u56 Z2754 56),Z6917,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3885,(R Z7745 u104 104),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1235,(R Z4806 u8 8),Z1235,Z1235⟩,⟨Z2112,Z6288,Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R Z7036 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z733,Z4182,Z733,Z733⟩,⟨(R u27 Z1402 27),Z5101,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),Z6548,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3183,(R (R Z7327 u21 21) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3469,(R (R Z7495 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z909,Z4458,Z909,Z909⟩,⟨(R u91 Z1580 91),Z5491,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),Z6800,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z393,Z3747,(R (R Z7618 u21 21) u85 85),Z393⟩,⟨Z1135,Z4692,Z1135,Z1135⟩,⟨(R u101 Z1889 101),Z6024,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,(R Z6938 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z639,(R Z4000 u8 8),(R (R Z7775 u104 104) u128 128),Z639⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4843 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6353,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2977 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z763,Z4244,Z763,Z763⟩,⟨Z1470,Z5160,Z1470,Z1470⟩,⟨Z2371,Z6596,Z2371,Z2371⟩,⟨Z3233,Z7360,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3275 56),(R Z7403 u104 104),(R u1 Z9 1)⟩,⟨(R Z798 u8 8),Z4304,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z5214,Z1511,Z1511⟩,⟨Z2418,Z6668,Z2418,Z2418⟩⟩,⟨⟨(R Z192 u100 100),Z3566,Z7537,(R Z192 u100 100)⟩,⟨(R u91 Z970 91),Z4522,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,Z5737,Z1635,Z1635⟩,⟨(R u116 Z2623 116),Z6830,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3826,Z7655,(R u74 Z499 74)⟩,⟨Z1180,(R Z4761 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z6105,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2863 56),(R Z6974 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z687,(R Z4048 u8 8),Z7835,Z687⟩,⟨(R u27 Z1363 27),(R Z4902 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2255 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 Z3093 116),Z7139,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z7432,(R u65 Z29 65)⟩,⟨Z816,Z4360,Z816,Z816⟩,⟨Z1532,Z5388,Z1532,Z1532⟩,⟨Z2449,(R (R Z6735 u21 21) u85 85),Z2449,Z2449⟩⟩,⟨⟨Z287,Z3616,(R (R Z7575 u21 21) u85 85),Z287⟩,⟨Z1021,Z4610,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5872,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z6858 u104 104),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3866,Z7695,(R u91 Z554 91)⟩,⟨Z1206,(R Z4783 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1998 101),Z6254,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z7007,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z712,Z4140,Z712,Z712⟩,⟨(R u91 Z1389 91),Z5079,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),Z6494,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3149 121),Z7304,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3386,(R Z7466 u104 104),(R u65 Z65 65)⟩,⟨(R u65 Z872 65),Z4420,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1550,Z5457,Z1550,Z1550⟩,⟨Z2537,Z6779,Z2537,Z2537⟩⟩,⟨⟨Z348,Z3708,(R (R (R Z7596 u21 21) u85 85) u128 128),Z348⟩,⟨Z1107,Z4662,Z1107,Z1107⟩,⟨(R Z1814 u100 100),Z5990,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2766 56),Z6923,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3976 u8 8),Z7756,(R u74 Z602 74)⟩,⟨Z1244,(R Z4812 u8 8),Z1244,Z1244⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6298 u21 21) u85 85),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2949 57),Z7066,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z749,Z4194,Z749,Z749⟩,⟨(R u91 Z1422 91),Z5107,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z6562,Z2341,Z2341⟩,⟨Z3201,Z7334,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u65 Z117 65)⟩,⟨Z920,Z4466,Z920,Z920⟩,⟨(R u91 Z1590 91),Z5501,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,(R (R Z6807 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R Z402 u104 104),Z3754,(R (R Z7624 u21 21) u85 85),(R Z402 u104 104)⟩,⟨Z1139,Z4706,Z1139,Z1139⟩,⟨(R u101 Z1893 101),(R (R Z6050 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2813 56),(R (R Z6946 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z647,(R Z4008 u8 8),(R Z7786 u128 128),Z647⟩,⟨Z1307,(R Z4856 u8 8),Z1307,Z1307⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R (R (R Z7106 u21 21) u85 85) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z768,Z4252,Z768,Z768⟩,⟨Z1489,Z5171,Z1489,Z1489⟩,⟨Z2378,(R Z6605 u104 104),Z2378,Z2378⟩,⟨Z3251,Z7365,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z3279 56),(R (R Z7413 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R Z802 u8 8),Z4312,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1520,Z5233,Z1520,Z1520⟩,⟨Z2430,Z6682,Z2430,Z2430⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3572,(R (R Z7545 u104 104) u128 128),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z979 91),Z4530,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,Z5796,Z1649,Z1649⟩,⟨(R u116 Z2630 116),Z6842,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3833,(R Z7662 u104 104),(R u74 Z507 74)⟩,⟨Z1184,(R Z4767 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1960 37),(R (R Z6117 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2873 56),Z6986,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z700,Z4096,(R Z7852 u128 128),Z700⟩,⟨(R u27 Z1369 27),Z4965,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2262 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3106 57),(R Z7146 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3343,Z7444,(R u65 Z33 65)⟩,⟨Z820,Z4368,Z820,Z820⟩,⟨Z1536,Z5402,Z1536,Z1536⟩,⟨(R u108 Z2462 108),Z6742,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z295,Z3635,(R (R Z7579 u21 21) u85 85),Z295⟩,⟨Z1027,Z4618,Z1027,Z1027⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨(R u37 Z2712 37),Z6869,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z560,Z3875,Z7721,Z560⟩,⟨(R u56 Z1216 56),(R Z4788 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2064,(R Z6261 u104 104),Z2064,Z2064⟩,⟨(R u121 Z2935 121),(R Z7014 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4158,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1393 91),Z5089,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R Z6501 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3172,Z7317,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3436,Z7477,(R u74 (R u65 Z69 65) 74)⟩,⟨Z894,Z4434,Z894,Z894⟩,⟨(R u27 Z1554 27),Z5474,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2559,(R Z6785 u104 104),Z2559,Z2559⟩⟩,⟨⟨Z380,Z3718,(R (R Z7602 u21 21) u85 85),Z380⟩,⟨Z1111,Z4669,Z1111,Z1111⟩,⟨(R u36 Z1822 36),(R Z5998 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2797,Z6929,Z2797,Z2797⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z3983 u8 8),(R Z7762 u128 128),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1251 u120 120),(R Z4824 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2145 108),(R Z6317 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),(R (R Z7082 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z753,Z4202,Z753,Z753⟩,⟨(R u91 Z1426 91),Z5136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),(R Z6572 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3205 u128 128),Z7343,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3509,Z7509,(R u65 Z127 65)⟩,⟨Z930,Z4484,Z930,Z930⟩,⟨(R u91 Z1597 91),Z5552,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2581 116),(R (R Z6812 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z406,Z3775,(R (R (R Z7631 u21 21) u85 85) u128 128),Z406⟩,⟨(R Z1143 u85 85),Z4726,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1897 101),Z6066,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R Z6958 u128 128),Z2824,Z2824⟩⟩,⟨⟨Z668,(R Z4020 u8 8),(R Z7796 u128 128),Z668⟩,⟨(R Z1332 u10 10),(R Z4870 u8 8),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R Z2194 u44 44),(R (R Z6401 u21 21) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7113,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z773,Z4264,Z773,Z773⟩,⟨(R Z1498 u85 85),Z5176,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2382,(R Z6611 u104 104),Z2382,Z2382⟩,⟨(R Z3259 u128 128),(R Z7372 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3283,(R (R Z7418 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z807,Z4326,Z807,Z807⟩,⟨Z1524,Z5305,Z1524,Z1524⟩,⟨Z2434,Z6719,Z2434,Z2434⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3593,Z7564,(R u101 (R u65 Z238 65) 101)⟩,⟨Z989,Z4542,Z989,Z989⟩,⟨(R Z1656 u128 128),Z5814,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2677 116),(R Z6847 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u74 Z511 74),Z3854,Z7676,(R u74 Z511 74)⟩,⟨(R Z1196 u85 85),(R Z4772 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),Z6134,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R Z2881 u52 52) 56),Z6995,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R u74 Z704 74),Z4116,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1380 91),Z5059,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R (R Z6447 u21 21) u85 85) u128 128),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 Z3123 57),Z7165,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7450,(R u1 Z38 1)⟩,⟨Z824,Z4388,Z824,Z824⟩,⟨Z1540,Z5436,Z1540,Z1540⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6747 u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z300,Z3642,(R (R Z7585 u21 21) u85 85),Z300⟩,⟨(R u116 Z1031 116),Z4638,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1762 u100 100),Z5969,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2734 101),(R Z6883 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3881,Z7739,(R Z590 u44 44)⟩,⟨Z1229,(R Z4801 u8 8),Z1229,Z1229⟩,⟨(R u121 Z2100 121),Z6272,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z7025,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,Z4168,Z726,Z726⟩,⟨(R u27 Z1397 27),Z5095,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z6534,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R (R Z7322 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3446,(R (R Z7490 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z904,Z4444,Z904,Z904⟩,⟨(R u27 Z1564 27),Z5481,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),(R (R Z6793 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z385,Z3724,(R (R (R Z7607 u21 21) u85 85) u104 104),Z385⟩,⟨Z1115,Z4684,Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z6008,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2802 u120 120),(R (R Z6933 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u108 Z610 108),(R Z3990 u8 8),(R Z7770 u104 104),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4831 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2154 108),Z6328,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2973 121),(R Z7094 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,Z4226,Z758,Z758⟩,⟨(R u91 Z1430 91),Z5147,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),Z6581,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3209,Z7353,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z141,Z3515,(R Z7523 u104 104),Z141⟩,⟨Z934,Z4502,Z934,Z934⟩,⟨Z1618,Z5571,Z1618,Z1618⟩,⟨Z2585,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3784,Z7643,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1147,(R Z4751 u8 8),Z1147,Z1147⟩,⟨(R u101 Z1902 101),Z6078,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2853 u120 120),(R (R Z6962 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z673,(R Z4028 u8 8),(R (R Z7807 u104 104) u128 128),Z673⟩,⟨Z1348,(R Z4883 u8 8),Z1348,Z1348⟩,⟨(R u108 Z2201 108),(R (R Z6412 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7126,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z777,Z4278,Z777,Z777⟩,⟨Z1502,Z5186,Z1502,Z1502⟩,⟨Z2401,(R Z6621 u104 104),Z2401,Z2401⟩,⟨(R u56 Z3266 56),Z7383,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3272 56),(R (R Z7398 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z784,Z4290,Z784,Z784⟩,⟨Z1508,Z5208,Z1508,Z1508⟩,⟨Z2409,Z6654,Z2409,Z2409⟩⟩,⟨⟨(R Z189 u100 100),Z3550,(R Z7530 u128 128),(R Z189 u100 100)⟩,⟨(R u27 Z954 27),Z4512,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,Z5732,Z1626,Z1626⟩,⟨(R Z2616 u52 52),Z6824,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u74 Z488 74),Z3813,Z7650,(R u74 Z488 74)⟩,⟨Z1168,(R Z4757 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1938 101),Z6096,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,(R (R (R Z6970 u21 21) u85 85) u128 128),Z2858,Z2858⟩⟩,⟨⟨Z681,(R Z4042 u8 8),(R (R Z7816 u104 104) u128 128),Z681⟩,⟨(R u74 Z1353 74),(R Z4891 u8 8),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2250 108),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3074 u52 52),Z7135,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R Z7426 u104 104),(R u65 Z26 65)⟩,⟨Z813,Z4346,Z813,Z813⟩,⟨Z1529,Z5325,Z1529,Z1529⟩,⟨Z2443,Z6726,Z2443,Z2443⟩⟩,⟨⟨(R Z272 u38 38),Z3613,(R (R Z7569 u21 21) u85 85),(R Z272 u38 38)⟩,⟨Z1016,Z4552,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5850,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6854,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3862,Z7688,(R u91 Z544 91)⟩,⟨Z1201,(R Z4778 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2927 57),(R Z7001 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4126,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1385 91),Z5072,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,(R Z6461 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z7297,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,(R Z7462 u104 104),(R u65 Z62 65)⟩,⟨Z830,Z4412,Z830,Z830⟩,⟨Z1545,Z5451,Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z6773,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z334,Z3668,(R (R Z7592 u21 21) u85 85),Z334⟩,⟨Z1036,Z4650,Z1036,Z1036⟩,⟨Z1811,(R (R Z5980 u21 21) u85 85),Z1811,Z1811⟩,⟨(R u56 Z2755 56),(R (R Z6919 u21 21) u85 85),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z596,Z3891,(R Z7746 u104 104),Z596⟩,⟨Z1238,(R Z4807 u8 8),Z1238,Z1238⟩,⟨Z2117,(R Z6289 u128 128),Z2117,Z2117⟩,⟨Z2946,Z7056,Z2946,Z2946⟩⟩,⟨⟨Z734,Z4184,Z734,Z734⟩,⟨(R u27 Z1403 27),Z5103,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,Z6550,Z2325,Z2325⟩,⟨Z3192,(R (R Z7329 u21 21) u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z113,Z3470,(R (R Z7496 u21 21) u85 85),Z113⟩,⟨Z911,Z4460,Z911,Z911⟩,⟨(R u91 Z1584 91),Z5492,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2571 116),Z6803,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z396,Z3749,(R (R Z7620 u21 21) u85 85),Z396⟩,⟨Z1136,Z4698,Z1136,Z1136⟩,⟨(R u101 Z1890 101),Z6040,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2808 56),Z6940,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z640,(R Z4002 u8 8),Z7782,Z640⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4846 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6362,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2978 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z764,Z4246,Z764,Z764⟩,⟨(R Z1473 u21 21),Z5163,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2374,(R Z6598 u128 128),Z2374,Z2374⟩,⟨Z3234,(R Z7361 u128 128),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3276,Z7405,(R u1 Z10 1)⟩,⟨(R Z799 u8 8),Z4306,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1513,Z5215,Z1513,Z1513⟩,⟨Z2420,(R Z6670 u128 128),Z2420,Z2420⟩⟩,⟨⟨(R Z193 u100 100),Z3568,(R Z7540 u104 104),(R Z193 u100 100)⟩,⟨(R u91 Z971 91),Z4524,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z5750,Z1640,Z1640⟩,⟨(R u116 Z2624 116),Z6837,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3828,Z7657,(R u74 Z501 74)⟩,⟨Z1181,(R Z4762 u8 8),Z1181,Z1181⟩,⟨(R Z1957 u104 104),Z6106,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2867 56),Z6980,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z691,Z4078,(R Z7836 u128 128),Z691⟩,⟨(R u27 Z1365 27),Z4906,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2256 108),(R (R Z6429 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3094 108),Z7140,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z7438,(R u65 Z30 65)⟩,⟨Z817,Z4362,Z817,Z817⟩,⟨Z1533,Z5392,Z1533,Z1533⟩,⟨Z2450,Z6736,Z2450,Z2450⟩⟩,⟨⟨Z289,Z3620,(R (R Z7576 u21 21) u85 85),Z289⟩,⟨(R u116 Z1022 116),Z4612,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1712,Z5882,Z1712,Z1712⟩,⟨Z2700,(R Z6860 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R Z7696 u128 128),(R u91 Z555 91)⟩,⟨(R u56 Z1208 56),(R Z4784 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1999 101),Z6257,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),(R Z7010 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,⟨(R u91 Z1390 91),Z5081,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z6496,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),(R (R Z7307 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3390,(R (R Z7467 u104 104) u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z878 u85 85),Z4424,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,Z5461,Z1551,Z1551⟩,⟨Z2541,(R (R Z6780 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨Z349,Z3710,(R (R (R Z7597 u21 21) u85 85) u104 104),Z349⟩,⟨Z1108,Z4664,Z1108,Z1108⟩,⟨(R Z1815 u100 100),Z5992,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u56 Z2768 56),(R Z6924 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3978 u8 8),Z7757,(R u74 Z603 74)⟩,⟨Z1248,(R Z4815 u8 8),Z1248,Z1248⟩,⟨(R Z2142 u10 10),(R (R Z6300 u21 21) u85 85),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u57 Z2950 57),Z7072,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z750,Z4196,Z750,Z750⟩,⟨(R u91 Z1423 91),Z5108,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z6564,Z2342,Z2342⟩,⟨Z3202,(R Z7335 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7501,(R u65 Z118 65)⟩,⟨Z924,Z4468,Z924,Z924⟩,⟨(R u91 Z1591 91),Z5506,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2578 116),(R (R Z6808 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3756,(R (R Z7625 u21 21) u85 85),(R Z403 u104 104)⟩,⟨Z1140,Z4708,Z1140,Z1140⟩,⟨(R u101 Z1894 101),(R (R Z6052 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2815 56),Z6949,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z648,(R Z4014 u8 8),Z7788,Z648⟩,⟨Z1329,(R Z4857 u8 8),Z1329,Z1329⟩,⟨Z2188,(R Z6369 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2982 121),Z7108,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z770,Z4256,Z770,Z770⟩,⟨(R Z1494 u85 85),Z5172,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2379,(R Z6608 u104 104),Z2379,Z2379⟩,⟨Z3252,Z7368,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,(R (R Z7414 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R Z803 u8 8),Z4316,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,Z5257,Z1521,Z1521⟩,⟨Z2431,Z6713,Z2431,Z2431⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3575,Z7554,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z5799,Z1653,Z1653⟩,⟨Z2639,Z6843,Z2639,Z2639⟩⟩,⟨⟨(R u74 Z508 74),Z3837,(R Z7664 u104 104),(R u74 Z508 74)⟩,⟨Z1193,(R Z4769 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1961 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2874 56),Z6990,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z701,Z4110,Z701,Z701⟩,⟨(R u27 Z1377 27),Z5005,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),(R (R Z6442 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),(R Z7150 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3347,(R Z7445 u104 104),(R u65 Z34 65)⟩,⟨Z821,Z4370,Z821,Z821⟩,⟨Z1537,Z5420,Z1537,Z1537⟩,⟨Z2465,Z6743,Z2465,Z2465⟩⟩,⟨⟨Z296,Z3637,(R (R (R Z7580 u21 21) u85 85) u104 104),Z296⟩,⟨(R u116 Z1028 116),Z4620,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1759 u100 100),Z5958,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2722 u21 21),Z6871,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z565,Z3876,(R Z7733 u104 104),Z565⟩,⟨(R u56 Z1219 56),(R Z4790 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u57 Z2067 57),(R Z6264 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),(R (R Z7015 u104 104) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,Z4162,Z717,Z717⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z6509,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,Z7318,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3437,(R Z7478 u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨Z896,Z4436,Z896,Z896⟩,⟨(R u27 Z1558 27),Z5478,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z6787,Z2560,Z2560⟩⟩,⟨⟨Z381,Z3719,(R (R Z7603 u21 21) u85 85),Z381⟩,⟨Z1112,Z4670,Z1112,Z1112⟩,⟨(R u36 Z1825 36),(R Z6000 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2799,Z6930,Z2799,Z2799⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z3984 u8 8),Z7766,(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1252 u120 120),(R Z4825 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6318 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,Z4210,Z754,Z754⟩,⟨(R u91 Z1427 91),Z5137,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),Z6577,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3206 u128 128),Z7344,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,Z7512,(R u65 Z129 65)⟩,⟨Z931,Z4486,Z931,Z931⟩,⟨(R u91 Z1598 91),Z5557,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2582 116),(R (R Z6813 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3776,(R (R (R Z7632 u21 21) u85 85) u128 128),(R u1 Z417 1)⟩,⟨(R Z1144 u85 85),Z4728,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1898 101),Z6068,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2843,(R (R Z6959 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z669,(R Z4022 u8 8),(R Z7803 u104 104),Z669⟩,⟨Z1344,(R Z4874 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2197 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7116,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z774,Z4266,Z774,Z774⟩,⟨(R Z1499 u85 85),Z5177,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2388,(R Z6612 u104 104),Z2388,Z2388⟩,⟨(R Z3260 u128 128),(R Z7374 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z3284 56),(R (R Z7420 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z808,Z4328,Z808,Z808⟩,⟨Z1525,Z5312,Z1525,Z1525⟩,⟨Z2435,Z6721,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3594,(R Z7565 u128 128),Z247⟩,⟨Z1001,Z4544,Z1001,Z1001⟩,⟨(R Z1657 u128 128),Z5816,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2682 116),(R Z6848 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3858,Z7680,(R u27 Z518 27)⟩,⟨(R Z1197 u85 85),(R Z4773 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1971 37),Z6136,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R Z2884 u52 52) 56),Z6996,(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨Z705,Z4118,Z705,Z705⟩,⟨(R u91 Z1381 91),Z5065,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),Z6454,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),(R Z7172 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7451,(R u1 Z39 1)⟩,⟨Z825,Z4390,Z825,Z825⟩,⟨Z1541,Z5442,Z1541,Z1541⟩,⟨Z2488,Z6764,Z2488,Z2488⟩⟩,⟨⟨(R Z322 u8 8),Z3658,(R (R (R Z7587 u21 21) u85 85) u128 128),(R Z322 u8 8)⟩,⟨Z1032,Z4642,Z1032,Z1032⟩,⟨Z1763,Z5973,Z1763,Z1763⟩,⟨(R u101 Z2738 101),Z6891,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3882,(R Z7740 u128 128),(R (R Z591 u10 10) u44 44)⟩,⟨Z1230,(R Z4802 u8 8),Z1230,Z1230⟩,⟨(R u121 Z2102 121),Z6274,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R Z7026 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z4170,Z728,Z728⟩,⟨(R u27 Z1398 27),Z5096,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z6538 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R (R Z7323 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,(R (R Z7491 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z905,Z4446,Z905,Z905⟩,⟨(R u27 Z1565 27),Z5485,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u52 52),Z6794,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z387,Z3742,(R (R (R Z7609 u21 21) u85 85) u104 104),Z387⟩,⟨Z1132,Z4686,Z1132,Z1132⟩,⟨(R u37 Z1880 37),Z6009,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2803 u120 120),Z6935,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u108 Z611 108),(R Z3992 u8 8),(R Z7771 u104 104),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4836 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2155 108),(R Z6345 u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2974 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z759,Z4228,Z759,Z759⟩,⟨Z1446,Z5157,Z1446,Z1446⟩,⟨Z2358,Z6582,Z2358,Z2358⟩,⟨(R Z3210 u128 128),(R Z7354 u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3536,Z7525,(R u36 Z161 36)⟩,⟨Z935,Z4504,Z935,Z935⟩,⟨Z1620,Z5637,Z1620,Z1620⟩,⟨Z2586,Z6819,Z2586,Z2586⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3789,(R Z7644 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1148,(R Z4752 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z6080,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2854 u120 120),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z674,(R Z4030 u8 8),(R Z7809 u104 104),Z674⟩,⟨(R u74 Z1349 74),(R Z4884 u8 8),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2203 108),(R (R Z6413 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7129 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z778,Z4280,Z778,Z778⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨Z2403,(R Z6623 u104 104),Z2403,Z2403⟩,⟨Z3267,Z7386,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3273 56),Z7401,(R u1 Z6 1)⟩,⟨Z787,Z4292,Z787,Z787⟩,⟨Z1509,Z5211,Z1509,Z1509⟩,⟨Z2414,Z6666,Z2414,Z2414⟩⟩,⟨⟨(R Z190 u100 100),Z3563,(R Z7531 u104 104),(R Z190 u100 100)⟩,⟨(R u91 Z964 91),Z4518,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1628,Z5735,Z1628,Z1628⟩,⟨(R Z2619 u52 52),Z6826,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u74 Z492 74),Z3816,(R Z7652 u104 104),(R u74 Z492 74)⟩,⟨(R Z1170 u21 21),(R Z4759 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1939 101),(R Z6098 u128 128),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2861 56),Z6972,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z685,(R Z4044 u8 8),(R (R Z7817 u104 104) u128 128),Z685⟩,⟨Z1355,(R Z4892 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2252 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7136 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3333,Z7428,(R u65 Z27 65)⟩,⟨Z814,Z4348,Z814,Z814⟩,⟨Z1530,Z5326,Z1530,Z1530⟩,⟨Z2444,Z6729,Z2444,Z2444⟩⟩,⟨⟨Z284,Z3614,(R (R (R Z7570 u21 21) u85 85) u104 104),Z284⟩,⟨Z1018,Z4594,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5851,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6855 u128 128),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3863,Z7691,(R u91 Z546 91)⟩,⟨Z1202,(R Z4781 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z6245,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),Z7003,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4128,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1387 91),Z5073,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),(R Z6464 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),(R Z7299 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3384,(R Z7463 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u65 Z859 65),Z4414,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1546,Z5452,Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6774,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z335,Z3670,(R (R Z7594 u21 21) u85 85),Z335⟩,⟨Z1095,Z4652,Z1095,Z1095⟩,⟨(R Z1812 u100 100),Z5982,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2760,Z6921,Z2760,Z2760⟩⟩,⟨⟨(R u108 Z598 108),Z3951,(R (R Z7747 u104 104) u128 128),(R u108 Z598 108)⟩,⟨Z1239,(R Z4810 u8 8),Z1239,Z1239⟩,⟨Z2122,(R Z6290 u128 128),Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7058,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z735,Z4186,Z735,Z735⟩,⟨(R u27 Z1404 27),Z5104,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨Z3193,(R (R (R Z7331 u21 21) u85 85) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,(R (R Z7498 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z914,Z4462,Z914,Z914⟩,⟨(R u91 Z1585 91),Z5493,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,(R Z6805 u128 128),Z2573,Z2573⟩⟩,⟨⟨Z400,Z3750,(R (R Z7621 u21 21) u85 85),Z400⟩,⟨Z1137,Z4700,Z1137,Z1137⟩,⟨(R u101 Z1891 101),Z6044,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2810 56),Z6943,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z642,(R Z4004 u8 8),Z7784,Z642⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4847 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2161 74),Z6364,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2979 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4248,Z765,Z765⟩,⟨Z1476,Z5165,Z1476,Z1476⟩,⟨Z2376,(R Z6599 u128 128),Z2376,Z2376⟩,⟨Z3236,(R Z7362 u104 104),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3277,Z7408,(R u1 Z11 1)⟩,⟨Z800,Z4308,Z800,Z800⟩,⟨Z1518,Z5219,Z1518,Z1518⟩,⟨Z2427,(R Z6672 u128 128),Z2427,Z2427⟩⟩,⟨⟨Z194,Z3569,(R Z7541 u104 104),Z194⟩,⟨(R u91 Z973 91),Z4526,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z5751,Z1643,Z1643⟩,⟨(R u116 Z2626 116),Z6839,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3829,Z7658,(R u74 Z504 74)⟩,⟨Z1182,(R Z4765 u8 8),Z1182,Z1182⟩,⟨Z1958,Z6109,Z1958,Z1958⟩,⟨(R u56 Z2868 56),Z6982,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z698 74),Z4080,(R Z7842 u128 128),(R u74 Z698 74)⟩,⟨(R u27 Z1367 27),Z4910,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2259 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7143,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3340,Z7439,(R u65 Z31 65)⟩,⟨Z818,Z4364,Z818,Z818⟩,⟨Z1534,Z5397,Z1534,Z1534⟩,⟨Z2451,Z6738,Z2451,Z2451⟩⟩,⟨⟨Z293,Z3632,(R (R (R Z7577 u21 21) u85 85) u128 128),Z293⟩,⟨(R u116 Z1025 116),Z4614,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u36 Z1726 36),(R (R Z5902 u21 21) u85 85),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u37 Z2703 37),(R Z6861 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,Z7699,(R u91 Z557 91)⟩,⟨(R u56 Z1210 56),(R Z4785 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2000 101),Z6258,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),(R Z7011 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4148,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1391 91),Z5086,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2287 37),Z6497,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3155,Z7310,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7474,(R u65 Z67 65)⟩,⟨Z883,Z4426,Z883,Z883⟩,⟨Z1552,Z5462,Z1552,Z1552⟩,⟨Z2548,Z6783,Z2548,Z2548⟩⟩,⟨⟨Z350,Z3713,(R (R Z7599 u21 21) u85 85),Z350⟩,⟨Z1109,Z4666,Z1109,Z1109⟩,⟨Z1817,Z5993,Z1817,Z1817⟩,⟨Z2771,Z6926,Z2771,Z2771⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z3980 u8 8),(R Z7758 u128 128),(R u108 (R u74 Z604 74) 108)⟩,⟨(R Z1249 u120 120),(R Z4817 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6305,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2951 57),(R Z7074 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z751,Z4199,Z751,Z751⟩,⟨(R u91 Z1424 91),Z5125,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,(R Z6569 u104 104),Z2345,Z2345⟩,⟨Z3203,Z7338,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z7502,(R u65 Z125 65)⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u91 Z1592 91),Z5507,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2579 116),(R (R Z6809 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3757,(R (R (R Z7626 u21 21) u85 85) u128 128),(R Z404 u104 104)⟩,⟨Z1141,Z4722,Z1141,Z1141⟩,⟨(R u101 Z1895 101),Z6062,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2816 56),(R Z6951 u104 104),(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z665,(R Z4016 u8 8),Z7789,Z665⟩,⟨(R Z1330 u10 10),(R Z4858 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2191 u44 44),(R Z6370 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2998,Z7109,Z2998,Z2998⟩⟩,⟨⟨Z771,Z4260,Z771,Z771⟩,⟨(R Z1495 u85 85),Z5173,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2380,(R Z6609 u104 104),Z2380,Z2380⟩,⟨Z3257,(R Z7369 u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3281 56),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u65 Z19 65)⟩,⟨Z805,Z4320,Z805,Z805⟩,⟨Z1522,Z5261,Z1522,Z1522⟩,⟨Z2432,Z6716,Z2432,Z2432⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3579,Z7555,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z982 91),Z4534,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1654 u128 128),Z5800,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2646,Z6845,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z509 74),Z3839,(R Z7665 u104 104),(R u74 Z509 74)⟩,⟨Z1194,(R Z4770 u8 8),Z1194,Z1194⟩,⟨(R u37 Z1962 37),Z6125,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2875 56),Z6992,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z702 74),Z4112,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1378 91),Z5057,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3116 57),(R (R Z7151 u104 104) u128 128),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z7447,Z35⟩,⟨Z822,Z4378,Z822,Z822⟩,⟨Z1538,Z5428,Z1538,Z1538⟩,⟨(R u108 Z2468 108),Z6745,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z297,Z3639,(R (R Z7582 u21 21) u85 85),Z297⟩,⟨Z1029,Z4622,Z1029,Z1029⟩,⟨(R Z1760 u100 100),Z5965,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u101 Z2729 101),Z6872,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3879,Z7735,(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1222 u8 8),(R Z4799 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2093 121),Z6269,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z7022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z721,Z4164,Z721,Z721⟩,⟨(R u27 Z1395 27),Z5093,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z6510,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,(R (R Z7320 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3441,(R Z7482 u128 128),(R u65 Z71 65)⟩,⟨Z898,Z4438,Z898,Z898⟩,⟨(R u27 Z1559 27),Z5479,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,Z6791,Z2561,Z2561⟩⟩,⟨⟨Z382,Z3721,(R (R (R Z7604 u21 21) u85 85) u128 128),Z382⟩,⟨Z1113,Z4672,Z1113,Z1113⟩,⟨(R u36 Z1831 36),Z6005,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2800 u120 120),(R Z6931 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z608,(R Z3986 u8 8),(R Z7767 u128 128),Z608⟩,⟨(R Z1253 u120 120),(R Z4826 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u74 Z2150 74),(R Z6320 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2955 57),(R Z7087 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z755,Z4222,Z755,Z755⟩,⟨(R u91 Z1428 91),Z5141,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),Z6578,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3207 u128 128),Z7347,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z7519,(R u65 Z130 65)⟩,⟨Z932,Z4490,Z932,Z932⟩,⟨Z1603,Z5566,Z1603,Z1603⟩,⟨(R u116 Z2583 116),(R (R Z6815 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3782,Z7633,(R u1 Z424 1)⟩,⟨(R Z1145 u85 85),Z4730,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1899 101),(R Z6070 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R (R Z6960 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z670,(R Z4024 u8 8),(R Z7805 u104 104),Z670⟩,⟨(R u74 Z1345 74),(R Z4876 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2198 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7118,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z775,Z4270,Z775,Z775⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨Z2389,(R Z6618 u104 104),Z2389,Z2389⟩,⟨(R Z3262 u128 128),(R Z7375 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3287,(R (R Z7421 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z809,Z4336,Z809,Z809⟩,⟨Z1526,Z5315,Z1526,Z1526⟩,⟨Z2437,Z6722,Z2437,Z2437⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3596,(R Z7566 u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1011 u52 52),Z4546,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1658 u128 128),Z5821,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2688 116),Z6850,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3859,(R Z7681 u128 128),(R u27 Z522 27)⟩,⟨(R Z1198 u85 85),(R Z4775 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1972 37),(R Z6140 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2916 57),Z6998,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z706,Z4120,Z706,Z706⟩,⟨(R u91 Z1382 91),Z5066,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6456,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z3136 121),Z7293,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3376,(R Z7453 u104 104),(R u1 Z41 1)⟩,⟨Z826,Z4396,Z826,Z826⟩,⟨Z1542,Z5445,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z6766 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z323 u8 8),Z3661,(R (R Z7588 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R u116 Z1033 116),Z4644,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R Z6893 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z592 74),Z3883,(R Z7742 u104 104),(R u74 Z592 74)⟩,⟨Z1232,(R Z4804 u8 8),Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z6282,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7029,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z729,Z4178,Z729,Z729⟩,⟨(R u27 Z1399 27),Z5099,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z6540 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R (R Z7492 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z906,Z4448,Z906,Z906⟩,⟨(R u27 Z1566 27),Z5486,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2567 u52 52),Z6796,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z390,Z3743,(R (R (R Z7610 u21 21) u85 85) u104 104),Z390⟩,⟨Z1133,Z4688,Z1133,Z1133⟩,⟨(R u37 Z1885 37),Z6010,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,Z6936,Z2804,Z2804⟩⟩,⟨⟨Z618,(R Z3996 u8 8),(R Z7773 u104 104),Z618⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4838 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6349 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2975 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z760,Z4230,Z760,Z760⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨Z2367,Z6590,Z2367,Z2367⟩,⟨Z3211,Z7356,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3538,Z7526,(R Z162 u8 8)⟩,⟨Z936,Z4506,Z936,Z936⟩,⟨Z1621,Z5692,Z1621,Z1621⟩,⟨Z2587,Z6820,Z2587,Z2587⟩⟩,⟨⟨(R u65 Z443 65),Z3801,Z7646,(R u65 Z443 65)⟩,⟨Z1157,(R Z4753 u8 8),Z1157,Z1157⟩,⟨(R u101 Z1904 101),Z6090,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2855 u120 120),(R (R Z6965 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z675,(R Z4032 u8 8),(R Z7810 u104 104),Z675⟩,⟨(R u74 Z1350 74),(R Z4886 u8 8),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2205 108),(R (R Z6414 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7131,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z780,Z4282,Z780,Z780⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨Z2404,(R Z6624 u104 104),Z2404,Z2404⟩,⟨Z3268,(R Z7387 u128 128),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3274,Z7402,(R u1 Z7 1)⟩,⟨Z789,Z4302,Z789,Z789⟩,⟨Z1510,Z5213,Z1510,Z1510⟩,⟨Z2417,Z6667,Z2417,Z2417⟩⟩,⟨⟨(R Z191 u100 100),Z3564,Z7533,(R Z191 u100 100)⟩,⟨(R u91 Z967 91),Z4520,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,Z5736,Z1634,Z1634⟩,⟨(R u116 Z2621 116),Z6827,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3823,Z7654,(R u74 Z497 74)⟩,⟨Z1173,(R Z4760 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1940 101),(R Z6100 u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2862 56),Z6973,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z686,(R Z4046 u8 8),Z7834,Z686⟩,⟨(R u27 Z1362 27),(R Z4893 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2253 108),(R (R Z6425 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7137 u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z7429,(R u65 Z28 65)⟩,⟨Z815,Z4358,Z815,Z815⟩,⟨Z1531,Z5383,Z1531,Z1531⟩,⟨Z2445,(R Z6730 u128 128),Z2445,Z2445⟩⟩,⟨⟨Z285,Z3615,(R (R Z7572 u21 21) u85 85),Z285⟩,⟨(R u116 Z1019 116),Z4596,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5852,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z6857 u104 104),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3864,Z7694,(R u91 Z550 91)⟩,⟨(R u56 Z1205 56),(R Z4782 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1997 101),Z6250,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),Z7006,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z711,Z4132,Z711,Z711⟩,⟨(R u91 Z1388 91),Z5076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),Z6469,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3144 121),Z7301,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,(R Z7465 u104 104),(R u65 Z64 65)⟩,⟨(R u65 Z866 65),Z4416,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1547,Z5453,Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z6777,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z347,Z3707,(R (R Z7595 u21 21) u85 85),Z347⟩,⟨Z1106,Z4656,Z1106,Z1106⟩,⟨(R Z1813 u100 100),Z5986,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u56 Z2764 56),Z6922,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3974 u8 8),Z7754,(R u108 Z600 108)⟩,⟨Z1241,(R Z4811 u8 8),Z1241,Z1241⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6297 u21 21) u85 85),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2948 57),(R Z7060 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,Z4190,Z739,Z739⟩,⟨(R u91 Z1421 91),Z5106,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2336,Z6560,Z2336,Z2336⟩,⟨Z3194,Z7333,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R (R Z7499 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z918,Z4464,Z918,Z918⟩,⟨(R u91 Z1586 91),Z5500,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,(R (R Z6806 u21 21) u85 85),Z2574,Z2574⟩⟩,⟨⟨(R Z401 u104 104),Z3752,(R (R (R Z7622 u21 21) u85 85) u128 128),(R Z401 u104 104)⟩,⟨Z1138,Z4704,Z1138,Z1138⟩,⟨(R u101 Z1892 101),Z6048,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2811 56),Z6944,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z643,(R Z4006 u8 8),Z7785,Z643⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2162 74),Z6365,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2980 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z766,Z4250,Z766,Z766⟩,⟨Z1483,Z5170,Z1483,Z1483⟩,⟨Z2377,(R Z6600 u128 128),Z2377,Z2377⟩,⟨Z3237,Z7364,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3278 56),(R (R Z7411 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R Z801 u8 8),Z4310,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,Z5221,Z1519,Z1519⟩,⟨Z2429,Z6678,Z2429,Z2429⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3570,(R Z7543 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z977 91),Z4528,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z5752,Z1646,Z1646⟩,⟨(R u116 Z2627 116),(R Z6840 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3830,(R Z7661 u104 104),(R u74 Z506 74)⟩,⟨Z1183,(R Z4766 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1959 37),Z6113,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2869 56),Z6983,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z699,Z4094,(R Z7848 u128 128),Z699⟩,⟨(R u27 Z1368 27),Z4914,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2261 108),(R (R Z6438 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,(R Z7144 u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,Z7442,(R u65 Z32 65)⟩,⟨Z819,Z4366,Z819,Z819⟩,⟨Z1535,Z5401,Z1535,Z1535⟩,⟨Z2455,(R Z6740 u104 104),Z2455,Z2455⟩⟩,⟨⟨Z294,Z3633,(R (R Z7578 u21 21) u85 85),Z294⟩,⟨Z1026,Z4616,Z1026,Z1026⟩,⟨(R Z1737 u38 38),(R Z5922 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2708 37),(R (R Z6862 u104 104) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3874,Z7703,(R u91 Z558 91)⟩,⟨(R u56 Z1214 56),(R Z4787 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 (R u36 Z2028 36) 56),Z6260,(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩,⟨(R u121 Z2934 121),(R Z7013 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4154,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1392 91),Z5088,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z6498,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3158,(R Z7312 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,Z7476,(R u65 Z68 65)⟩,⟨Z885,Z4428,Z885,Z885⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨Z2551,Z6784,Z2551,Z2551⟩⟩,⟨⟨Z352,Z3716,(R (R Z7600 u21 21) u85 85),Z352⟩,⟨Z1110,Z4668,Z1110,Z1110⟩,⟨(R u36 Z1819 36),Z5994,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2778 u38 38),Z6927,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3982 u8 8),Z7760,(R u74 Z605 74)⟩,⟨(R Z1250 u120 120),(R Z4819 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2144 108),Z6313,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),Z7080,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z752,Z4200,Z752,Z752⟩,⟨(R u91 Z1425 91),Z5135,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,(R Z6570 u104 104),Z2348,Z2348⟩,⟨Z3204,Z7341,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,(R Z7504 u104 104),(R u65 Z126 65)⟩,⟨Z929,Z4472,Z929,Z929⟩,⟨(R u91 Z1596 91),Z5508,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2580 116),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3763,(R (R Z7630 u21 21) u85 85),(R Z405 u104 104)⟩,⟨(R Z1142 u85 85),Z4724,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1896 101),Z6064,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2821,Z6953,Z2821,Z2821⟩⟩,⟨⟨Z666,(R Z4018 u8 8),(R Z7790 u128 128),Z666⟩,⟨(R Z1331 u10 10),(R Z4869 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2193 u44 44),(R Z6372 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7110 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z772,Z4262,Z772,Z772⟩,⟨Z1496,Z5175,Z1496,Z1496⟩,⟨Z2381,(R Z6610 u104 104),Z2381,Z2381⟩,⟨(R Z3258 u128 128),(R Z7371 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z3282 56),(R (R Z7417 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z806,Z4324,Z806,Z806⟩,⟨Z1523,Z5297,Z1523,Z1523⟩,⟨Z2433,(R (R Z6718 u21 21) u85 85),Z2433,Z2433⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R Z7556 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨(R Z1655 u128 128),Z5805,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2675 116),Z6846,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3841,Z7673,(R u74 Z510 74)⟩,⟨(R Z1195 u85 85),(R Z4771 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1969 37),Z6130,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2879 56),(R Z6993 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z703 74),Z4114,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1379 91),Z5058,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 Z3118 57),Z7161,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7448,(R u1 Z36 1)⟩,⟨Z823,Z4380,Z823,Z823⟩,⟨Z1539,Z5429,Z1539,Z1539⟩,⟨(R u108 Z2474 108),Z6746,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z298,Z3641,(R (R Z7583 u21 21) u85 85),Z298⟩,⟨(R u116 Z1030 116),Z4624,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1761 u100 100),Z5966,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 Z2732 101),Z6881,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3880,Z7736,(R (R Z589 u10 10) u44 44)⟩,⟨Z1228,(R Z4800 u8 8),Z1228,Z1228⟩,⟨(R u121 Z2096 121),Z6270,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),Z7024,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,⟨(R u27 Z1396 27),Z5094,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z6522,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3175,(R (R Z7321 u21 21) u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3443,(R (R Z7489 u21 21) u85 85),Z88⟩,⟨Z901,Z4442,Z901,Z901⟩,⟨(R u27 Z1560 27),Z5480,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u52 52),(R Z6792 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z384,Z3722,(R (R (R Z7606 u21 21) u85 85) u104 104),Z384⟩,⟨Z1114,Z4682,Z1114,Z1114⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6006,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R Z2801 u120 120),Z6932,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u108 Z609 108),(R Z3988 u8 8),(R Z7768 u128 128),(R u108 Z609 108)⟩,⟨Z1254,(R Z4827 u8 8),Z1254,Z1254⟩,⟨(R u74 Z2152 74),Z6325,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2956 57),Z7092,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z757,Z4224,Z757,Z757⟩,⟨(R u91 Z1429 91),Z5146,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),Z6580,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3208 u128 128),Z7351,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3514,Z7522,Z139⟩,⟨Z933,Z4496,Z933,Z933⟩,⟨Z1606,Z5570,Z1606,Z1606⟩,⟨Z2584,(R (R Z6816 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3783,Z7640,(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1146 u85 85),Z4732,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),(R Z6072 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2851,(R (R Z6961 u21 21) u85 85),Z2851,Z2851⟩⟩,⟨⟨Z671,(R Z4026 u8 8),(R Z7806 u104 104),Z671⟩,⟨(R u74 Z1347 74),(R Z4882 u8 8),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2200 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7119,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z776,Z4272,Z776,Z776⟩,⟨Z1501,Z5185,Z1501,Z1501⟩,⟨Z2392,(R Z6620 u104 104),Z2392,Z2392⟩,⟨Z3265,(R (R Z7376 u104 104) u128 128),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R (R (R Z7422 u21 21) u85 85) u128 128),(R u65 Z24 65)⟩,⟨Z811,Z4342,Z811,Z811⟩,⟨Z1527,Z5318,Z1527,Z1527⟩,⟨Z2438,(R Z6723 u104 104),Z2438,Z2438⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3602,(R (R Z7567 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),Z4548,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5841,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6851,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3860,Z7685,(R u27 Z531 27)⟩,⟨Z1199,(R Z4776 u8 8),Z1199,Z1199⟩,⟨(R u37 Z1973 37),Z6238,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2918 57),Z6999,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z707,Z4122,Z707,Z707⟩,⟨(R u91 Z1383 91),Z5068,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6457,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z3137 121),(R (R Z7294 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7455,(R u1 Z42 1)⟩,⟨Z828,Z4398,Z828,Z828⟩,⟨Z1543,Z5446,Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z6769,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3663,(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z324 u8 8)⟩,⟨(R u116 Z1034 116),Z4646,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u36 Z1773 36),(R (R Z5977 u21 21) u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2753,Z6899,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z593 74),Z3884,(R Z7743 u104 104),(R u74 Z593 74)⟩,⟨Z1233,(R Z4805 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2109 121),Z6286,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),Z7034,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z732,Z4180,Z732,Z732⟩,⟨(R u27 Z1400 27),Z5100,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6546,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,(R (R Z7326 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u1 Z100 1)⟩,⟨Z908,Z4450,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5487,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2568 116),(R Z6798 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z391,Z3746,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z391⟩,⟨Z1134,Z4690,Z1134,Z1134⟩,⟨(R (R u37 Z1888 37) u38 38),Z6018,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2805 u120 120),Z6937,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z621,(R Z3998 u8 8),(R Z7774 u104 104),Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4842 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),(R (R Z6350 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,Z4242,Z761,Z761⟩,⟨(R Z1469 u21 21),Z5159,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2369,Z6594,Z2369,Z2369⟩,⟨Z3219,Z7357,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z184,Z3539,Z7528,Z184⟩,⟨(R u27 Z941 27),Z4508,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,Z5723,Z1622,Z1622⟩,⟨Z2592,(R Z6821 u104 104),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z447 65),Z3803,Z7647,(R u65 Z447 65)⟩,⟨Z1158,(R Z4754 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1936 101),Z6092,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2856 u120 120),(R (R Z6968 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z679,(R Z4038 u8 8),(R (R Z7811 u104 104) u128 128),Z679⟩,⟨Z1351,(R Z4887 u8 8),Z1351,Z1351⟩,⟨Z2209,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2209,Z2209⟩,⟨Z3052,Z7132,Z3052,Z3052⟩⟩,⟨⟨Z781,Z4286,Z781,Z781⟩,⟨Z1506,Z5192,Z1506,Z1506⟩,⟨Z2406,(R (R Z6625 u104 104) u128 128),Z2406,Z2406⟩,⟨(R u56 Z3269 56),Z7390,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36492 ok36492)
