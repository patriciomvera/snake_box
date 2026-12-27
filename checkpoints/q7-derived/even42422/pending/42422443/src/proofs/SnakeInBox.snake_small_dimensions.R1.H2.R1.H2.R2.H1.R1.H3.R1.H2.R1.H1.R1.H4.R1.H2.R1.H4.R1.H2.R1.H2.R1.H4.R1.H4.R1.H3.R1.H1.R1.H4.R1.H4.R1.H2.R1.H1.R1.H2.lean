import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s15855 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 9150621013826612281444) (lf 286727) (lf 286727)) (lf 1466531) (lf 1810525) (lf 3260783)) (node (node (lf 11544002701) (lf 7231862344203410636812) (lf 11544002701) (lf 11544002701)) (lf 16845856923) (lf 57731273498665) (lf 954870334661230632)) (node (node (lf 981886983818403986) (lf 12616958000) (lf 981886983818403986) (lf 981886983818403986)) (lf 11806492703664705601592) (lf 13872496543863466164280) (lf 1117009268907638868)) (node (lf 3154452519) (lf 14966972559) (lf 3326235) (lf 9297933724652820332584))) (node (node (node (lf 2483134469) (lf 16577232932) (lf 2483134469) (lf 2483134469)) (lf 9002857884217955877012) (lf 1826911) (lf 3375485)) (node (node (lf 10403111059) (lf 108861181181966) (lf 10403111059) (lf 10403111059)) (lf 68723839311901) (lf 13503584176538449985582) (lf 878300895061114926)) (node (node (lf 121506572230797) (lf 120959433146436) (lf 121506572230797) (lf 121506572230797)) (lf 55531042054213) (lf 14020102025499227619388) (lf 1135032463510175844)) (node (lf 89464347826474012186542088) (lf 16443482325) (lf 3424567) (lf 8265006130714777223212))) (node (node (node (lf 1006706695) (lf 666607518621007880) (lf 1006706695) (lf 1006706695)) (lf 2023591) (lf 193522637217884) (lf 954870333587488792)) (node (node (lf 7822230218758660702340) (lf 9932963860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115557073053) (lf 1859763) (lf 1135014320561684532)) (node (node (lf 999886538786652302) (lf 999907975907491910) (lf 999886538786652302) (lf 999886538786652302)) (lf 1646665) (lf 1148555360443547838) (lf 7084360455804573614104)) (node (lf 33538393350181) (lf 14430150809) (lf 3260741) (lf 9372080991117006307372))) (node (node (node (lf 110512261243017) (lf 81373255860236) (lf 110512261243017) (lf 110512261243017)) (lf 12416622745) (lf 125909316706469) (lf 1144021518205829148)) (node (node (lf 101715094446217) (lf 107762474844186) (lf 101715094446217) (lf 101715094446217)) (lf 4228341791) (lf 16980549861) (lf 1135014321366990912)) (node (lf 88255274414894044227608580) (lf 1794255) (lf 3547567) (lf 7822284264148849655836)) (node (lf 11745419407) (lf 1117015867253227672) (lf 3178845) (lf 9372062987713613070400)))) (node (node (node (node (lf 1204357) (lf 9127223304) (lf 1204357) (lf 1204357)) (lf 33538661720085) (lf 68725718556749) (lf 3359091)) (node (node (lf 81605370723245044522893318) (lf 7231970430594467725324) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 35738222026797) (lf 66527500738633) (lf 1116999921246863400)) (node (node (lf 51129237069845) (lf 14898937904) (lf 51129237069845) (lf 51129237069845)) (lf 106115624304824) (lf 8523849851) (lf 1026938375871692886)) (node (lf 15503532199) (lf 5839167571) (lf 3309861) (lf 9150485872852442087464))) (node (node (node (lf 4630814725) (lf 16577495108) (lf 4630814725) (lf 4630814725)) (lf 319511) (lf 105785658228184424664121374) (lf 3383707)) (node (node (lf 29139004497941) (lf 9530359822) (lf 29139004497941) (lf 29139004497941)) (lf 95507501207548606221221916) (lf 1007699) (lf 1008913530592428078)) (node (node (lf 121508719730829) (lf 120959567364166) (lf 121508719730829) (lf 121508719730829)) (lf 97926681115943859833552900) (lf 14020102025498824769596) (lf 1144040762276560998)) (node (lf 828755251310133384) (lf 16443416725) (lf 3391803) (lf 9371810775139363586092))) (node (node (node (lf 10134560903) (lf 103363220307976) (lf 10134560903) (lf 10134560903)) (lf 4362543157) (lf 7181475939) (lf 1116999920173121560)) (node (node (lf 5838725143) (lf 990873288056373268) (lf 5838725143) (lf 5838725143)) (lf 139100905971869) (lf 8121131109) (lf 954870335869190202)) (node (lf 1351843) (lf 57729259970569) (lf 70927023841345) (lf 6346436651858344083484)) (node (lf 12684992677) (lf 16711868617) (lf 3211591) (lf 9297996781644673400884))) (node (node (node (lf 7379454317793297612932) (lf 84671790792716) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16711688377) (lf 1099004218327990436) (lf 954870333990141982)) (node (node (lf 32437673631771) (lf 10335666202) (lf 32437673631771) (lf 32437673631771)) (lf 12953575599) (lf 16443547829) (lf 1008916280780783688)) (node (lf 125905692598437) (lf 5167947789) (lf 3260685) (lf 7822320292945868685340)) (node (lf 3288719405) (lf 6376104027) (lf 3162463) (lf 9371954905720602493000)))) (node (node (node (node (lf 1335431) (lf 12013633548) (lf 1335431) (lf 1335431)) (lf 103916265447589) (lf 105181121517887267174711324) (lf 3375481)) (node (node (lf 927837191354310790) (lf 990868891218182156) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723570860085) (lf 13282128667113555558440) (lf 878300894926897196)) (node (node (lf 33537050976269) (lf 107764756545596) (lf 33537050976269) (lf 33537050976269)) (lf 12953551032) (lf 16980599003) (lf 1144031966183538774)) (node (lf 15503515783) (lf 14698569875) (lf 3375413) (lf 9150620980841263448104))) (node (node (node (lf 13221568645) (lf 2023528) (lf 13221568645) (lf 13221568645)) (lf 1515687) (lf 140202833862815) (lf 878288798956634136)) (node (node (lf 83418980840616371454885892) (lf 7305604288900155785236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139101174472891) (lf 2007267) (lf 1144021519413788718)) (node (node (lf 990895282651824268) (lf 14764851292) (lf 990895282651824268) (lf 990895282651824268)) (lf 1026937276495052932) (lf 16980549821) (lf 6198808653873847435288)) (node (lf 101166412497032) (lf 12618104422856248672278) (lf 3350935) (lf 9150593961442522431532))) (node (node (node (lf 11208351879) (lf 122054918258696) (lf 11208351879) (lf 11208351879)) (lf 4362543145) (lf 1876069) (lf 878297595318222876)) (node (node (lf 14429642899) (lf 8117459186528457113620) (lf 14429642899) (lf 14429642899)) (lf 9298023808194401632412) (lf 8389566549) (lf 1144021520219095098)) (node (lf 1351717) (lf 13490512009) (lf 70926889590881) (lf 7084324429206577840156)) (node (lf 1548461) (lf 15101239449) (lf 3391829) (lf 9298023806540972556346))) (node (node (node (lf 122891) (lf 107761535320076) (lf 122891) (lf 122891)) (lf 1531963) (lf 108203214782563847118569510) (lf 1116999920575774750)) (node (node (lf 87421711769747) (lf 103365099356196) (lf 87421711769747) (lf 87421711769747)) (lf 12819325087) (lf 974951) (lf 1135017070347386952)) (node (lf 125906229436549) (lf 7449862223) (lf 3277077) (lf 9150620974244193681436)) (node (lf 35737416605737) (lf 14832853203) (lf 3342687) (lf 9150620998433449492552)))) (node (node (node (node (lf 1597603) (lf 12013649934) (lf 1597603) (lf 1597603)) (lf 6936804533563976614036) (lf 1135030266232520916) (lf 3506553)) (node (node (lf 3288440841) (lf 90169483231246) (lf 3288440841) (lf 3288440841)) (lf 35738221977629) (lf 2072749) (lf 1035935128222482476)) (node (node (lf 10478164998020038606868) (lf 12617318460) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1630403) (lf 16846119099) (lf 1135030264486920288)) (node (lf 57727649128485) (lf 12544308434414017740820) (lf 3506485) (lf 9297969755648862617644))) (node (node (node (lf 11074183301) (lf 78074452492296) (lf 11074183301) (lf 11074183301)) (lf 1564839) (lf 9371954918371161194654) (lf 878300893584719896)) (node (node (lf 117110136316053) (lf 103364025614356) (lf 117110136316053) (lf 117110136316053)) (lf 103916399599773) (lf 2023603) (lf 1008913530995081268)) (node (node (lf 87421577519247) (lf 7231970443788607258660) (lf 87421577519247) (lf 87421577519247)) (lf 8486466157489772093634) (lf 70927023726687) (lf 7084306412609045069848)) (node (lf 12483674284) (lf 14430036119) (lf 3547567) (lf 9371972904725949218860))) (node (node (node (lf 2751668233) (lf 74773770403848) (lf 2751668233) (lf 2751668233)) (lf 8120639529) (lf 57731139018789) (lf 1008913529384468508)) (node (node (lf 1261038683667218452) (lf 81371243282452) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 4362592303) (lf 16980582645) (lf 1008913531800387648)) (node (lf 55528894308389) (lf 1646729) (lf 14167680482238421270592) (lf 9297969746852769595420)) (node (lf 11611185293) (lf 15101141145) (lf 3408215) (lf 9298167925027583557696))) (node (node (node (lf 81000834017453136196747268) (lf 9396092940) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12685107355) (lf 135255433986214) (lf 878297596123529256)) (node (node (lf 102815008776339) (lf 122056797306916) (lf 102815008776339) (lf 102815008776339)) (lf 17114325151) (lf 2023655) (lf 963886881576763476)) (node (lf 8412526037914533249156) (lf 1827023) (lf 3490073) (lf 7379472340983537303592)) (node (lf 434227) (lf 14967070875) (lf 3359079) (lf 9371981940512506298464))))) (node (node (node (node (node (lf 286739) (lf 9372081032898448162936) (lf 286739) (lf 286739)) (lf 1466515) (lf 68725987057749) (lf 3285391)) (node (node (lf 94568470126724) (lf 738667313292935180) (lf 94568470126724) (lf 94568470126724)) (lf 9224227824150620029082) (lf 66527500755017) (lf 1008913530189774888)) (node (node (lf 981886983952621714) (lf 13153894448) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806492703664705601584) (lf 16712114361) (lf 1135023667417153620)) (node (lf 6912548903) (lf 1843407) (lf 3490077) (lf 9371720700947792756776))) (node (node (node (lf 4630618117) (lf 1466416) (lf 4630618117) (lf 4630618117)) (lf 516153) (lf 69825498701911) (lf 3391869)) (node (node (lf 14161240211) (lf 120955809267726) (lf 14161240211) (lf 14161240211)) (lf 68723570810925) (lf 13503584176538181550126) (lf 878307492130979886)) (node (node (lf 121508719730843) (lf 13154189380) (lf 121508719730843) (lf 121508719730843)) (lf 97926090784102505085681668) (lf 114852675792889672658288700) (lf 1144039662764933220)) (node (lf 89464347826477860678582280) (lf 14832803989) (lf 3506487) (lf 8412580083304722071596))) (node (node (node (lf 4764803079) (lf 84671522357256) (lf 4764803079) (lf 4764803079)) (lf 2023575) (lf 1843423) (lf 1008913529116033048)) (node (node (lf 7822230220957683957892) (lf 9933013012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139101174472877) (lf 9224480056518695862450) (lf 1144021519816441908)) (node (node (lf 999903581552459926) (lf 120954869891164) (lf 999903581552459926) (lf 999903581552459926)) (lf 57729259987013) (lf 140204243140798) (lf 7379562404179991855128)) (node (lf 26941055082509) (lf 15101255881) (lf 3293509) (lf 9371846805035894243374))) (node (node (node (lf 756688309476966532) (lf 6936642381429482881036) (lf 756688309476966532) (lf 756688309476966532)) (lf 16711622837) (lf 16443547845) (lf 878294296917508126)) (node (node (lf 10268876937) (lf 108861986488346) (lf 10268876937) (lf 10268876937)) (lf 8523341883) (lf 16980549845) (lf 1144021520621748288)) (node (lf 125905424130211) (lf 1794243) (lf 3383707) (lf 9150449837458353291292)) (node (lf 12819226767) (lf 1117010369560772760) (lf 3195229) (lf 9372081002112122585152)))) (node (node (node (node (lf 1335429) (lf 12013600776) (lf 1335429) (lf 1335429)) (lf 93091568025198314593337380) (lf 68725718556701) (lf 3391859)) (node (node (lf 113260302033030) (lf 8117414146134136815628) (lf 113260302033030) (lf 113260302033030)) (lf 35738222026781) (lf 66527500738601) (lf 1135014319756378152)) (node (node (lf 33537051025421) (lf 852016) (lf 33537051025421) (lf 33537051025421)) (lf 106115624304824) (lf 8389615723) (lf 1035945575126450262)) (node (lf 15503515811) (lf 14295916691) (lf 3375401) (lf 9371846801737359360040))) (node (node (node (lf 9463472261) (lf 16577511494) (lf 9463472261) (lf 9463472261)) (lf 93696104730989123072213014) (lf 123710025195679) (lf 3178881)) (node (node (lf 46731190542357) (lf 9530507278) (lf 46731190542357) (lf 46731190542357)) (lf 106115557187765) (lf 111830139851395718072385586) (lf 1026927929101942830)) (node (node (lf 846763051944411276) (lf 13288407110) (lf 846763051944411276) (lf 846763051944411276)) (lf 1026937276696404162) (lf 16980599005) (lf 1135043458626453624)) (node (lf 101166412513444) (lf 134705007206549) (lf 3440955) (lf 9150485875051465343020))) (node (node (node (lf 11208302727) (lf 107761266884616) (lf 11208302727) (lf 11208302727)) (lf 3825639465) (lf 15504023779) (lf 1135014318682636312)) (node (node (lf 10671562903) (lf 8117414150532183326740) (lf 10671562903) (lf 10671562903)) (lf 139100905906333) (lf 8121131093) (lf 1026927929907249210)) (node (lf 15235063971) (lf 110514274869385) (lf 70927023808609) (lf 6420223628153316507676)) (node (lf 11611185293) (lf 16711868569) (lf 3227975) (lf 7822284277342989189172))) (node (node (node (lf 900812294652502150) (lf 90169349013516) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524441) (lf 1892455) (lf 963877533244899358)) (node (node (lf 85232590831888008332066826) (lf 10335813658) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575583) (lf 16443416757) (lf 1026930679290298440)) (node (lf 125906229469349) (lf 6241755149) (lf 3326221) (lf 8486403079600620503068)) (node (lf 35737416622121) (lf 6241869851) (lf 3211615) (lf 8486529204579442917448)))) (node (node (node (node (lf 1597575) (lf 16577036300) (lf 1597575) (lf 1597575)) (lf 101716973625493) (lf 139103322218709) (lf 3408249)) (node (node (lf 1006739465) (lf 5682263785514463297550) (lf 1006739465) (lf 1006739465)) (lf 68723570860077) (lf 13282196222757233557544) (lf 878307491996762156)) (node (node (lf 51129237020685) (lf 108864268189756) (lf 51129237020685) (lf 51129237020685)) (lf 565315) (lf 16980598971) (lf 1026943873429831776)) (node (lf 1384489) (lf 1744981) (lf 3391797) (lf 9371981909726180720680))) (node (node (node (lf 10000375941) (lf 2023534) (lf 10000375941) (lf 10000375941)) (lf 1515671) (lf 122610245099679) (lf 878294296514854936)) (node (node (lf 86321931657363) (lf 693635713455046676) (lf 86321931657363) (lf 86321931657363)) (lf 103916399665325) (lf 2007251) (lf 878307492533633076)) (node (node (lf 1302559) (lf 14764998748) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 16980353213) (lf 7084252369413516525592)) (node (lf 11745468579) (lf 12618104419007622332438) (lf 3408193) (lf 9298167914032467279916))) (node (node (node (lf 13355835527) (lf 9127657480) (lf 13355835527) (lf 13355835527)) (lf 4362543129) (lf 57731139264581) (lf 878300893853155356)) (node (node (lf 10671546503) (lf 891794097059708948) (lf 10671546503) (lf 10671546503)) (lf 9298010295745849426076) (lf 8389566517) (lf 900827140743299136)) (node (lf 29140078338083) (lf 1646789) (lf 70926889590849) (lf 9371720694350722990108)) (node (lf 1417357) (lf 16711852233) (lf 3490133) (lf 9371846811632964010042))) (node (node (node (lf 221195) (lf 108861046964236) (lf 221195) (lf 221195)) (lf 11585104751533025091634) (lf 135255434215622) (lf 1135014319085289502)) (node (node (lf 102815008792731) (lf 107763145932836) (lf 102815008792731) (lf 102815008792731)) (lf 17114325179) (lf 974935) (lf 1144024264971190283)) (node (lf 6641602578041397330052) (lf 6375989263) (lf 3375385) (lf 9371846796239801221150)) (node (lf 3288703017) (lf 16846135515) (lf 3490145) (lf 9371981927318366765128)))) (node (node (node (node (lf 873787397950718084) (lf 16577052686) (lf 873787397950718084) (lf 873787397950718084)) (lf 9002857885867424759972) (lf 1008927827197329564) (lf 3539321)) (node (node (lf 1812111379) (lf 9529851918) (lf 1812111379) (lf 1812111379)) (lf 68723839311925) (lf 16980418733) (lf 1116999921515298860)) (node (node (lf 10478164998020038606860) (lf 12617367612) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1728707) (lf 1144052860663316666) (lf 1144037463741677664)) (node (lf 57727112224777) (lf 14832804051) (lf 3522869) (lf 7084387488397454164012))) (node (node (node (lf 13221666949) (lf 81372987424776) (lf 13221666949) (lf 13221666949)) (lf 1564823) (lf 9371954918370892693662) (lf 878304192119652376)) (node (node (lf 117110136348821) (lf 107762072190996) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021021) (lf 2056419) (lf 1026927929504596020)) (node (node (lf 122606218076303) (lf 882808885621522480) (lf 122606218076303) (lf 122606218076303)) (lf 7896134315035445444742) (lf 70927023726655) (lf 7084324427007554584600)) (node (lf 12483657890) (lf 9076798001593970114710) (lf 3178821) (lf 9150620983040286703660))) (node (node (node (lf 4899151881) (lf 891787499989942280) (lf 4899151881) (lf 4899151881)) (lf 8120639513) (lf 13134604255219359170596) (lf 1026927927893983260)) (node (node (lf 10330428896601853558792) (lf 90170288537626) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362592287) (lf 16712114405) (lf 1026927930309902400)) (node (lf 55528894341157) (lf 876621) (lf 3318163) (lf 7084387479601361141788)) (node (lf 12684992653) (lf 16711950489) (lf 3424599) (lf 9371954901322555981888))) (node (node (node (lf 94568470126724) (lf 9396142092) (lf 94568470126724) (lf 94568470126724)) (lf 16845873339) (lf 1108012517094375590) (lf 878300894658461736)) (node (node (lf 120409073901723) (lf 11006705700) (lf 120409073901723) (lf 120409073901723)) (lf 1581121) (lf 2023639) (lf 1008922877850550356)) (node (lf 8412526040113556504708) (lf 1695887) (lf 3522841) (lf 8264916056523206393896)) (node (lf 483379) (lf 14698569883) (lf 3309929) (lf 9298276029010826690656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1112466082901360648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1482805) (lf 53332555767837) (lf 3309935)) (node (node (lf 1171471) (lf 882782497342357516) (lf 1171471) (lf 1171471)) (lf 1548349) (lf 66527500754985) (lf 1026927928699289640)) (node (node (lf 1286173) (lf 13288128560) (lf 1286173) (lf 1286173)) (lf 11806492703664705568816) (lf 136905708437688) (lf 1144030866671910996)) (node (lf 6912598055) (lf 1843401) (lf 3490079) (lf 8412616109902717845544))) (node (node (node (lf 2483200005) (lf 2023472) (lf 2483200005) (lf 2483200005)) (lf 466967) (lf 53332690001951) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 122055320911886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810909) (lf 1007733) (lf 900827139535339566)) (node (node (lf 103914386137229) (lf 13154238532) (lf 103914386137229) (lf 103914386137229)) (lf 97926681079912863791333380) (lf 14020102025499227422780) (lf 1117019164512288870)) (node (lf 92919941079177) (lf 16443416773) (lf 3522871) (lf 9150449846254446313516))) (node (node (node (lf 4764852231) (lf 90169080578056) (lf 4764852231) (lf 4764852231)) (lf 9076653869361316282518) (lf 1843421) (lf 1026927927625547800)) (node (node (lf 2080579607) (lf 9933160468) (lf 2080579607) (lf 2080579607)) (lf 103915996946589) (lf 2007157) (lf 878307492936286266)) (node (node (lf 999903581552459918) (lf 122054381469790) (lf 999903581552459918) (lf 999903581552459918)) (lf 40136939708425) (lf 70927023841401) (lf 7822284261949826400280)) (node (lf 33538393350157) (lf 16711950551) (lf 3342661) (lf 9371981913024715604014))) (node (node (node (lf 900803497552822404) (lf 7305577262904345001996) (lf 900803497552822404) (lf 900803497552822404)) (lf 12953526441) (lf 16443547813) (lf 878307491057238046)) (node (node (lf 12416393353) (lf 120956614574106) (lf 12416393353) (lf 12416393353)) (lf 4228243487) (lf 16980549813) (lf 954873085252239432)) (node (lf 125906229436579) (lf 14631420098) (lf 3178765) (lf 9298023790048298139676)) (node (lf 104465350049934) (lf 1117015867118911640) (lf 3277149) (lf 9371900862525073948744)))) (node (node (node (node (lf 1597573) (lf 9127780360) (lf 1597573) (lf 1597573)) (lf 93091568025198314593337364) (lf 105180088500219139439820828) (lf 3539315)) (node (node (lf 113261375774854) (lf 846753702739410956) (lf 113261375774854) (lf 113261375774854)) (lf 68723839311931) (lf 57731139051561) (lf 1144021519011135528)) (node (node (lf 51129237069837) (lf 901168) (lf 51129237069837) (lf 51129237069837)) (lf 12953567420) (lf 8389615675) (lf 1117010368419266646)) (node (lf 11745419399) (lf 14698602707) (lf 3457321) (lf 8486529186987256873000))) (node (node (node (lf 10000343173) (lf 16577691740) (lf 10000343173) (lf 10000343173)) (lf 1515699) (lf 140202833862871) (lf 3211649)) (node (node (lf 46732801155093) (lf 891790798524825614) (lf 46732801155093) (lf 46732801155093)) (lf 106115557187757) (lf 2023669) (lf 1116999921649516590)) (node (node (lf 990878240020267148) (lf 122060555403356) (lf 990878240020267148) (lf 990878240020267148)) (lf 954873085387358340) (lf 16980598973) (lf 1144050657881211000)) (node (lf 92919873962120) (lf 9003002017000365523092) (lf 3506491) (lf 9371846803936382615596))) (node (node (node (lf 13355786375) (lf 108860778528776) (lf 13355786375) (lf 13355786375)) (lf 3825639449) (lf 15504007331) (lf 1144021517937393688)) (node (node (lf 10268893319) (lf 846758100785922068) (lf 10268893319) (lf 10268893319)) (lf 9298023808194401697964) (lf 8121131061) (lf 1116999922454822970)) (node (lf 1368227) (lf 1646791) (lf 70927023808577) (lf 7379454319987958022172)) (node (lf 1417381) (lf 15101239497) (lf 3293511) (lf 9298023803242437673012))) (node (node (node (lf 900812294652502148) (lf 9395634188) (lf 900812294652502148) (lf 900812294652502148)) (lf 16711622825) (lf 57731273482279) (lf 1008913529518686238)) (node (node (lf 85232590957989897477251082) (lf 891797395594592282) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 17114341567) (lf 991351) (lf 1035937878545055816)) (node (lf 125905424130181) (lf 6375989319) (lf 3326223) (lf 9371846795140289593372)) (node (lf 3288719401) (lf 6376087579) (lf 3277151) (lf 9150611991234194735176)))) (node (node (node (node (lf 1335443) (lf 1112496869495832588) (lf 1335443) (lf 1335443)) (lf 103915996881045) (lf 123709890928797) (lf 3449251)) (node (node (lf 3288457229) (lf 81373390077966) (lf 3288457229) (lf 3288457229)) (lf 68723570860061) (lf 2072805) (lf 900827139401121836)) (node (node (lf 51131384569877) (lf 120958896275516) (lf 51131384569877) (lf 51131384569877)) (lf 581699) (lf 17114816731) (lf 1035951072684589152)) (node (lf 57727112241161) (lf 51132995510293) (lf 3424565) (lf 6862999537914772619308))) (node (node (node (lf 11074117765) (lf 2023552) (lf 11074117765) (lf 11074117765)) (lf 2023609) (lf 140202699579551) (lf 878296495538143256)) (node (node (lf 117108525670547) (lf 90169885884436) (lf 117108525670547) (lf 117108525670547)) (lf 103916399665309) (lf 2007219) (lf 900827139937992756)) (node (node (lf 52228882915343) (lf 1048680) (lf 52228882915343) (lf 52228882915343)) (lf 56630687899719) (lf 1139548161054572732) (lf 7379400274593406222360)) (node (lf 12550791341) (lf 12618104422856248573974) (lf 3440961) (lf 9371954890327439704108))) (node (node (node (lf 13356032135) (lf 9127706632) (lf 13356032135) (lf 13356032135)) (lf 8120705081) (lf 57731139264549) (lf 878307490923020316)) (node (node (lf 14429708439) (lf 990873288862040084) (lf 14429708439) (lf 14429708439)) (lf 9298023808193998979228) (lf 7852564533) (lf 954870336271843392)) (node (lf 29140078370853) (lf 13490495625) (lf 70926889394241) (lf 6862999529118679597084)) (node (lf 103915460010125) (lf 16711852185) (lf 3539285) (lf 9371846814931498893376))) (node (node (node (lf 1155085) (lf 120955675049996) (lf 1155085) (lf 1155085)) (lf 94905178124558541550665754) (lf 135255434215590) (lf 1144021518340046878)) (node (node (lf 120407194837147) (lf 108862657576996) (lf 120407194837147) (lf 120407194837147)) (lf 12819226783) (lf 2040055) (lf 1144024264971190339)) (node (lf 8412526040113757855906) (lf 7449731087) (lf 3408153) (lf 6641602578033813061672)) (node (lf 4362477613) (lf 14832853147) (lf 3514795) (lf 9372062992111659581512)))) (node (node (node (node (lf 4630585349) (lf 12013748250) (lf 4630585349) (lf 4630585349)) (lf 9002857885867424759956) (lf 1135030266232520860) (lf 3187075)) (node (node (lf 10134659219) (lf 103363622961166) (lf 10134659219) (lf 10134659219)) (lf 35738221912093) (lf 16913301676) (lf 1135014320024813612)) (node (node (lf 103914386186389) (lf 12617515068) (lf 103914386186389) (lf 103914386186389)) (lf 1859779) (lf 2072701) (lf 1035953271707844708)) (node (lf 57727649128457) (lf 14295916741) (lf 3359031) (lf 9297996777246626889772))) (node (node (node (lf 13221798021) (lf 7231790284410349322248) (lf 13221798021) (lf 13221798021)) (lf 2023615) (lf 1843297) (lf 878307490654584856)) (node (node (lf 6641530511650192507012) (lf 108861583835156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557138605) (lf 2056403) (lf 1035935128759353396)) (node (node (lf 122608365592719) (lf 999920069864292400) (lf 122608365592719) (lf 122608365592719)) (lf 8486430125394151096454) (lf 140204511772894) (lf 8264916047727113371672)) (node (lf 12483674274) (lf 15101255893) (lf 3195205) (lf 9298276000423524368428))) (node (node (node (lf 4899282953) (lf 5682236762817187397644) (lf 4899282953) (lf 4899282953)) (lf 12953526453) (lf 15369789637) (lf 1116999920441557020)) (node (node (lf 1261038683667218440) (lf 10335158298) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 8523358271) (lf 16712114389) (lf 1035935129564659776)) (node (lf 88255274378863047984037892) (lf 99740291233317385855844362) (lf 3326211) (lf 9297996768450533867548)) (node (lf 1433647) (lf 16711753881) (lf 3490135) (lf 9371981922920320254016))) (node (node (node (lf 10470137988) (lf 9396289548) (lf 10470137988) (lf 10470137988)) (lf 138001394393243) (lf 66527500755045) (lf 878307491728326696)) (node (node (lf 837756402579759250) (lf 11006754852) (lf 837756402579759250) (lf 837756402579759250)) (lf 70922862567473) (lf 13872528070710259515496) (lf 1026937276360065108)) (node (lf 8412526040113757855876) (lf 14966972615) (lf 3162395) (lf 8412490009113151242280)) (node (lf 1482931) (lf 16846119067) (lf 3162479) (lf 9372063005305799114848))))) (node (node (node (node (node (lf 1106053) (lf 1112470480947937288) (lf 1106053) (lf 1106053)) (lf 33538930286613) (lf 68725987057693) (lf 3482023)) (node (node (lf 3154370575) (lf 990868890009862156) (lf 3154370575) (lf 3154370575)) (lf 35738222026805) (lf 57731273269289) (lf 1035935127954047016)) (node (node (lf 15944730714125) (lf 14764703792) (lf 15944730714125) (lf 15944730714125)) (lf 11806492703664571351088) (lf 2056315) (lf 1008923977362178134)) (node (lf 11745435815) (lf 15034073288) (lf 3227941) (lf 8486403086197690269736))) (node (node (node (lf 4630683653) (lf 16577429564) (lf 4630683653) (lf 4630683653)) (lf 516119) (lf 105785658228184424664186958) (lf 3539325)) (node (node (lf 1220629) (lf 9530310670) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 958547) (lf 954870335063883822)) (node (node (lf 121506572181645) (lf 13154385988) (lf 121506572181645) (lf 121506572181645)) (lf 97926681115941660810297348) (lf 14020088513050675216444) (lf 1135033563021803622)) (node (lf 101716168319113) (lf 14295802005) (lf 3359035) (lf 9298023798844391161900))) (node (node (node (lf 9597689991) (lf 9127198728) (lf 9597689991) (lf 9597689991)) (lf 1515577) (lf 6913040483) (lf 1035935126880305176)) (node (node (lf 5838675991) (lf 8117306064141126238228) (lf 5838675991) (lf 5838675991)) (lf 139100905971885) (lf 8389599349) (lf 900827140340645946)) (node (lf 11208532131) (lf 57729259986953) (lf 70927023841377) (lf 9371846792941266337816)) (node (lf 33538124849165) (lf 15101255833) (lf 3162439) (lf 7084387492795500675124))) (node (node (node (lf 900812293645844612) (lf 666609717644263436) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953526425) (lf 15369543845) (lf 900827138461597726)) (node (node (lf 828746454143238280) (lf 10335617050) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953575611) (lf 16443547861) (lf 963880284506996808)) (node (lf 99517413531813) (lf 6241755205) (lf 3244301) (lf 9371810766343270563868)) (node (lf 26941189365801) (lf 1794139) (lf 3342685) (lf 9371909869724328706120)))) (node (node (node (node (lf 1204359) (lf 16577003528) (lf 1204359) (lf 1204359)) (lf 93091568007182266614972436) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 113261375897743) (lf 882782501369053196) (lf 113261375897743) (lf 113261375897743)) (lf 33539064504365) (lf 66527500509225) (lf 878297596391964716)) (node (node (lf 51131384569883) (lf 1048624) (lf 51131384569883) (lf 51131384569883)) (lf 12953567416) (lf 17114833147) (lf 1135024766928781398)) (node (lf 15503581351) (lf 14430134419) (lf 3522857) (lf 9150611973642008690728))) (node (node (node (lf 11074084997) (lf 1466472) (lf 11074084997) (lf 11074084997)) (lf 1564857) (lf 123710025162911) (lf 878287699444989976)) (node (node (lf 46732801187861) (lf 84672327663636) (lf 46732801187861) (lf 46732801187861)) (lf 106115557187741) (lf 2056437) (lf 1135014320159031342)) (node (node (lf 990895282651873428) (lf 14764802140) (lf 990895282651873428) (lf 990895282651873428)) (lf 1026930679425286276) (lf 16980549853) (lf 1144052856904466556)) (node (lf 101166412513416) (lf 1761367) (lf 3277117) (lf 9150539918246993887276))) (node (node (node (lf 10134610055) (lf 120955406614536) (lf 10134610055) (lf 10134610055)) (lf 8120639541) (lf 1035953273856082082) (lf 878294296783290396)) (node (node (lf 10671546515) (lf 7305793440084505690132) (lf 10671546515) (lf 10671546515)) (lf 9298023808194401697948) (lf 8389566565) (lf 1135014320964337722)) (node (lf 1859747) (lf 13490512009) (lf 70927023611969) (lf 6420241642551826022428)) (node (lf 12684992653) (lf 16711950549) (lf 3195211) (lf 9371846808334429126708))) (node (node (node (lf 106507) (lf 103363488743436) (lf 106507) (lf 106507)) (lf 16711622809) (lf 61029942616135) (lf 1026927928028200990)) (node (node (lf 85232590957988797898440714) (lf 11006246948) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12819325103) (lf 1040503) (lf 1117002671837872200)) (node (lf 125906229502117) (lf 7449731143) (lf 3227925) (lf 8486529180390187106332)) (node (lf 4362477615) (lf 14967087323) (lf 3318163) (lf 9371972920119112007752)))) (node (node (node (node (lf 1597587) (lf 135799082319884) (lf 1597587) (lf 1597587)) (lf 134702859460757) (lf 139103053717661) (lf 3473785)) (node (node (lf 3288457225) (lf 84671925010446) (lf 3288457225) (lf 3288457225)) (lf 35738221977645) (lf 1876141) (lf 1026927928967725100)) (node (node (lf 51131384569869) (lf 122058407919676) (lf 51131384569869) (lf 51131384569869)) (lf 1614019) (lf 17114816699) (lf 1117015865977405536)) (node (lf 26940786647049) (lf 12544308438262509879316) (lf 3473717) (lf 7084360466799689891884))) (node (node (node (lf 13221601413) (lf 76974940848136) (lf 13221601413) (lf 13221601413)) (lf 1466535) (lf 9371954918371161194702) (lf 878297595049787416)) (node (node (lf 99516339658901) (lf 9932505108) (lf 99516339658901) (lf 99516339658901)) (lf 139100906021045) (lf 2023651) (lf 954870335466537012)) (node (node (lf 10551960982613777367054) (lf 882795691481890852) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 98531217785703672605851654) (lf 2089087) (lf 6346436649659320827928)) (node (lf 11678351522) (lf 14967038151) (lf 3522881) (lf 9150611975841031946284))) (node (node (node (lf 1122313) (lf 9127854088) (lf 1122313) (lf 1122313)) (lf 3825541145) (lf 55531981545509) (lf 954870333855924252)) (node (node (lf 10330428896601853558792) (lf 999880488116797460) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362592315) (lf 7852433461) (lf 963877535526600768)) (node (lf 55528357437477) (lf 13490495625) (lf 70926620958785) (lf 7084360458003596869660)) (node (lf 12684992677) (lf 16711950537) (lf 3359063) (lf 9150593972437638709312))) (node (node (node (lf 3020136461) (lf 122055186694156) (lf 3020136461) (lf 3020136461)) (lf 12819341499) (lf 1108012517094375590) (lf 878296496611885096)) (node (node (lf 120409073885339) (lf 120957285662756) (lf 120409073885339) (lf 120409073885339)) (lf 17114325167) (lf 2089207) (lf 1144024269602144328)) (node (lf 8412490009117514285188) (lf 1695943) (lf 3424537) (lf 7084324435803647606824)) (node (lf 4362477609) (lf 16846151899) (lf 3539301) (lf 9372081006510169096264)))) (node (node (node (node (lf 1409392645) (lf 16577151002) (lf 1409392645) (lf 1409392645)) (lf 9002839869819446395028) (lf 1135028616763703452) (lf 3219847)) (node (node (lf 10403094675) (lf 107761669537806) (lf 10403094675) (lf 10403094675)) (lf 68723839311917) (lf 13503516619794991923246) (lf 1144021519279570988)) (node (node (lf 103914386186381) (lf 108864805060676) (lf 103914386186381) (lf 103914386186381)) (lf 1613893) (lf 70926889361469) (lf 1117018065000661092)) (node (lf 89464347826477860678582308) (lf 14832804037) (lf 3408183) (lf 7379562415175108132908))) (node (node (node (lf 1105927) (lf 7305577260705321746440) (lf 1105927) (lf 1105927)) (lf 1368215) (lf 70925010329693) (lf 900827138058944536)) (node (node (lf 7822122132367603810436) (lf 120956211920916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115557138589) (lf 1859795) (lf 1116999922052169780)) (node (node (lf 855771350710796430) (lf 120953661784112) (lf 855771350710796430) (lf 855771350710796430)) (lf 8486466157489704943750) (lf 140204511772862) (lf 9150359763266782461976)) (node (lf 1417261) (lf 16711868629) (lf 3227973) (lf 9372062976718496792620))) (node (node (node (lf 40134926082057) (lf 78074720927756) (lf 40134926082057) (lf 40134926082057)) (lf 12416622761) (lf 15369789605) (lf 1135014318951071772)) (node (node (lf 10268893321) (lf 103364428267546) (lf 10268893321) (lf 10268893321)) (lf 4228341807) (lf 16712114357) (lf 1116999922857476160)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 3514795) (lf 7379562406379015110684)) (node (lf 61026184060943) (lf 1008923978503880856) (lf 3539287) (lf 9298276011418640646208))) (node (node (node (lf 11543879812) (lf 6936714439023520940044) (lf 11543879812) (lf 11543879812)) (lf 12819325083) (lf 57731273498697) (lf 900827139132686376)) (node (node (lf 981871590655615122) (lf 11006902308) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806208975238779568176) (lf 13872528070710259515448) (lf 1035944475614822484)) (node (lf 1368103) (lf 13893165199) (lf 3244315) (lf 9150359772062875484200)) (node (lf 1532083) (lf 9224371956933029675162) (lf 3244399) (lf 9372081019704308629600))))))
set_option maxRecDepth 524288 in
private def p15855 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fa4f9c9b9064927c6274822093df053c23449ed82e605dc232821c8bd70fc41b2435d86ba17aa4f5c31706c9082e1b7820a93d3119c4f0459f8b3e08721f9c3f307ea276a20dc46508be106a4f1c3fb0985274e297852b07e2278c261441b87e2107420d852b073526de015895e929f0d9c4a7498986fe02324c1c34312e31164192494f872a0c8a312c25f09d60872198c03d08ce0cc2311c44b08e9187e1ce83a50985082e22c8343064a11bc2dd85c70415187617789da8c2b138c29a460f871602920a9c09b021203aa087c519021d034e06780d300350016058815300091836089801f00dd0ca61ca832881df0fac04d80ee8c1711bc105449f8416127c250c4a10b9917f61bf8053012117ee1bf8053011517d602683190bdd16e618985fa8acb007c2b24145899a05122bcc4f3136d1406083857886fb0df44b8447189e211c2191c31306450c9e189832686530c4c194432586260c921d8c4f3076113fe279894e876713b427f433789da1402107c4f3076503be03980ee81db01cc076420b862a0cda075c07301d502260fc820a80f307e4107407180e20222037c06f00f116c61c089d28b1f16e42c7457b8b7215ea2aec6150ab900162d880048b0316c42c0456d8b6215b21aec61f06b917762fa85dc8ba717d42e945838bea160a2f4c6250c15173e31286228b5318942d445cb8c1e172a2d1c61d0bf9168630e85e889571834255435d8b9e0d72115c5a3045515762d0822a800b1574002497380620cba0c4c4f9031115c627b857092d313e44c1496789f226224adc4f712e5252e27c8966867f0c6419f433986320ce229ec4f70a7914fe27b853e8a8713dc2a140a58406029210ec1fd0439252627c894a88f713e423d447389f211ca4a3c4d5128d130627c894888eb13e423a447989f211e219dc3190675113e18e844e86570c5c1954331862e0cc2197c317065d0eee27d83ba897312e4260460586f62712301c1cd0899180618b89688bdb180430185ec8acb01bc083809b0aca01e21f8c3f307e117be0178149003512862f7860486af14e4250432d80620c5c1cf83570659167e01c817680970124025824480db00ac03e406b80d6001c036417d845612ac4ad859e82eb05f4005817487e30fc426145a5845616e42d249e7862e0cb24e9c3f90276274a4f2c86f122a043446f49e386360d924f0c317007a0cba0b6c1ff02d9277e36c86e30a961b7a2f2c5e50c0617024e9c9d301fd0a0e0f18244821f07fc17882828217042c08b810f10d1042e43a810b11c927761e4843693b707fc14149d9874610624ebc1490375182e30584aa93ab040c4e9c00f011516162fa8584938704ec4e1460986820e1a2b7c60f0add15f62be861d0b75176e30a85da8ba318242e849d1802e0d924e7c0350396020a4e6c31d0985272e023808c93930d64033440f887e103a4e3c04712a116be30185ae8ad716c42b545e38c3e178a4e2c0470115270e04f83f901fd130611b84c108e917ee2fd83248b87156c2e1443b8406080400d443988760d8421c498589ee0bcc4c2454189ee15024e0c1fd016e098410e49bf90da043448349bd85da0c3a13ac1fb01d209d209fc233045e04fa282c4f504da14124ddc23b061d16f630f85bc8acb03ac4a98564937315ac2d885c48b6f16dc2dc86268c53038c03245958c2a16522d3c0ad041911de31485a68313062423b49b781920e241d9498f931e08324dac4f50a09260627a898093670d641c3439b8736130a0a2c4ed049e05124d8c4f504da26024d7c2ed0611269e27684cb129e14042ebc9a70bad26b616c82fe8b37139410f45618ac2166a106c1f9041926ae31285d09353017430349a78c521842303c25909da269a2c6c6070b1908860fe8220934f068c28089a58b1a181c30b49a383fa097410e49a184b213b40fc84cd02aa0516280820b0b26184a0a0c141047605124cfc87310f20d0c438499d91ce23841a188e293370424434499989ca14d24cbc5610b6d15de2bb80dc932b029c06c499380b203724c8c4f509be098c282498f93160362304c6250ae9158e2b18609095526364bb85729317164c2ba4989889611da4c3c487066a216a2c9c6250b25261628b85408b3b158c2ce822a8bf318a42fc483d80be210441e8343107d255e11589570ae5260e0c784788aef15dc30a85b493031364282497f89d2087a2bcc10d117d157e2af857892fb07fc27b85170985086e0fe821a843f07f410f497b81c601a216fc2df12f31434139c1fb04e525de31485d68ae3143c29f444d829206da188c6030ae108660fe8218831713e40c5844d08e90c36188822f061925d63d0854d0f6925ce176854092e30edc19d45fb8b8612442adc55b0bf525be0ec896d806a01fa2dfc60f0b7d25ae11c8308876b13cc1da4969806e0cba19ec319067906c601b807e835b06b411881b092cf063c2258474885f10bc0a149658ad2180c2f2496389c2130a2c4c5c30bde16224b0c00b12bf074c03f495d84d606aa4adc6250c15171e30e85c692b308ac2c889578c5216724aac2f90a1e25324a9c61d0af9161e2b3860f0b0d25461bd808c844b089411383008be717d42f9494f87120ec24a6c4f7086215020b6c2f30a2e0a0a0b1c16302da006a4a5c18f08f525260c48474928f09240fc815b052e082a27ec4ed09f9) (q (ReplayFast.packedGroup 6 0x16062c085f0958f00c41aa85208d2f1a440ac869682bf0444104815f00dd2b1625b846895871164545416192e211640b04ac186b22ae255fc97f05992af6065814286a301341a84621809a0d3c3104a1194222a7255dc4d90a692ab61b48023022e2ab4518457b8af60362518c51f081d14ce299849c87db0dd41f68135146129ae1ac8a6a953f0d643ce474d83fe08040de47358e9a016439a4a43869a0cf2514c259148526e61b4860d1372009a208ca2908210e8654f810287370e841cd4ab9805a14824ecc44513b12ade1a18a8a956b038c1d183e4889f113c5148152889f0fac1ca8109081904960c381aa80f700cc09281cf00f5052e0a5844e8143028400d421982ce097c162821892e300a44b84ab3834e06941224ab1823a0402555c0cb048929760a48a5c813b006c04e828281f3033c07c4a5d8392297210ac1c9042927561bf8aaa81630e0409d89d48007000c0584a71839e29c207cc2f101f2050a557c11f028514062808aaf02262392557c501115d27fe0b889fe886710cc19f4aad92ca01ba555c4f909f6014c19f4aa99552045c08988b89553245408888be929f253c2be8152954f253c4dc860c954b24bc08988c09547010c3054569840607fc08042a980de15a41544aa182922a7254fc3fd13c52a760dd861d036d2a6e0bd87cb856e127210ac039042a1f2a547c00d003205ca542c4af097611a2541c2cd01e60b524f7c1bb145627ba1abc37106ad0576014815c85bb152416e4a7789ae2a122b2c3ed0ac91fae12687ea841700a41054a19899e2a0a3b0c4c90ec1260e12e8a18865300a44c14027804e0ca20a2c1f9028929660e88a8e947f0bac51f49c1899a296215bc2b71381286e1278a1a8c1b0dac30640ef821203ba15fc2bf14ed1fb627287ec9533136c282459f8b3e05d2305c3430c152a5e17481e4952b09741874a9383ba180a4bdc43f1461112e22584c086a30d444bd4a5d807229724b9c35512e52a462228a32951f09dc0dc4a8d83b601fa545c46f0b7118861bb833a8ac7158c3108522939b0c6c4e64a8982420fd41bd807d001a0d92300c3530c01043e07d810e82bb05741924a87806e0e7c4f34a35868e182a290c0470c0a28d44e340fd813e03f216ec5090a420b724f2c50d0a45042e08589e4949310945244a85815e10143a240b989d602e45014a838546056c0444a81874608722bbc0c504a615dc3f84a7f87aa02f253ec181033d16de269820c8a4316dc2904a4789ca086a2c3c4cd148d129e17b854282bf161c0af43b1894e0ec253dc25f09d205ac10f4a7984c608722d7c26309be086a2b4c5af0ad129de27580bb134528d617a8a348c5300b43144a75831e07922f6c4a30bda109a2b6c56d0be129ce160830c8ab30bf428f8558842300bc10881a702e5288e08e8a2294e3047c0404083806a020a0eac03503aa01fa041c1d501050df618c837c94df098410c4a6d838e01ba535c0e300d529a6008818b0679299e1bb834f14cb013419e4a63889611ca526c37714992986015807e94bf097c10c4a5d842a05ca52ac1d714a9296e232845f0985296612780788b4b07ec17085a494af09e40dc49d187fa09f44e84a2b839a275a3cec4430f3928561ac802b06ee28545154a558292294e13c81ba94a30ddc2228a4c949f256450b4a4d869a0e1a525c3ef06c91e2612687889493032427f4a47849e0eca522c61b066d290e0cf89a5066d1f2e0a4817a8ec3122419b474587120e5a3a0c59700f11cce3b08733015602a43e547338e661d04057874482fb111c0be4a4180a60dfc19d4a3f84ce0c2a4e8c9d102011e761bc83868ec31ccc3ab80ad0ec11e6e21882f90a851e66276825b018a15723cac7950f4e1e64143879c8f2b1e543cd82910f2d1e56146829b0f2926ae21289aa91db22b409a88ec8bdf0d8c2f74589864a05862c48160947b15842554a3b801606ea51cc03901790df6029837c946f16f44a749cb805627161bd8047139627141ac8a3580ca019c0c380de94670dec1c34a318a7210a20a9c3eb02a528be0e981b0945b17942084a2b869e0e1a514c5810bcd0c8e19185e50819289e0e78080944b11141c34a23813e09e40804a21932205ca27ec4c909f911d60c784748c0f017c2478606943f031c12680d90ae615d44bb85930762129c10645118a220d9250ec007002205ea50dc4cd066d286615f830a9313014c4c44a1789a2094c14d85a6942b013419d83c700c9284e17b85709383139428989db045e0bbc301821a85bb152416e83008fe30b6c18047ed859227023f5c0c50f1302b406c47858fd61e243c3847d0f091fae3f6848b090a1faa3f6c7f109021fb22e6c50f0a81103e1f4840e8ab711bc248c4910ab61732508c5130375165e2c68596941f00cc0938082941b003c0344a0989d22822505c51313b505762c4815c87ef0fdc1b24a0982de086a4e2c9c505ea272a503c04d06320d441be4a0581ca0a0a2f0c5a10bc10bce28b82f30a7d253e013894e88c70ff41fd845d88ba118c261457f8b9615fa06fc0e501be0912501c261043927ce4f9806e940305240e681768507078414149ff82ca006a4fec22f0285182e1b7860a93570e241d88397135617622c5c59d0b16068a4bdc02d12f527ee0a7844e93f306dc0dd818713ef0bbc0f24565826a15924fac0bd09d6) (ReplayFast.packedGroup 6 0xd4c4f440d1837e12740ba81c3037e0714068812911ee08040f488b50386208404c8095108a2b0444c421584f206ec0a789e283d3080429688210a62273428e81e9000209e40dd814f09860fec04a889906f60d920f4c3eb02260dac04c8095108a22644b9860511e604cc1ca841102a505d60df81c3038a03440948075089a052410a8a2b14aa1404177800104ee04b40f48a1d02ea05ec0c3802f056e0ac450989b103ca0dec0fa80991592022c3b18767109620ec42b81330a96113a15bc18705aa09940d741e9837e070c0e280d1025229543e58a2a825323c424e8149025205ec0178099109104a6515851313310346100849d0a6614ac29788f1104e27340a48a2b142209fc04c8849005e03440bd400191ce00040df812910d206c40f488e08253000446e881f103a02640e180951086236c094889683d3237400081bf14c225b403f884311b6001c04b889712a20dec0f488e91296124452188e284ef28ac0a48467007a2a6a000c001112e237404b809515b2210a0b0c37303be14e4251400188762384473837b00020d041a4899d1482210c0298605140e0ee40aecaa5028504a601789c4800304a421d88e111ce237440f881d03d221a4011836904ee07340e888db11be066422c897102c2057404c85bb0412000442185c7115e2ae4471860b11d109de09488dd093a23a413b8a2b02920adc0bd8099005e210a13bc43b11c20da4011812911ce237446d819908b216e43be846b08de29940d641e983a6258424e8081037620bc13b8a10825310ec47088e711ba07a41a08a7910d22aac44b837b12de236c542819900522ac40d681d312c201fc0408a450cee06ec019810502520d9415782bb115e23941f387770f020d9c1ca88eb0aaa0c8a558c35903d12aae53c886915ea26dc4214a7991ba07a404c8359108507a6228843b11c2239c46e8aab11b60664558886906d207a404a809902ba225c4218001138e23a44a58a7914cb299c47141e988762384558886911ba239c1a4899d108601341bb8a6514a218a44a5844b092e04b428081e8956310ec47088e715620d244ce8a1510852ac655588dd11ce236c0cc849714c206b43bc4aab91ba2ac4421809915552ac646e881f103a00bc2908897012a2aae4b78868887723745178869103e2aac21d8ab0955728bc4348aab11b92be611781e495ef074c0db4af5812e237256cc9b710d12ac604c88429557025444b4a7986d2082a04ec039013917a626583890bd1262e17a8aaa8953134c14d8088894b03c44c58788872f1294254839681af017c06b4a2989be29e2131c4df04c6087a505c4c9066d036e06380da931b031c1c480ad041e263406d474189aa05643a081a0905f0aec505452389a208342cc85610ba6189c1cb84a90a45208e0948a26846f120456c41ff845a12d44da84b9104608dc0ff8ab1145608040d58497105e1e141ac8a2895e711bc1a387869453204404c880a93ff1514371474f869a0cf23a5c4990a8a1b822a0c359144912f6241871e886b10d417c80d50a8212f41dd42e585ca03142ce474990c20e5443a41e98e9e1d240f4874a8e9f07b40f9874e82e30c6c18b841d075905960b8816509d207f44ff8a2915e3146c4e64aef861e08e40d54aed84c20c345758a59061d2bae174830e95d3096424783369353123c4d44ae793ce11a24cdc501133621d20a3c02f028d266e4cd8860959301d427ecac9120d110622084fc959321d404c884e93c72b2413e89e294530d8c00d49a585d60c3a0a3c1a5028d17ce4858095114d09d61708274888318642f984408cb7196c00d4801934a09640c081a08f1b079c3c6479188f61e123c7c2eb0285051e0a381768f1b060451447858f0a1e3423f848d09121e423c6c78d0906121c3c7478d8f1a123c4004ae58816101c37d4a8786320dfc54385fa95c70da41924ae187ea2b72294c1670a5117c602685f095bf061c0f244bb897e12ec1ff4add86320ddc1b24adb891a2b660ac88fa95af0d4c3ce4a81830207b402e81a28a53097c52345258a4a1294294430784c62a02181c1fd04be0912111c30704460c0a3e3c2a305261f1a3e4c289053e0a5c3e44ad583a629121a5c031069601340344197832e067447d444f86ce113a3ecc54d0fb12a8e1488aa28fe3094c3f84ad384d226d2078c4d701e110ee21d8ac6804f0d9c01345ed86e217b255cc34f15712b461a6837c959f074c03f83650016043c0dd4a87821e0d921d3ca11093900ee01d83a693af0d4c54341c98392275a566c2af0375250617b853e91db23b44a0400f8012003c0334a9d85de06ea3ecc5450a961f621d3c353074e279a13ec3fd04f9291603f800b153924ee0158a8c813b052404e4937818a1694522460f8112165c0d040f1849a02b403c40cf819e07140e18938819f24ec0e38936819b032c066808a816b033c07880b50c1d2a9604682f501150e3e552887881a300bc0bb825f1566012c05040a5871e0344052433d80a60dfc19e4acb83a2080610081ff0375073e0e781b0956308040ff81d3037502c61fc80b08877011c21d475b8eca0a443ad4aa389a627922fec10f0bf909f604f827d156114d62898534946b010c51a4491868a1164237819b09222a8a564c09f156129b613c813084431394110443b862e00c421d45f186b218a2010c02114d9))) (q (q (ReplayFast.packedGroup 6 0xfa4214840906b9067e26f87eb0f9d06564c887cf049a07e40ba813305b6067c3f284dd079e0efc28287e90fce10e43c584f3084a07ac3fb829b0aaa1fc42bb89450b6a06542ae41eb849a07ac50f891701521db416587ad02aa07c417f85b50b2a176c1d8808883d70a1414c82870eda1f4c20b8534833f26443e7824d09ae12943c485750b26169c50b82970fee1eb44d8878b093605643f74175818a03243a383cb0fcd03ce1748269061d037613783db13021fa42aa87f681731fd43ea82550b0e1f3c1d986170b1a037413080f30f5a02e41428a090fde05d43fb82a1051a1db43e980b7043207ac3c581510916067c2c2417584c20a1450487ef04aa1fb42948a470eda1e2c0a8828b0916162205cc0f30f5a161c3e780dd04c21fd43ea87e90aae05d43f68529058e1db43c580b914121f943f78405091611020bac0f30f5a1fd42c387cf0766184c2e787d50fd2155c3fb84c7123a0acc16287d30eda101c4f240f381ba1fd42c387cf0766186c4cb87d50fd2155c0ba829f053a1fdc3f6876c81bb03743c587e90faa1d1c3fa83b30c36265c30c855f0aae09540fb8305044e264a06ec7e90faa1d1c3fa85870f9e0ecc30d89970c32157c2ab825f01ba059c3d680f302eb07d411140f384aa0a1414f80f30fee1dcc27280c5132a087206ec5870f9e097c3f487d50e8e1fd41d9861b132e18642af855704aa0374142821b09d60f9206ec301044a0b6406e87c300ae05d21d9c7d50fd2155c12a83b309921fbc26384950fed161e3fa87e90faa155c2c387d50fd2186c4cb87f50b72155c11187f504aa16e430d89970aae0c0416c82d70f861f4c0da81f50f5916e62ab8255052e0a1c3d687d3036a1f0c2c3861b132e16e2079c29f01e61fda2dfc0c7094903ce144829d0fa61db407982f1105d14a616385288b7307bc16c830485bf0b7c3e9458b82ce297a2c4c19f0fa616160da87c283cf079c53e422b89ba2b4a08dc4f3045617741da41198232041c08d457d80be1402290c24d0b6d142e05780ab0c71140626a81590c1d0af606285a4848b097415e8308831f13e40c7824488f30b640c082510b1511261a98a3288770254482441181da240a1d5c03113cd0a9e15482a687230d841c3438d830e262a0ebc1d70a650dce0cc8ac2832311e44b4819112a1041e0838000867313ec27c833886471ff43ff85530fb50c1e057820c85530aa43d385450f490aa62a685490f790a9e3e087a90aa61efa0ecc25d04ca05e2093c1270396217c18c88a1063a226c45388a908e6012c2378699092e1c72093c317113e1144153849d024e229c0eb81d8854f018440d8819056e0c320ecc4591131072e0e982a880c30034030895f10bd018644d81cb06e60c5c44f8061113200a40ec881b10320da402583250b8a15ac037810503ee16241028299113a074415b82d483970c5c44f8061113211644534061854e01840b4889b0396217c00680130132272441c40618552217c03088390132226a030c2a70552217c1b9830708a20c5c44f836900460c942e2856b002e05ac44d804b0d2a1a440378061020a18d451c80a911290c1e0ec82a910be226c02581f70ced0a9e15381d88553003403f42a79032206c151889d11360bf445542a3856e075c24e41d98632228418e88a908e6229c23786dc82db074c24e4127913a22ac191851f1146226c18682fd02da0a8c1528655054e0764093889904122252153c89d054a06fc18b889f10be008c1b4806f0ace16fc15381cd11310a9e18b889f10be0da418c82a711410a8e0b681bf113a22ac44d82fd061a0c8c18b889f0632228415186c5052a074c42f802306d201bc2b385bf039a2264153c329114d0a8e44e88ab11360bf418686b302da06fc191851f11460c5c44f8363063a0c6c13881d310be008c1b482a9020a044420f889507560c1c4be838c82db2274455889b05fa0c34191851f11461a4c02582a705460a4c42f86550d661b140908a0f145205b41c6c9ff0dbd0dce18b889f063222841a188a6864722ac44e889b061a0bf437042b78a5a14c44e64277829a07840db4211847208bc0d741eb816e29ba0f4c5850b59067e0c081eb033d072615c849c8353133c285844909550696286827482eb061c0d440ef836e06e40a7827b0c3d034e077857d004d034613d81c8809706fc10080d1038a070c02580d31456119c2328911105209ec52d89cd02ea0e4404a889f034a026442541a5808e17ba0bac36506f603b604a889e81a708044798821013202544228ac71131012e0688451038a070c0df8369004607cc04c809500ee012c4228899138e23ec47e894b14ce2adc47a404b80460da41008451089a28ac232817504f603b41a0804b068620c44e680d281db008c1b480ed1062206c4ea85b9105611bc41940ed86d2008c19285bb12a629540008a2b04f609c42268201139a034c2dc81a508d603b44508a67107103b61bd836507ce03b409986050bf62132069c1490be6034c42941a5889a08042dc846f0292215445480d3805e084430280d3050505d651588271232212444e802f150e148448d891306822a2a025c45f14561134100847500962124426880f04f60ddc56e8339071a296a025c45f089a11d451582ef08ca0524100802f14ce244c415827b042214844e6804b03ca006c0d2800e8253) (ReplayFast.packedGroup 6 0xa840e585550dd21ad437283db049216dc1e2863f0b321b9c2af80dc84c3041406d831915ca102c086870507ae03fc37288b1068622ca0b3c105093613d41af81fd02cd020e082835f095207f404184f50936059e26f8a2908fa27344e8899a810704140e5855305f6036c15282ff01fe041c21c84bd0e020e540558297010613a438f832107b20892041c26105fe041417d831d063625f4501821f05a2020c0b3822903ee221a25ec317063612d627583ac887310e40e544a9820a072c2aa84a902e212941ed86b9015e1bea254c55305f60a9435f80a9015e0a5c1e88700894b142c35b80a90c8105c61e78170893f0c1437186e10a8e1b6224dc363083a0f3c20f447d84c6020c51444298852277a1ccc3d10c7903fe1b1801702020e6407f42ff85fe154c2a6872e88ab13dc28781ff1399110638280af0d8510e622282a4885310a438d854d0e2d10a62ab854f0e591096341854f0d19105e1c286d288131e6c33944078032250428b81ba87cb022c0f243df80260d7c3cd808a80c3021c030417186c613740b8421b80320034270821a8563006415843cb801a01f2106c20d06190efe32f865d0aa219621d9c065035d0ec613389bc873310c44c24397803206ea1c6c68b0de21c8456d86c086df0dbc1c6871b0a8a1c621c6c54b0aa21cba1b7c72b0e5a151c38b435d863a0c644a441578d2e05540ab86ba8447088c3784305860a1cbc2a78718860b15542a4871a854b0a9439585570e310c06341854f14261a3212dc25b14150bfe39685490e550b7e27a831d06be144c4e98aba85971b7c3a586e2858b0be42b842c383960a942a985490f361cb215cc1cb0dc21b7c2a285510dc61e6c36c42b792220bf448142b185620b0c0dd42a58aa6155438b42978c92154c31e428b8a36296c15140db81b60c5c49140db863a0c6414b80db054a0adc162828b0916122437681890cfd0ade18e831908e61c92145c2a5092a12640ff8297063a0064006835f06320b1424582b909ee143c4e982b7133205ec2398317001a0a2c34c42b983fe072c165854d0a960b1c15c831d063213e423d82b7046225aa165c31d06321ca40c4868c858f0c7418c86dd031219f2162c495063a0c64239871c854b036c14b831d06320a9423981cb0e4a1c9c24785510dda0ae61c28714854b036c14b81cb052a1c9411387270d0e151413289bd0e510a5618e831908e505de18e83190e3a062434240db863a0c64239899109ea07fc14b83170032003435e80db093212544d884d9056e05dc34c868715a6055414a86dc81b7264414b86bd03960c5c006801706321c9c26982a50e52151c38a83db079e0f5c1e2864701821bfc376870b049a02b4467834701b50a9614b8727054a1b74159cad305da12bc29f42a593221af426981cb0492155414d871507b60f3c32386ff0b4e16642af80dd078a1c2a14ec4f70a1e273214cc6df08fa1b6a12fc25f097a1baa12fc47f04bd0a5e18b8319123e11bc4924295852e24e2149c485090e1bba145c07f019f033c444888503822202144c6ef0de2151437b40d781ae1a8a114c2290d150a1e18e83170032003451084db08d1097e23e86ee845b08b425a89b4844f089c39342298cfa154c34442278e4a154c36e42258da61bbc2a986f08447017c325421d84ca2baa0e5c1cb10fa243c0ff800d0132025441a8857138a22aa10dc4e502f1083e1078289051a1a72107c69305261b82106c00d00fe0b0403e420786be1822101c6550d8a0a5437041f5846626ea0f8c75b050e0a6c3ae402182220082051c2030146296a0f5c367145a009a0f3c841068a234a0d4c36f093d067e135838c832b02b4290411584ca26f2050caa90142218408a887481af1abc2a986ac81432aa443740498092028203cc24d09aa056424680790e821664114855f01ad05d617582e9011d03ce265833681b70e2406d85d10731039e26981550112165c0f340df849a02a426982a5131d032e0658ad281bb031c3c440cb89be1f3c26e87e509b21fdc28180cb01ba1f540cf828505221f4c173830a81bb137c3e780cb0e8e093426e87e5015a07e426d87ef09b21fdc0ca829b142e16442cc856112ee174c0d483c50fd2100c2aa85228197137c3e784dd0fca13643fb83db07961fa43f380cb0ee629242ef899701be1f5412482db0536037418040df89ba1f9426f87cf01961dcc26c87f707b61fa420183cb0fce13140ba89ab015e1db452485d90b52164c212843909b61fbc07987c301be286453987ac81bf081c0f589168197140c06589a50fa9032e26e87e501960f2c3f3838909e613643fb83db0fd2100c26f87cf03f2136c3f784c504920a6c06e84a9128e0c1c48e87ad0eda0ae43e9850d0ac6115449a40cb81960f2c3f384d90fee0f6c3f484030a06136c3f784df0f9e131425a84f50b2216642b084770ba6189c53b87450eda029c073805703ea037c0bf81f10f8603cc0c7838d0faa1fcc3c582490536120428041f589be1f3c26c87f705d60bc43ea87d301ba2a8a0f8c4df0f9e13643fb81f10faa0a6c06e852483e328fc14281eb855e0b7a0cfc4df0f9e07e426d87ef0fee13443a380ad049a08342c885990ac225dc2af85d30c4e067c0d483c50fd2100c1cb852683531d1c26883930de61bd43f383df09e60e2406384ff041e1d1421e81a906da)) (q (ReplayFast.packedGroup 6 0x2dc1ee83d707a6192c1e4871913221c0c38786c10846031c056824d09fe15ec2ef40b783ce03c405b86f081e3079c0ff80f30a6e072c2a380f10e260f3c0be83db03ce1aec1eb83cf001a005c06083cf0dfa1914056824d0dd6036c18c83c50e12046c0bb8335131a0d24469411b862e00340098319032601a441e40f18a12072c2a3853709de036c1b1800d06be005c267811b07ba0f5c1e986430792264437d8707086e1ae40608389015a03c446b853911b1046e0e5854701e6046c0ca81e904561bea0f4c1ff01e614dc1e7817d07b60f3c35b800d002607a40a881590d0201940d641e9879e0f1437c800d002e03040f3831d00320c640f4868103121bfc23f833511f6234c0bd84a514e6195a0f4c6b7003200340c9817915b5065637483cf0dc9046e28481cb0a8e03cc27780db0642046c374417d89ea0d8c006801707b6137c4e6851b05ce0aac4c180bf1451046e06d83210726133c0f381ff09ea072c006801707b626441e2863f0d6a030437381f9015a0e24078811b0baa12ac3a284570a3e23ec15188cc823715840ca8285061903c60fc845908a628f407840f38a6e01b406d81cb093e0f3c36a809183ce0f5c36d83210da501b606d81cb05f601b429b8549093e0bfc1eb83cf03ce1bc438183210e4101b6036872f039605f415282fb0e560954048872101be1cac06d83210e061d84308861b12ee1e6c33982f30d9e03cc1de870e81e713b406485a501af072c18e831902fe11ec1138185066a035c1da8421094d0246036817d0e5609540e582a505f61cbc0f4822501e608a42478295044e046c06b831b00260d7c18c879b0ce6024410783350e1e10b410cc3bb0476150a107c319010e22b208dc1cb05f605f4036872f052a089c152872b04aa07a40798229028a089417b89410a861e6c28b8421085a19cc367870f05b607ec19a80c9023505160c18181044e0d7406b40f383960c7418c8189044e03cc0c280d7092e101a079c72b0396089418e83190312089c24180f3041e0514381420f8906132c19b861112ee0f1c38783350af21022079c72b0396089418e83190312089c24184ed0c96051438180f30c360f8c18c842d086a261433982bd0d9d051618e83170636139c4be8469092e1b3c0a8816b041e051436041e982fa072c1c282a482fb079c036872f052a1c9c27889910d8207e412480b70de20f4c38180d90a0a0f241ee84af0e1e192c4a080c70d5e1e2416c818512ad03663608721003200343458179046d02de4c8872101b60064006834106421c0c26e850502f20e32036c1cb0aaa01b405b80d902fa0c144a084af0a0a08620bec0d900da02dc06d83cf03ce0f5c1ae822d078a0bdc4a0879b0a8612bc283851708420f6c282817d034a0b6c12886810dfe190437c81e90d91094619086850e3a191438486cb03d309440c180c7066a07ec08d417d8cfe1b94375863f0dce1b1c37682510306134406384f3071207ec16b817c81b301b405b80db01b207a41e7879b07ae079c116c6f70e460c8438241e98396155406d831d06320c14354843505b21c1c27982191532264428281890e261ae426e871503f2092437d818506421ba41ee8643018e293a06cc06d016e072c2aa80d90d5219b40f4821984321c4c0f3c49703cd08662288683003200344c8829502f21ae411b871483d30b640e5855501b60c7418c8a99132214140c487130d72137438a81f904921bec278818506421ba41ee8643142e03144ac41e795320a1a06cc06d016e0f5c00980db001a05c40f3806707b603620f3c01306be024417d80db15320f3c0d280610d560c8435341a58cde0c84334417180260d7c04882fb0d4a018433340d980260d7c048831901b218dc0b3c05b109a05061a1885281b30bec18c806103de18c433183c500b619ac4068809109a031c1a18478816f072c2a982fb00260d7c32e82ff058619c405b86cd0a2e25040b340b78586072c17d8553003209c4286828d01b20a5c0a08251049208a435f80b7043206ea0a0c1cb054a07ec17d82ff028219c416d801306be05c417b84a7085a1c3406482730b5615740bf83e482e319c417d801306be059e06b809100c10366146850d03f60bec0e58553054a0bfc0a082c30ce20b6c12980c501b2157409bc17f03960c7418c847b044e061406b82f7094e10840f28085026e07a4139414183960c7418c84f109e6089c386847b085a08e42a140d98396154c1618671051a0b6c2d5897881070f7c0a0406d80da04140068017010603644c88a7e81b3020c05382a10396154c18e831b054a0bfc1d483d1077a25f4324870d0d9a094c06380d90ae611dc0d282c30ce1037617c894c810704140e5855305f60d8c0068017083e030c05f8991054a1c0414a840b044e0c641ec83c7044a1c3419a892880db01b406e808281bf0e1411240dd83960a942a98439097a0ef435f83d10e1a192406380de810704140e582a505fe03fc1b1841f0796266a036c2610106059c082817101b60c6411683d701ba0b3c433806d03cd0b3e1a1834910ca01b441f422d845a059c082849b02e20a840e5855505f62b9446588d508fa0b3a130c08302ce041424d81710542072c2aa82fb01b60c64116826111a2232c46a82cf068603741eb847d89ea036c0e5831d06360c144be84db0e26116415188c681bb) (ReplayFast.packedGroup 6 0x1afc073869b055a06f2062c4c704b2123c0648181137a0c34062828504ba003400b863901ce18d415682c10c7603fc05e862f041a0f7c09f80c70c6103262478259098e26f4186825d050a02b43508637066e2684309868f0b260b0429080a90ca102b64de823107be2a5a02fc05f010601e403b81cb0e5a0a2434684c704b2123c05686c301921ac4575830d04ce0a1432683371342184c34f8593058214840548660819301dc0e5808305121a3439684c700f206040658267061e096427682eb05ce19d436883c70e222ba406485a50c35032e34681810c9a03160f68606815b07fc03c825d09d20312034c6070c99017e0ff808300f201dc06d81cb00d21cb4116872305121a340568aeb0d62017c36184eb018b03c4187405f82b2017c060c3d10c99017e244825b00be2002056c7230d1a0064006825d03b22b6c361406980f2020c1868285001a004c4de826700d20c7418c82310f2200640ec825d041a02b434486850cf619fc319825b00b6184c422859302b6148433b80a90582193a056c30d001a005c05d8845015a055c16080ff017a194c222899a8177016402e863e815b00640068013002e21140ab81590582191405e865b015220ea041c07900ee036c04183cf03ce0f5c1168ad3095e110c4ad408380f201dc1b1800d002e081c041820505661c6c06583dd07a6193420c8705018202b420188be810701e413489bd00ee2644361407980ee01b406d831d06361b8c04186b30176079c14a80d90db61b7431e824d00f20c8423f86d509ba25f428286c50cfa0a440c1857c80f301b405d80c50db2036404183630da60f4c20c8078818b02ec0368091879e1b5404880da817701b403b86e306360c6405d80c504321b5a062c06d0572031403686df0396020c35984d3049e154436c8385044a19941e886d5052a089c19a84830af2175c19b40c5839601b403b86e301061acc26986df0aa21b6405d8985070a08941b180170c7a0f7c06286650206035c09380df826a0002062c06d057102ee03681cb0dbe154436c80830d66134c03b86e3084210b421886d70cca032406286c50a1a0a4405d863d01ae089407484ff01bd03a603686df049e17642c985a701bf0f3436a40d780da1b7c12780c50d8a032427681cb01ae177c2ee85a50c32051450d8483058d035e03686df019213b403b86e301b60ed41a180d7126d0316036807705e61b8a05dc06d00ee1b8c0e586df0aa21b6421686d708621994064842101061acc12784ed03f20f4436a84ff134e17642ef85e90b4a0a542368226810701dc03686e303960c7418d89910dbe131c2a886d90176037c4be808308620312041c06d00ee1b8c4c886df098e072c2a886d9017603fc07480830cc903a618d831d00ee01b437180df12fa264436f84c70396154436c80bb0266031206fc06d13221b7c0e585510db2036c27584e90daa1b6c19080de8177072c06f806d01761b5436f81cb00ee1b8c06d831d001a0d0419086db052a13a4573822702a205bc0b584830d2608a43c686a305ee110c2a140bb862e0c6c05d8415096903660f386db01b60f5436a832107ba1b4a03cc6b303ce1b6c06d800d002e18f403c86d50182100c19080ad0da60f2446a86d708b216fa03cc1e70db60c5c18d84dd07a60eb428286d3014e19f402f8078818b005c1b1810300da1994362850d0396154436c8655040609d407485ab0b5a160c08c840b0daa0e6417081fb00ee01b437180c5026e1e62063c0e9010e21740838892816f006428b82ad128206da03bc06d039614dc05b836f00ee151436f80d90396151406382e70d7e00640068017061a0c3c15682af04ca099c34d865d0d1205cc32480bd02aa02a445a40c78396151435f850909de0d8c00c80170d9a0b8c18683970582197408080c70d12099457581bc818f07d4148824b01e61ab40c080c7061e0bac33880e90001031e0fc822f04ce192405485b70b220b94063859c81e7092c14881f905d20d74575872504ce060c32480a90b6e164423b859d04ea031e0638671085e1c3206cc0b700da072c03b85450dbe006412e8aeb037a097417382ab061501de0e580b70a6e0dbc1c280770e0601b437080d9039602dc29b81ff01b60a24190872109d203c44c18aed0cbe13a4381825d001a004c00b864b017e02ac4d18a7b12fe0aac345806902ca088c40340778a6e072c05b81ff00da1b8406c84eb01e20dbc1e6828907a2192c15f865f04ba0d8c006801306120914155869d00fe019428d807700b620144e640f186c608f41738af081b302dc39581cb0a6e0c7418c80f303121c9c1b780d90e060f34144848300da1b8413286c1099a093c0fc800d00260f44078817f076503ce06c8703016e1cac36084cd049e072c29b836f001a004c18c868b079a0a2424783d1077a0cdc11180690e1e185c4c3858d0e4e0d7454086ae81e313bc1e883bd066e192c3878611018e0cd42fc859d0a7611c206cc06d0dc2036408d817c81b303cc39386c1016e1cac34580d9090a03c40aa84970d3903c6360824f099a0cdc309859311f627040788a8e82fb01b4370853703fe0d8c18d826503560c3c186823d05ce0a2a08dc23104720c3a079c0b70e561b0426681cb0a6e0dbc18e831903120d7434586af030207b44d483850de103c603686e1015e29cc32f40b781e2)))) (q (q (ReplayFast.packedGroup 6 0x14ca05ec3ef0702021a004c0091419012613d81ba801b003402440bb801a2b3a04ec00d013902be00685ea815b003452540ab801a1442048c00d07ed02260068162810f00341b2401b801a006a03bc10d000101b62e485bd015901a61ca840c80c300a41b9405f826604ec0a98000803314e41d785ec800715bc00140178c42299c4b9808308960f041a54013869a2902006c0770396006406e805f010e00341eb83cd0e021534382895514260f7c33480610d4d0036043807701b6072c00c800d00260c6403680170a9a01a4377870107a201940b3864880d3006421e805f001a004c1e783db1362065434086fd00ca02ec2468852802f021c0ff801900be005c1e784d901e5005e04381ff00be03c403680190886021c06d805f06c60c740068013002e0c64034819303120314044806507a20f1c37f86e50e0a1be44aa83df130a0cd408188ed0349022618e83190312064c02f831b01ae084406283bb0b9a1c4437b8729066a24aa034c06d010e07fc02f829500d20a7427184e504361a0437e86b715b61b92034c07701b6006411687230dee1a3439483d1099207dc0c18068810f01b400c8385072601dc06d80dd00be021c116895514260f7c0b88321034a0184355408781b600641c280770396017c00680130a9a021c1ed89b100ca02240fb80bb108d021e37783210e3d01de06d801901ba017c03b84e309c21b5436d8321082d01de06e81ff00be0a7403b80190122072c18e800d00260c64165869301561b4c04386dd058e06240f9805d00ce2162055c3850031021e06e806d0db601dc06d801900be0c5c18d801306321b4c19086d508260eb41de83d10c521b5c31e833500b6216a03bc0dd0032024402f84950dbe0a6436d848b058d01b624a805e8033072c06e81070032017c18e835f03fe274a00cc05f001a006424c807e803301b404381cb00be03740ff829d085200644d880ab084a079c05f80af017a01da05fc05f0e2602bc05f4019936200640068499144102fe47781590d720b242d740bd81ba10a41b1835f087e24244ee8386815f07bc0fb83010cf102ae0f3805f1362037400c800d0026264435980d90cfa1b6c0bc863d00c601640ac8844810f017c26c80ab01ba072c21480db09c6004c1af8319010e1b6437d8a13011a1aa409380cb03de10d4483886d072a024c1f088b701c6211a043c1cb00be0374009835f0aae284c04686a3024e021c1628664815703740e5842900be004c1af86df1426023435680e7024e07bc17c886d0b9a024c54f884680db037405781ff00be0d8c18e831b002e072c083806d0db21964055810b0986144c4d881010d0600040fb89be8157196402f800d002e138c26c84e513ea030414280a080db072c06e80af00be003400b80ab00da02fc05e84d909ca046421440bd8a9e037408381ff00be042c14e80bd0cc21c1422080fe817b0c7418d835f03fa28a414e84c313a2266c330406d8396017c1af84e300da042a055c1cb01ba02bc02f8317001a0c6c1af8017022a02ac1d680bd03fa0a740368428815718f432a800d002e02fc36a8405015622fa08ac0dd0caa017c006801709c613944fa87330daa03fe20288be815f037402f800d002e03fc142811509c6136427281cb0852030c06081190caa1b543598405015e22fa08cc00d002e030c2ab8a130e02197435f86ad080a02bc0f788c881830374214805f0db2196437d87170d7209540608593142616cc35481ef135904561af81cb02160f741c3410b81ba017c22a8428820f13d427b842881ff005c1b180ff020215a402f80dd0032072c24c82df036e284c21440ff81ba0d7c08586550cb20e1c1ee865d0aae072a06ec0dd061903ce14e870481e31c0439684e305390376158805e8113036c0f383d70d0a0c8433f407783ee241a02fc0dd001a004c4e4805e80db0f4c1c3405f81e6037402f806d00ee1a2c17681f303da1a743578245092e0d7436087210e4e092c0ac84d50902111c0c1845b0bee15842c7808903420a1402c80f104ce192a079c0dd063a0c6402f806d00ee11cc34582ed0e4e14fc2578ad30e56121442c80590762192a078c9af00ed03a601189f281cf1ab4030867081bb01b408a807681af08cc11f81ae81971aa4030866c8193025c42a40c785de28aa062c25f02ee1bb4244872480db01b402f86e080ef017c03b872e80f3009403c40c189ae0c1a05bc29f0f8d02b60118ae281530ddc521408386aa0eaa02fc51d00bd01e60e3815e80bf01e418680a900322b340e5808300be01e4054836f137a097418680b705a502a603c81cb0106017c1b782ed06c6003400b8a73048a26f418683bf083a083413382ad017a04044cd405f870a020c03c807701b6072c18e831903fe017c132811503122bac187872d05121ca435882eb05ce03c427684c70906061433a86d1015208b427586c3049e24dc06040a984ca1194577405f810601e402f8295018a1a2433f86870906131c27682ed062e0c6c4de81f5061a02b4123826704ba0a1433c86330cf606140fc83370c22184c17285930cc614842d3843101ba029c0548681028612bc32781230759031614a80c50dde1bb42638293052a1bb40c18259066e185c2c689bd015a099c35280bb03da068a062c3b1052a03143928649090e095c00c89bd061a02b412e82850d5a) (q (ReplayFast.packedGroup 6 0x2a944e5892f08de0d644e28629001600bc00a806b019a281200ac9c70c0a0dec092823304da021c0a180f501f606ec0e8849701421dbc3b884890ed5004645180098022002400a815113ae208c0e9896101022bdc0dd812103061872008c009136e0134008884e809b004404b89068013024c008800910ea21b408188710022002443a801514a221e4439834302ad005e4f8822102d9005600a896f002e00440048874808b117c0eb4017888a02140e6844d145608041778153026e07940938241046202fc232841b07e212544ec841907360344140812a802b0054004886a802b00544eb801111ed005647e88ef02f2015c50a88f511e623bc0b388fa80230054042804506ee0d3453481d315ee004454e8016808b01c4482809500e20134022801512160d1c23780c912de0602064c90b006e0d4c197812914c606b4477819b0f0d02560388045108d01c600a896f008a05e40388045035a025c1f4804d008a0054429819903a602540e0884900f629c441d88570002065407540958842215c09f85390f0501c60268045012e2144429879d06820d4c1a6817702ae2132026c90d019201164db801480830c4c18a891e802b0054020800910ed0106004879d06b205ca00ac0950126100400480851022204c43681df008a0054000804110f901160048095012621f4004886f10da077c1f4842106ea100429c82fd061a1564316862b0bc616842d18097009a109c0b08357106e04cc06f83af06b60d643108a3110e60414050833501fa26143ea404180e201040228837031221ca04ac009087e21f2049c00910f501b61b3834506490026004817e801b178402640098012003202aca0706a2299c56e80f109761302004c5f10012024c18f80950152241c0c0890c80130024006400f805e01b40a4805502aa003a004c02f010a038c1ac8008818f012c486400d812a003445b4093801a024a054ca6b06b211141d18ab5072226c420c40a5827605ba049c09500f10026301806d026e002203cc8b70076240a036c6030292031c00d818d03c901361f4897a802f29d4054400d82fe01b41bb854100da299c2358621075e281c0c98017001a23dc47c83e911fe23bc29c843f03be17b2006c06d069a0034017806d009a0ddc05380a4801b01b453384b906ee0d3419c800c802f01b403c801702fd01e60368079140e05fa03cc093012a01b4042884712062424487818906d2240403c8aad0aca241c570800080db024c0bd843b010a0254022890d021a05f4036845106d217cc10580db11dd01b603685f2821b0d6441280a7010a25cc041832d08a20e4c483836b02520434477406d8c160d0c036410d800603bc4804103888a06841cf835306c20cac24a841881df2b2c0e8839d01de040c30f845d13f6053c0c2410383a20e942968049028e053457c821e81d710fc07540ef83a206dc077810281b3182c1a180d8807300e409a804f021906861a98a24832b0424000417382e620da0c9c0951219062e1fa808683032414477890b0302240a0b2ca2b0c0605240b2805481e30ddc1a7804d01e106260e88a67031606dc0c2ca9d14e904461bc811083072a140604055839a28ac301814913f20bbc02a416f812204440c14029805205ba0c1c1cd154106060228367041505fe049817a82fb0254481417b812a211a006c5f5145609fc0064179812e21120bbc903012e212a0b9c09710d905c6447888505fa22220b7c19908b2124c2e18326815b0de4056416792de0d0c0ab89b7108904ee09d8a5c82cb0ad409b817281e329a40784147809209ec077814d152e0b32088c3f9010d02fe0a481cd017e1274297859e813f0dfc0a34055822227b2008c1d3002100560e88a55013e0052008c01100aa06ec4fb81b682c728ac301808705de0fca086c1cd1456180c500810d04ee0bbc181409f813e057e13c8a3a826b00e4301810d04260272075c09b026a03ac2c083ec82bb0ef4520415b8a7217b20acc1131075032e1bf805307720edc08040a3878e290200fc519010d005656581d1019609e40dd8015029a053c0f28a97047a08bc17a83a10a622afc24e400d829228ac0178281001a028c5598a008007007c001415783be0184022846f06b606a2030c34300c105560e889f882a7180c0638a74814b0cec53480a482971284251411184620792001c1110005051e0da85fd010d051629e8515010d01a6089860d12ca01a209fc985094e06e2038c375026a0fb42b680708277180c09bc0c715bd01a61b3806882170dfc085412788be052a077c74d01dd031606289da824708d412081ae823b092416e40a5814a006a08dc7670eca15143b1411983e21d543ac828d0ead045619187d90ff615243eb410d829207340bd40b7821a1e5405b87cd051e1f42086c2fb0f921e52013c459004d042e029833d07860cfa083c1971215040e00589e682030574045402786ce009a078c02d01e1009e01385e500d103fe0e28aac81e70e540f54079838e070c4804021895a2b12001c209004201e4001856681d30da4074404983a2012204fca23042a09f41fc83a9013d030e54284bb07fe12cc234409f8966085c1ff809f023a030a078c09f0035039e231808681bb27a41e6833081b707343018a2b028e27da06cca370b91032e0e88a56818b0aec0e440c183a625841d340bf83a2) (ReplayFast.packedGroup 6 0x17c27381ff0062006401d8123014a06b40b4816b01ae06bc0448461036209941c580b50986023c16a801f005221ba018c355006100ee03c803b0252005a03cc057004a017a01dc00301320d4c5488907063e01e40898825089200ec0ff807500be0dec05489e707a2013c073812c8153000c04c80a9002624141a9805f000e25444a5890b15e62432054c00306a62a4404c8907063e01e4089879d0892015c1bd83bd078e279c003803d011606b406a804f0202021e07a8086814b000c028818712a1028e121823d0285026e08a809b0aa2152c2ab87e28137026c2a785551005026e3ef85470fc1020e1688a9505a5017e00183530656112402f83d1079e0dec1978007011625441cf89e10c0200ec4b98019035a25a43c2838f009e04b407a89ea8063000c0188047010628cc1e88064812f240c0258870808b07340228162812711bc0a540778006032c009407380060f64051406f846627f2030c5fb0005017e00183cd02b901564c48002809f1cd402d805d0e610106001804f0272022a01fc00307fa0212006c37106ce0034207402588ce06b2002c003001e2b5c2218ad1070200144d98019013201c4011c86b10f621e4438849110e50016001802315ae2b44020800f11de241c482890b0006240c1b385b1000222dc084839501360094039838106860ca402f85c10b8a04cc188856b0116001c01f807d000a01bc4364023822201c4096401780ee041a007c023002e003c0964023939e008c0018ad708862b441c089b3003213f404c88b7120601364858905016e2432011c003139e2b5c2218ad1070221c4439886110ea26cc43c8019016e21ea00bc11103aa04ba008c86d033a21e2007c003016229b42d84009869e0062001c093009a00241b5800f001202f4200800300760154030400f801e002400180db0022030c07f80bf06f20292008c13b0005003e001803b01d900260088003015202f2001c0bd153e003c00880bf000603a400b8009082202f41ac80170012044c1b583e9072a025420685e70ad6008c02640038006025a04ac43d015e0e1a001c0030127005c004400386a602ec197800f08ce004404a836b08ce11441a98393012603a400180ef018502ee01880bc812f020c05e400f801e0cb405e400f81a202f40078a510175003e00b800906d20ccc1ac800f00c302ec04b804d012a034403080c8817b030400c40b780860362055c2f101f6050a047c0ab12c502161bd808680ef066c0ce88ee8053099418180b6803300a4428885501be0dec03b88570a72214c0a2884700320dc45268353109a0644425846f0ff210fc427818b010a077425185ff0b96182c01f810101ae07d43c981f70fb90216047808d0f8a013c0f7878f0fb901de1c2801990aa037c00c884d1466214c423846f0189006606f8019146500a642a80df005220dc03b80bd109d00a606f837b0122021441181cf0051021606f837b0122044456a407781a6211c02580df00ee0dac407880b10a62b443ce884d068201840428aa7108a114401c883a81a72b5c42540358a7e04f401a4077820a01dc4e18158818b0e1442b844310a200641c18145018a215429c884d0fe6050442580dd10a606b442281990f2503160c880de80331114427844310a20fa442b80df087a042c4c4801308d621540ee8018815f0dec05780da8183013400b8099001102be1bc843f06f602fa038ca2f002e01c4062837b010e0ff406080af00e103160ed852d093a02be4b78a8480e300a400b882315122b5201ac2f7011d00a600b837b010e00a425984bf07f600d400b896f03b6289c546800700160dec5528469018a06ea014c01706f6021c0148035802e0dec04381d312c206ec56a80f7010100a600b837b00f624ec5138a8d023e001c1ff808b085600d4014405f8002240c4a788b68053005c51983410266005c4b7800100e200a445d8923123e2494425805f0afe28d2038c921109e23dc4978931092224a201ac01712de0dec0244029802e25bc1bd894f1182230c45a883b0922012445e40178192013400b8111017e29c406181d3061a036c17e853900e225b407e401781e601340e98a61006a005c4b7830d035a065c3bb80c305fa036a00bc01701e603c4026807b12de000404a80e901b6025c08483eb072a0d2422c8027015e15440144017820600440e9896f006a03cc0268a61141e02b400b830d027e04340d681970f021dd43bb878309a60a6c08e403581a6040c01a410d8a56291201ac011009a074c507803501f9040e411801081a703c40e9840100fe02044b08033036e06ec54e812f04e209ec062845101a502be07480af0001034e07480d3000103f606181c1012903ce0e98a6101bd00d601a8165139d03c651780d0815f04240794045808a14cc23280ae81d70d0455340098012217a074c0091129037e004883881b7002445540d18012227a064c0091151030e004889c817f002445240bb8012228204bc009114d025600488988127002440d402380460da4025806e810b012c0744071827e1ea2026c0091135005600a884e8093014c55285fb1312257c0e9808712c2078405d80370376020407a8049018a188c21980c2802b005400889c703ba24a41a78a670c420df4519846b075e2b74496843d07ce056c4994015905a07fc54f8011138e0ccc4b4804706f6))) (q (q (ReplayFast.packedGroup 6 0x1e400281bf10da07fc435881310c2070403a844f10de002c52980008027224400780148023008c00a893e800b0014004801d001e004424c80128013019c0284005802207440088499001200a4002814480130014011801100260c3405081310042162c0148031008e02a401e806700f2005c0428037003e06d41f38049087a002408c811b056e22e40348914804300a401880470152019c03c81ff002e014c035802f015e018c0c7808b007602dc25b84f5106200843c840138022125c0b6400580460012008c029006600c401280130022099c01c4025804600a401280330062019c02880050289009601180330062019c0288005004600940278753006600c4033805101421ea40148007007a07fc02187b500b600fc011803100ce014401381f70f061eb424a80570f7212241c7405b8046028c03b899a80b3110c01b404f806600c4033804f00a301940168018809f008c0198029000e00f409680f5010900fe0ff82a7150613d401f82628087008c3d485550086241c21f89088067008c0148007007a00944b6807f010200ac019801d000a051402787a903ee01543c1404f861a07d408f878e80871f043d4855703ee1efc4d88782804b008c0148025016a0c340fa8007007a010c03d8005155e0202021c0250052004c1338011006200e6033806a800f001c023807f00610096012804300920aa4028854d00721eac02b804f00b609ac39f4057892a01243db87ab03fe00a40238079007a02142158057033e13e4418847f0f75015e02380a5010a00a401e8019001600bc0d58233015606ea028c02500920aa424a80430a6e1e7c3d2854b0f4625d4244844300a2007402a896d001d014601181ff0052011c03c803d0152021400f80f501021d444188077071d012605281ff09ea09b4027803f0355010e1c280390f42152c2a387a513621e9a01cc5490a9e15343d989b10f6100960128385007201242a7877b00861cf2024c0390e761ddc021c05900cd00e601c87a10a960f743d240398a9e15341ee87b0804b00e42a78549004a010c13783db13021eca021c54d0a9e1eac154877f0f6207dc05d83d1092a1ebc19087b6807300943bb879f00ba014c016802f00720aa403184950b361e8c56d879680730f6c046402580d6007401c805903ee009201cc73700b61de2001c029000500c600e800f8132003a011c445006e01c4030800f088a00da00fcabd00de0064035802f0249003e00b800f10e1004e05a830e802302d4024400f801e21cc1a2801110f621cc00e8017005221e4011801f08a207342998162802321ec007887300860d14409801d03fe005c43a88790046007c06c845100722182007c08507ce003c43b8029002221e41a4887b069a02dc009803108d60ebc0a2887d00a214e40ee84750f1617b42588505043a10f405c4051836e06f40e8809e801f01840588873068a21ec0588873102600740ff801710f2008c00f8451015a00e4007403b80a2017c01d404f814a015a022c07300da013a01fc029008e01e4033802f00ea00f201bc0670119009e4368045120d00260148047007a0c34033843d014204c401f80370152005c047800909f60f1c0358019014a0c0c005802f010a0f9c08781bb0932009a004c01700120222047c067087a00a4023803d002e18541e8806b00321894017808507ce043c013c1191112222c431888d004e21fa044c99f061a028409887690ebe1d240b840098012023a03cc029008e01e201ac047005a00d403c4077808e00b401e807900eb014c0cf801880af015c0d7405580ae06b200cc0550031014e0298018809f013c00c406b80d60062039c0e1003101b60d3801880cf0d6400c406581c60062031c0e5003100ae0158018805b00b400c402f805e0062023c0470031000e0018144806300c453440618132007202ac04700c9014e0238066809f011c031404d80a62962024c265061d011608988b6803b007405b805500260ee41a68a51016201140308057005202140248a4d035a29a423a80ab00e602240dd804f03a221b44808117120d011600e806100ee2b7407d8a2a803b01c400e40038122000a00ec86d009a22dc4828825003a00a40ff890b008a02fa00ec07500ae241427e80bd104a02ec00e81ff00da11444858459007223ba026c04d0126030405380051279030604980ad1211024e482890f06da010c05d890b121a02fc29c8a930126182a05fc0bb11de124448640bd8b76171c4858a351219013602680bb802e240a01ac1b30035000e01a8002816f1d3c0014085810a000a024c049000500e601c8002813f027c00140138026000a05ac175000502c65688002815f033400140a9954a000a04ec09d0005023e5208002811b28cc001408b8506000a03cc08d00050146028800280bf0784001405383c6000a023c047000500f604580028077254400140378272000a018c37f000500a61bd8002804b1ce402e8742803f06742ad8a34802f0d4c0018031003200ec02f8017000e00dc01e895110f200440d6894b067a00a443940178062017c012805f08ce000c00f805300be01444b38031003200ec00b8a2f00f10226215808e803f000c02f89e712a2252c00f8129145e0222047c0f50975022600180310032005c19e803b00f321cc43c8029868e1e1c237887a803f000c1bd808b154a) (ReplayFast.packedGroup 4 0xc0078009005e008a003c0270006007c0128007005a004c00ac025002a0072009c0010386005c00d89b908b2004a003c02900160094006802280070094003802b000601f403f801901660082013c02500cd002e013800a8053009403c4027808e00960388030800b07fc002402383fe01d2010c02900690056011801480030004487401f800221f200ec0010046250a00bc0170002249a00dc0011189004e00089348023000447f400f8002220a006c0011069002e014803c8013000440b400780562a32002c02d008e011404e4003804600ac03e812f008e00a401e802b010e01f2000c071006200340028029000600f40548000800706fc0034001800200140df849d0222000c0428029008200ec0048017015603d40dd89ef0106002c26d830d001e026c02a895d070a0062007c00101360e14018805280030004004c149000a06fc4b68029000e00c401e802f003628ac02c80f8800301c40008061001200360148047015200f403380790f3a007a004c005000200240148047007a04cc0078013002214740888023018e2424013800c8027012c002400f800a005c04b4001800a06fc0ff8017005221b400080cf102a0134007804700f2019c01e879d00ea057c00f4001804621b4009886d001e019c04a8029008e00f409980670012)) (q (ReplayFast.packedGroup 1 0x940008003001a0012001c007002100060038011004a00bc01480250016000c00a801700020034025801b01d6008a001c02500ce00a4012800b000e) (ReplayFast.packedGroup 0 0x52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15855 : (runProg 6 (evenMask 217) (s15855,get4 s15855 0) p15855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h104 h108 h116 h118 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u118 (R u104 (R u101 Z1934 101) 104) 118)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u104 Z2888 104) 118) 120)
  have u128 := (R u120 (R u118 (R u104 Z2899 104) 118) 120)
  have u88 := (R u120 (R u118 (R u104 Z2901 104) 118) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s15855 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z5854,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u121 (R u91 Z1295 91) 121),Z2329,Z3822⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6949,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u85 Z1493 85),Z2651,Z4280⟩,⟨⟨(R Z669 u69 69),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1629 u16 16),(R Z3076 u44 44),Z4612⟩,⟨(R u27 Z941 27),(R u101 Z1999 101),Z3449,Z5325⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6296 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1358,Z2382,Z3873⟩,⟨⟨(R u65 Z443 65),(R (R Z7073 u16 16) u80 80),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1516,(R Z2830 u56 56),Z4372⟩,⟨⟨Z706,(R (R Z7447 u16 16) u80 80),Z706,Z706⟩,Z1726,(R Z3180 u54 54),Z4688⟩,⟨Z1013,(R u108 Z2155 108),Z3575,Z5457⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6760 u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1391 91),(R (R (R Z2461 u16 16) u40 40) u44 44),Z4088⟩,⟨⟨Z509,(R (R (R Z7198 u16 16) u80 80) u116 116),Z509,Z509⟩,Z1540,(R u121 Z2943 121),Z4464⟩,⟨⟨(R Z772 u80 80),(R Z7787 u116 116),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1818,(R Z3260 u128 128),Z4980⟩,⟨Z1106,(R u108 Z2253 108),Z3637,Z5508⟩⟩,⟨⟨⟨Z187,(R (R Z6902 u16 16) u80 80),Z187,Z187⟩,(R u91 Z1423 91),Z2577,Z4188⟩,⟨⟨Z605,(R (R Z7297 u16 16) u80 80),Z605,Z605⟩,(R u27 Z1565 27),(R u121 Z2977 121),Z4548⟩,⟨Z909,(R u101 Z1895 101),Z3339,Z5139⟩,⟨(R u85 Z1186 85),(R u108 Z2272 108),Z3742,Z5751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5969 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1324,Z2346,Z3833⟩,⟨⟨Z326,Z6982,Z326,Z326⟩,Z1502,Z2661,Z4304⟩,⟨⟨Z678,(R (R (R Z7429 u16 16) u80 80) u88 88),Z678,Z678⟩,(R (R Z1654 u88 88) u128 128),(R u57 Z3106 57),Z4628⟩,⟨(R u91 Z971 91),(R u57 Z2067 57),Z3495,Z5379⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6312 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1374 27),Z2406,Z3881⟩,⟨⟨Z471,(R (R (R Z7080 u16 16) u80 80) u119 119),Z471,Z471⟩,Z1521,(R u57 Z2924 57),Z4396⟩,⟨⟨Z717,(R (R Z7455 u16 16) u80 80),Z717,Z717⟩,Z1737,(R Z3184 u54 54),Z4708⟩,⟨(R Z1036 u88 88),(R u108 Z2159 108),Z3591,Z5463⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6782 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1395 27),(R u57 Z2493 57),Z4112⟩,⟨⟨(R u27 Z531 27),(R Z7232 u88 88),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1545,(R u57 Z2948 57),Z4480⟩,⟨(R u85 (R u65 Z862 65) 85),Z1834,Z3268,Z5073⟩,⟨(R u85 Z1126 85),(R u108 Z2257 108),Z3644,Z5596⟩⟩,⟨⟨⟨Z191,(R (R Z6917 u16 16) u80 80),Z191,Z191⟩,(R u91 Z1427 91),(R Z2591 u116 116),Z4220⟩,⟨⟨Z621,(R (R (R Z7305 u16 16) u80 80) u119 119),Z621,Z621⟩,(R u91 Z1584 91),(R u121 Z2981 121),Z4564⟩,⟨Z922,(R u37 Z1912 37),Z3376,Z5148⟩,⟨(R u8 Z1204 8),(R u37 Z2278 37),Z3750,Z5773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6042 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1344,Z2354,Z3858⟩,⟨⟨(R Z352 u69 69),(R Z7025 u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1507,(R Z2670 u56 56),Z4320⟩,⟨⟨Z688,(R (R Z7434 u16 16) u80 80),Z688,Z688⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u121 Z3137 121),Z4648⟩,⟨(R u91 Z982 91),(R u121 Z2109 121),Z3563,Z5409⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6336 u16 16) u80 80) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1380 91),Z2418,Z4056⟩,⟨⟨Z484,Z7179,Z484,Z484⟩,Z1530,(R u121 Z2932 121),Z4420⟩,⟨⟨(R Z723 u80 80),(R (R (R Z7477 u16 16) u80 80) u119 119),(R Z723 u80 80),(R Z723 u80 80)⟩,(R Z1763 u102 102),(R u118 Z3202 118),Z4905⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z2193 u44 44),Z3613,Z5491⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6788 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1399 27),Z2541,Z4136⟩,⟨⟨(R u91 Z554 91),Z7259,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1550,(R u57 Z2952 57),Z4512⟩,⟨Z883,(R u108 Z1853 108),Z3276,Z5091⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u108 Z2262 108),Z3708,Z5661⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6936 u16 16) u80 80),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1447,Z2619,Z4244⟩,⟨⟨Z645,(R (R Z7400 u16 16) u80 80),Z645,Z645⟩,(R u91 Z1591 91),(R u57 (R u27 Z3014 27) 57),Z4584⟩,⟨Z929,(R u37 Z1972 37),Z3417,Z5184⟩,⟨Z1212,(R u101 Z2307 101),Z3757,Z5780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6110 u16 16) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1354,(R Z2376 u102 102),Z3863⟩,⟨⟨(R u8 Z365 8),(R (R Z7068 u16 16) u80 80),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1512,(R u120 (R u118 Z2794 118) 120),Z4352⟩,⟨⟨(R Z694 u16 16),(R (R (R Z7440 u16 16) u80 80) u116 116),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z3150 121),Z4668⟩,⟨Z1002,(R Z2141 u44 44),Z3569,Z5441⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6733 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1387 91),Z2431,Z4072⟩,⟨⟨Z501,(R (R Z7191 u16 16) u80 80),Z501,Z501⟩,Z1534,(R u121 Z2938 121),Z4444⟩,⟨⟨Z761,Z7512,Z761,Z761⟩,Z1812,Z3219,Z4941⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R u108 Z2205 108),Z3620,Z5498⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z6825 u88 88) u116 116),(R u8 Z158 8),(R u8 Z158 8)⟩,(R u27 Z1403 27),Z2557,Z4164⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z7288 u116 116) u119 119),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u27 Z1558 27),(R u121 Z2973 121),Z4528⟩,⟨Z898,(R u108 (R u104 Z1862 104) 108),(R Z3288 u56 56),Z5125⟩,⟨(R u118 Z1140 118),(R u108 Z2267 108),Z3718,Z5736⟩⟩,⟨⟨⟨Z272,(R (R (R Z6942 u16 16) u80 80) u116 116),Z272,Z272⟩,(R u85 Z1481 85),(R (R Z2645 u116 116) u119 119),Z4260⟩,⟨⟨Z656,(R (R Z7406 u16 16) u80 80),Z656,Z656⟩,(R u91 Z1598 91),(R u121 (R u91 Z3040 91) 121),Z4592⟩,⟨Z933,(R u104 (R u101 Z1986 101) 104),Z3437,Z5317⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u101 Z2317 101),Z3784,Z5846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5872,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 (R u91 Z1296 91) 121),Z2341,Z3823⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z6958 u128 128),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1496,Z2655,Z4288⟩,⟨⟨(R Z670 u69 69),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1630 u16 16),(R u108 Z3094 108),Z4616⟩,⟨(R u27 Z945 27),(R u120 (R u104 Z2045 104) 120),Z3456,Z5326⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1363 27),Z2388,Z3874⟩,⟨⟨(R u65 Z450 65),(R (R Z7076 u16 16) u80 80),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1518,(R Z2831 u56 56),Z4380⟩,⟨⟨Z707,(R (R (R Z7449 u16 16) u80 80) u116 116),Z707,Z707⟩,Z1734,Z3181,Z4692⟩,⟨Z1014,(R u108 Z2156 108),Z3578,Z5458⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6764 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1392 91),(R u108 (R u104 Z2466 104) 108),Z4096⟩,⟨⟨Z510,(R (R (R Z7200 u16 16) u80 80) u119 119),Z510,Z510⟩,Z1541,(R u121 Z2945 121),Z4468⟩,⟨⟨(R Z773 u80 80),(R (R Z7842 u119 119) u128 128),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1821,(R (R Z3262 u119 119) u128 128),Z5002⟩,⟨Z1107,(R u108 Z2254 108),Z3639,Z5550⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6906,(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1424 91),(R u118 Z2584 118),Z4192⟩,⟨⟨(R u108 Z606 108),(R (R Z7298 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u27 Z1566 27),(R u121 Z2978 121),Z4552⟩,⟨Z913,(R u101 Z1898 101),Z3341,Z5145⟩,⟨(R u85 Z1188 85),(R u108 Z2273 108),Z3743,Z5752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5970 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1329,Z2348,Z3835⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z6986,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,Z1503,Z2662,Z4308⟩,⟨⟨Z679,(R (R (R (R Z7430 u16 16) u80 80) u88 88) u116 116),Z679,Z679⟩,(R (R Z1655 u80 80) u128 128),(R u57 Z3110 57),Z4632⟩,⟨(R u91 Z977 91),(R u121 Z2100 121),Z3508,Z5381⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6316 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1377 27),Z2412,Z3887⟩,⟨⟨Z472,(R (R (R Z7081 u16 16) u80 80) u128 128),Z472,Z472⟩,Z1527,(R u57 Z2929 57),Z4400⟩,⟨⟨(R Z718 u80 80),(R (R (R Z7457 u16 16) u80 80) u116 116),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1759 u102 102),(R u118 Z3192 118),Z4724⟩,⟨(R (R Z1037 u88 88) u116 116),Z2162,Z3593,Z5470⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6783 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1396 27),(R u121 Z2516 121),Z4116⟩,⟨⟨(R u91 Z544 91),Z7242,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1546,(R u57 Z2949 57),Z4492⟩,⟨(R u65 Z866 65),Z1848,Z3270,Z5074⟩,⟨(R u85 Z1127 85),(R u108 Z2259 108),Z3645,Z5599⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6932 u16 16) u80 80),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1428 91),Z2594,Z4224⟩,⟨⟨Z640,(R (R (R Z7306 u16 16) u80 80) u128 128),Z640,Z640⟩,(R u91 Z1585 91),(R u121 Z2982 121),Z4568⟩,⟨Z924,(R u37 Z1914 37),Z3380,Z5152⟩,⟨Z1206,(R u37 Z2285 37),Z3752,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6044 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1347,Z2367,Z3859⟩,⟨⟨(R u8 Z354 8),Z7037,(R u8 Z354 8),(R u8 Z354 8)⟩,Z1509,(R Z2673 u56 56),Z4328⟩,⟨⟨Z689,(R (R Z7435 u16 16) u80 80),Z689,Z689⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z3138 121),Z4652⟩,⟨Z989,Z2117,Z3564,Z5411⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z6344 u16 16) u80 80) u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1381 91),Z2421,Z4060⟩,⟨⟨Z486,(R Z7184 u116 116),Z486,Z486⟩,Z1531,(R u121 Z2933 121),Z4428⟩,⟨⟨Z724,(R (R (R Z7478 u16 16) u80 80) u128 128),Z724,Z724⟩,Z1765,(R u118 Z3204 118),Z4910⟩,⟨(R u85 Z1069 85),(R Z2194 u44 44),Z3615,Z5492⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6789 u16 16) u80 80) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1400 27),Z2544,Z4140⟩,⟨⟨(R u91 Z555 91),(R Z7261 u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1551,(R u57 Z2953 57),Z4516⟩,⟨Z888,(R u108 (R u104 Z1855 104) 108),Z3277,Z5101⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u108 Z2263 108),Z3713,Z5671⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6937 u16 16) u80 80),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1469 u21 21),(R (R Z2641 u116 116) u119 119),Z4248⟩,⟨⟨Z647,(R (R Z7401 u16 16) u80 80),Z647,Z647⟩,(R u91 Z1592 91),(R u57 (R u27 Z3015 27) 57),Z4585⟩,⟨Z930,(R u37 Z1973 37),Z3432,Z5276⟩,⟨(R u8 Z1213 8),(R u101 Z2310 101),Z3762,Z5782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z6112 u16 16) u80 80),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1355,(R Z2377 u102 102),Z3864⟩,⟨⟨(R u1 Z411 1),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1513,(R u118 Z2797 118),Z4360⟩,⟨⟨(R Z695 u16 16),(R (R (R Z7442 u16 16) u80 80) u119 119),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u101 (R u65 Z1703 65) 101),(R Z3155 u117 117),Z4672⟩,⟨Z1005,(R u108 Z2144 108),Z3570,Z5443⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6749 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1388 91),Z2433,Z4076⟩,⟨⟨Z504,(R (R Z7192 u16 16) u80 80),Z504,Z504⟩,Z1536,(R u121 Z2939 121),Z4448⟩,⟨⟨Z765,(R Z7633 u88 88),Z765,Z765⟩,Z1813,Z3220,Z4955⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2222,Z3632,Z5500⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z6852 u116 116),(R u8 Z159 8),(R u8 Z159 8)⟩,(R u27 Z1404 27),(R Z2563 u54 54),Z4168⟩,⟨⟨(R Z589 u44 44),(R (R Z7293 u16 16) u80 80),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u27 Z1559 27),(R u121 Z2974 121),Z4532⟩,⟨Z901,(R u37 Z1876 37),Z3326,Z5127⟩,⟨(R u118 Z1141 118),(R u108 Z2268 108),Z3719,Z5737⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z6944 u16 16) u80 80) u119 119),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u85 Z1482 85),(R Z2646 u119 119),Z4264⟩,⟨⟨Z660,(R (R (R Z7407 u16 16) u80 80) u116 116),Z660,Z660⟩,Z1606,(R u121 (R u91 Z3041 91) 121),Z4596⟩,⟨Z934,(R u104 (R u101 Z1988 101) 104),Z3439,Z5320⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u101 Z2320 101),Z3799,Z5850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5956,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1307,Z2342,Z3824⟩,⟨⟨Z300,(R Z6972 u88 88),Z300,Z300⟩,Z1500,Z2656,Z4292⟩,⟨⟨Z671,(R (R (R Z7425 u16 16) u80 80) u88 88),Z671,Z671⟩,(R Z1631 u16 16),(R (R Z3100 u116 116) u128 128),Z4620⟩,⟨(R u27 Z954 27),(R u120 (R u104 Z2054 104) 120),Z3465,Z5376⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1365 27),Z2389,Z3875⟩,⟨⟨Z455,(R (R Z7077 u16 16) u80 80),Z455,Z455⟩,Z1519,(R u57 Z2915 57),Z4384⟩,⟨⟨Z714,(R (R (R Z7451 u16 16) u80 80) u119 119),Z714,Z714⟩,Z1735,(R Z3182 u54 54),Z4700⟩,⟨Z1018,(R u108 Z2157 108),Z3579,Z5461⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6779 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1393 91),(R u108 (R u104 Z2472 104) 108),Z4100⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1543,Z2946,Z4472⟩,⟨⟨(R Z774 u80 80),(R (R Z7845 u116 116) u128 128),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1822,Z3265,Z5003⟩,⟨Z1109,(R u108 Z2255 108),Z3641,Z5580⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6908,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1425 91),(R u118 Z2585 118),Z4212⟩,⟨⟨(R u108 Z611 108),(R (R Z7301 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u27 Z1570 27),(R u121 Z2979 121),Z4556⟩,⟨Z918,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3372,Z5146⟩,⟨(R (R Z1199 u88 88) u119 119),(R u108 Z2275 108),Z3746,Z5760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5971 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1330,Z2351,Z3841⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R Z6988 u116 116),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1504,Z2663,Z4312⟩,⟨⟨Z680,(R (R (R (R Z7432 u16 16) u80 80) u88 88) u119 119),Z680,Z680⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u57 Z3112 57),Z4640⟩,⟨(R u91 Z979 91),(R u121 Z2102 121),Z3512,Z5403⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6328 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1378 91),Z2414,Z3888⟩,⟨⟨Z475,(R Z7141 u116 116),Z475,Z475⟩,Z1528,(R u121 Z2930 121),Z4412⟩,⟨⟨(R Z719 u80 80),(R (R Z7474 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1760 u102 102),(R u118 Z3193 118),Z4728⟩,⟨(R (R Z1038 u88 88) u116 116),Z2168,Z3595,Z5472⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6784 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1397 27),(R u121 Z2529 121),Z4120⟩,⟨⟨(R u91 Z546 91),(R Z7244 u116 116),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1548,(R u57 Z2950 57),Z4504⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R u104 Z1849 104) 108),Z3271,Z5078⟩,⟨(R u118 (R u85 Z1128 85) 118),(R u108 Z2260 108),Z3649,Z5606⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1429 91),Z2598,Z4228⟩,⟨⟨Z642,(R Z7366 u116 116),Z642,Z642⟩,(R u91 Z1586 91),(R u57 (R u27 Z3003 27) 57),Z4572⟩,⟨Z925,(R u37 Z1969 37),Z3390,Z5156⟩,⟨(R u8 Z1207 8),(R u37 Z2291 37),Z3754,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1350,Z2368,Z3861⟩,⟨⟨(R u8 Z356 8),(R (R Z7038 u16 16) u80 80),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1510,(R u120 (R u118 Z2790 118) 120),Z4332⟩,⟨⟨Z690,(R (R Z7438 u16 16) u80 80),Z690,Z690⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),Z4656⟩,⟨Z999,Z2135,Z3566,Z5431⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1382 91),Z2427,Z4064⟩,⟨⟨Z492,(R (R Z7188 u16 16) u80 80),Z492,Z492⟩,Z1532,(R u121 Z2934 121),Z4432⟩,⟨⟨Z739,(R (R (R (R Z7485 u16 16) u80 80) u116 116) u128 128),Z739,Z739⟩,Z1773,(R Z3207 u128 128),Z4911⟩,⟨(R u85 Z1070 85),(R Z2195 u44 44),Z3616,Z5493⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6791 u16 16) u80 80) u119 119),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1401 27),Z2545,Z4148⟩,⟨⟨(R u91 Z557 91),(R Z7279 u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1552,(R u57 Z2955 57),Z4520⟩,⟨Z894,(R u104 Z1857 104),Z3280,Z5115⟩,⟨Z1138,(R u108 Z2265 108),Z3715,Z5716⟩⟩,⟨⟨⟨Z247,(R (R Z6940 u16 16) u80 80),Z247,Z247⟩,Z1470,(R (R Z2642 u116 116) u119 119),Z4252⟩,⟨⟨Z648,(R (R Z7402 u16 16) u80 80),Z648,Z648⟩,(R u91 Z1596 91),(R u121 (R u91 Z3029 91) 121),Z4587⟩,⟨Z931,(R u37 Z1974 37),Z3433,Z5314⟩,⟨(R u8 Z1215 8),(R u101 Z2311 101),Z3763,Z5787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6234 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1356,(R Z2379 u102 102),Z3866⟩,⟨⟨(R u65 Z434 65),(R (R Z7071 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1514,(R u118 (R (R Z2804 u102 102) u117 117) 118),Z4364⟩,⟨⟨Z703,(R (R (R Z7443 u16 16) u80 80) u128 128),Z703,Z703⟩,(R u101 (R u65 Z1704 65) 101),Z3158,Z4676⟩,⟨Z1008,(R u108 Z2145 108),Z3572,Z5452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6754,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1389 91),Z2435,Z4080⟩,⟨⟨Z506,(R (R Z7193 u16 16) u80 80),Z506,Z506⟩,Z1537,(R u121 Z2940 121),Z4452⟩,⟨⟨Z770,(R Z7673 u88 88),Z770,Z770⟩,Z1814,(R (R Z3258 u119 119) u128 128),Z4959⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u108 Z2250 108),Z3633,Z5506⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6885,(R u8 Z160 8),(R u8 Z160 8)⟩,(R u91 Z1421 91),(R u118 Z2573 118),Z4180⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u27 Z1560 27),(R u121 Z2975 121),Z4536⟩,⟨Z906,(R u37 Z1888 37),Z3327,Z5136⟩,⟨Z1148,(R u108 Z2269 108),Z3722,Z5746⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1483,Z2649,Z4272⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7409 u16 16) u80 80) u119 119),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1621,(R Z3073 u44 44),Z4600⟩,⟨Z935,(R u101 Z1995 101),Z3441,Z5321⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u101 Z2322 101),Z3818,Z5851⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5964,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1319,Z2345,Z3830⟩,⟨⟨(R u8 Z308 8),(R Z6976 u88 88),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1501,Z2657,Z4296⟩,⟨⟨Z676,(R (R (R Z7428 u16 16) u80 80) u88 88),Z676,Z676⟩,(R Z1632 u16 16),Z3105,Z4624⟩,⟨(R u91 Z967 91),(R u104 (R (R Z2059 u72 72) u102 102) 104),Z3491,Z5377⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6308 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1372 27),Z2403,Z3879⟩,⟨⟨Z459,(R (R (R Z7078 u16 16) u80 80) u116 116),Z459,Z459⟩,Z1520,(R u57 Z2917 57),Z4388⟩,⟨⟨Z715,(R (R (R Z7452 u16 16) u80 80) u128 128),Z715,Z715⟩,Z1736,(R Z3183 u54 54),Z4704⟩,⟨Z1029,(R u108 Z2158 108),Z3589,Z5462⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1394,(R u57 Z2490 57),Z4104⟩,⟨⟨(R u27 Z522 27),Z7209,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1544,(R u57 Z2947 57),Z4476⟩,⟨(R u65 Z859 65),Z1828,Z3267,Z5020⟩,⟨Z1112,(R u108 Z2256 108),Z3642,Z5587⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6913 u116 116),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1426 91),(R u118 Z2586 118),Z4216⟩,⟨⟨(R Z612 u80 80),(R (R (R Z7303 u16 16) u80 80) u116 116),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u91 Z1580 91),(R u121 Z2980 121),Z4560⟩,⟨Z920,(R u37 Z1910 37),Z3375,Z5147⟩,⟨Z1202,Z2276,Z3749,Z5767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5972 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1331,Z2353,Z3854⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R Z7000 u128 128),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1505,Z2667,Z4316⟩,⟨⟨Z681,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z681,Z681⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u121 Z3132 121),Z4644⟩,⟨(R u91 Z980 91),(R u121 Z2106 121),Z3515,Z5405⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z6334 u16 16) u80 80) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1379 91),Z2415,Z4052⟩,⟨⟨Z478,(R (R Z7173 u16 16) u80 80),Z478,Z478⟩,Z1529,(R u121 Z2931 121),Z4416⟩,⟨⟨(R Z720 u80 80),(R (R (R Z7475 u16 16) u80 80) u116 116),(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1761 u102 102),(R u118 Z3201 118),Z4732⟩,⟨(R (R Z1040 u88 88) u116 116),Z2170,Z3602,Z5478⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6787 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1398 27),(R Z2537 u117 117),Z4128⟩,⟨⟨(R u91 Z550 91),Z7248,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1549,(R u57 Z2951 57),Z4508⟩,⟨(R u85 (R u65 Z875 65) 85),(R u104 Z1851 104),Z3274,Z5088⟩,⟨(R u85 Z1129 85),(R u108 Z2261 108),Z3663,Z5616⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6935 u16 16) u80 80),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1430 91),Z2600,Z4232⟩,⟨⟨Z643,(R (R (R Z7399 u16 16) u80 80) u88 88),Z643,Z643⟩,(R u91 Z1590 91),(R u57 (R u27 Z3012 27) 57),Z4580⟩,⟨Z927,(R u37 Z1970 37),Z3415,Z5178⟩,⟨(R u8 Z1209 8),(R u101 Z2304 101),Z3756,Z5778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6100 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1352,Z2374,Z3862⟩,⟨⟨(R u8 Z359 8),(R (R Z7053 u16 16) u80 80),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1511,(R u120 (R u118 Z2792 118) 120),Z4348⟩,⟨⟨Z691,(R (R Z7439 u16 16) u80 80),Z691,Z691⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z3144 121),Z4664⟩,⟨Z1001,(R Z2140 u44 44),Z3568,Z5432⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6716 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1384 91),Z2429,Z4068⟩,⟨⟨Z497,(R (R (R Z7190 u16 16) u80 80) u88 88),Z497,Z497⟩,Z1533,(R u121 Z2936 121),Z4436⟩,⟨⟨(R Z749 u16 16),(R Z7502 u88 88),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1788,Z3211,Z4937⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u108 Z2201 108),Z3619,Z5496⟩⟩,⟨⟨⟨Z141,(R (R (R Z6792 u16 16) u80 80) u128 128),Z141,Z141⟩,(R u27 Z1402 27),Z2551,Z4156⟩,⟨⟨(R Z586 u16 16),(R Z7283 u116 116),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u27 Z1554 27),(R u57 Z2956 57),Z4524⟩,⟨Z896,(R u108 Z1859 108),Z3283,Z5116⟩,⟨(R u118 Z1139 118),(R u108 Z2266 108),Z3716,Z5735⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z6941 u16 16) u80 80),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u85 Z1475 85),(R Z2644 u116 116),Z4256⟩,⟨⟨Z654,(R (R Z7405 u16 16) u80 80),Z654,Z654⟩,(R u91 Z1597 91),(R u121 (R u91 Z3038 91) 121),Z4588⟩,⟨Z932,(R u104 (R u101 Z1985 101) 104),Z3434,Z5316⟩,⟨(R u8 Z1218 8),(R u101 Z2316 101),Z3783,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6236 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1357,(R Z2380 u102 102),Z3868⟩,⟨⟨(R u65 Z437 65),(R (R Z7072 u16 16) u80 80),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1515,(R Z2829 u56 56),Z4368⟩,⟨⟨Z705,(R (R Z7444 u16 16) u80 80),Z705,Z705⟩,Z1712,Z3174,Z4684⟩,⟨Z1011,(R u108 Z2154 108),Z3574,Z5454⟩⟩,⟨⟨⟨Z88,Z6755,Z88,Z88⟩,(R u91 Z1390 91),Z2438,Z4084⟩,⟨⟨Z507,(R (R Z7196 u16 16) u80 80),Z507,Z507⟩,Z1538,(R u121 Z2942 121),Z4460⟩,⟨⟨(R Z771 u80 80),(R (R Z7676 u88 88) u119 119),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1817,(R (R Z3259 u119 119) u128 128),Z4963⟩,⟨Z1095,(R u108 Z2252 108),Z3635,Z5507⟩⟩,⟨⟨⟨Z161,(R (R Z6886 u16 16) u80 80),Z161,Z161⟩,(R u91 Z1422 91),(R u118 Z2574 118),Z4184⟩,⟨⟨(R u108 Z600 108),(R (R Z7296 u16 16) u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u27 Z1564 27),(R u121 Z2976 121),Z4544⟩,⟨Z908,(R u101 Z1894 101),Z3337,Z5138⟩,⟨Z1158,(R u108 Z2271 108),Z3724,Z5750⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6948,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u85 Z1487 85),Z2650,Z4276⟩,⟨⟨(R Z666 u69 69),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1627 u16 16),(R Z3075 u44 44),Z4604⟩,⟨Z936,(R u101 Z1997 101),Z3445,Z5324⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2325,Z3821,Z5852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15855 ok15855)
