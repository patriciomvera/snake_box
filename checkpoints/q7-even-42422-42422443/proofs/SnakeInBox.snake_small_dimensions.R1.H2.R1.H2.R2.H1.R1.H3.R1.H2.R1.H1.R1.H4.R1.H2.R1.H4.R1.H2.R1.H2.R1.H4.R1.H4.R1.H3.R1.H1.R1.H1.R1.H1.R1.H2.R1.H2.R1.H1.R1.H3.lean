import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s40086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615723) (lf 8191147086930162090010) (lf 57349)) (node (lf 11208532131) (lf 85771235647516) (lf 11208532131) (lf 11208532131)) (node (lf 106115557073053) (lf 9150296715071022415900) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025097375) (lf 78074720927756) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 900812294652477572) (lf 17114833089) (lf 8117459195324550135844) (lf 900812294652477572)) (node (lf 11342766245) (lf 878300893987373086) (lf 11342766245) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 8412670146501176623132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 114358605185036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 99516339658901) (lf 3457321) (lf 129757942218856) (lf 99516339658901)) (node (lf 62126769446959) (lf 878300895061114926) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 1117002670025932840) (lf 7449731143) (lf 7449731143)) (node (lf 62129722712165) (lf 7305757407988951777294) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 4093878285) (lf 3195229) (lf 127556503011396) (lf 4093878285)) (node (lf 8120639529) (lf 1080980471888609364) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 8265006138411358617658) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312605488510795824) (lf 127553281785876) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1597573) (lf 2072701) (lf 8781532969282489057306) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1008889888743620632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 6862963500321660567580) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 6493947545257412608012) (lf 15101321437) (lf 15101321437))) (node (node (lf 9961448981879698046982) (lf 16175079617) (lf 107763951239216) (lf 9961448981879698046982)) (node (lf 59926672416805) (lf 1135014319085289502) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466157489704943750) (lf 9371972895929856196636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841))) (node (node (lf 5838725143) (lf 3408183) (lf 8781541988576371720240) (lf 5838725143)) (node (lf 132503030833321) (lf 954870335466537012) (lf 132503030833321) (lf 132503030833321)) (node (lf 184724396580942) (lf 9150666016837537234984) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823949) (lf 8560226076996030562318) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 121508719730829) (lf 3457383) (lf 120959567364166) (lf 121508719730829)) (node (lf 1414197357364871227) (lf 1135030260728823904) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14967087323) (lf 8486511185782886891584) (lf 14967087323) (lf 14967087323)) (node (lf 16175177905) (lf 8117450179329202356244) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630683653) (lf 16980549869) (lf 8781650062872800903194) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 783712106397941788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 8412499009715336232988) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971941) (lf 103363488743436) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1712305) (lf 3195149) (lf 108864805060676) (lf 1712305)) (node (lf 130303739076749) (lf 1026927928699289640) (lf 130303739076749) (lf 130303739076749)) (node (lf 876635) (lf 8855301933377975222302) (lf 876635) (lf 876635)) (node (lf 132506789404873) (lf 7231817309306648477710) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 101165338640532) (lf 3547567) (lf 8781650074967428808752) (lf 101165338640532)) (node (lf 101716973625493) (lf 1080971125435793466) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1080973873275338796) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574823) (lf 8781713106670514438158) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52228882882575) (lf 3441009) (lf 129756331606096) (lf 52228882882575)) (node (lf 33539064504365) (lf 1117024662070427760) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 1117024662405972080) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007157) (lf 8707854076080038838292) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 1720444884026638398) (lf 96768029491236) (lf 1171591)) (node (lf 15503515811) (lf 1026906486276390940) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 8855274910680699322396) (lf 565315) (lf 565315)) (node (lf 134705812644037) (lf 103363488743436) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 46731190542357) (lf 3490073) (lf 122059750096976) (lf 46731190542357)) (node (lf 131404458762415) (lf 109964250415148) (lf 131404458762415) (lf 131404458762415)) (node (lf 8634058124478226382986) (lf 7084360464600666636328) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9150634525732254580904) (lf 107761669537806) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 8043618171440365453450) (lf 3244369) (lf 129754989428796) (lf 8043618171440365453450)) (node (lf 1564857) (lf 1135012668542779456) (lf 1564857) (lf 1564857)) (node (lf 117112149942421) (lf 9150539919346505515054) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855513644349823500462) (lf 7231862348601457147924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4362330141) (lf 3539321) (lf 129757942218856) (lf 4362330141)) (node (lf 95509714830349899919622172) (lf 7822284261949826400280) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811344028) (lf 8855473108646722584676) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549813) (lf 8707601877799440515098) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548869) (lf 8523833403) (lf 7231970438291049119770) (lf 548869)) (node (lf 1351717) (lf 711652313336627224) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 6862945485923151052828) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 8781289767206029213708) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 221195) (lf 17114734817) (lf 120957285662756) (lf 221195)) (node (lf 11879653541) (lf 878307491057238046) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 9371900838335818137628) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 8707800028486463782924) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117110136316053) (lf 3457327) (lf 8707709976285125509168) (lf 117110136316053)) (node (lf 62126769446953) (lf 109964250431534) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731087) (lf 9298113868637915480104) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930661) (lf 7674728318260832927758) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51129237020685) (lf 3162463) (lf 8560280149878373056580) (lf 51129237020685)) (node (lf 12416622745) (lf 1144030866671910996) (lf 12416622745) (lf 12416622745)) (node (lf 122060220809366) (lf 8265096210403906191418) (lf 122060220809366) (lf 122060220809366)) (node (lf 16175194349) (lf 96766955749396) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1597575) (lf 68726792364093) (lf 8117504225823265783834) (lf 1597575)) (node (lf 125905424130211) (lf 1080947482781679640) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341883) (lf 8264916049926136627228) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 8117261023746805940236) (lf 6913040483) (lf 6913040483))) (node (node (lf 10671480967) (lf 1144052859925168320) (lf 120958090969136) (lf 10671480967)) (node (lf 33538124849165) (lf 878296496611885096) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 9150666010240467468316) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 6936642382528994508814) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14429659287) (lf 3359035) (lf 8781587024572645507120) (lf 14429659287)) (node (lf 12953460905) (lf 1026927929504596020) (lf 12953460905) (lf 12953460905)) (node (lf 15101206733) (lf 6862999537914772619308) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590573) (lf 122055320911886) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990895282651873420) (lf 3178861) (lf 130855172161606) (lf 990895282651873420)) (node (lf 105016045559963) (lf 1035953271707844708) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070931) (lf 1008922878186094676) (lf 14967070931) (lf 14967070931)) (node (lf 8892402629997261095088) (lf 108861583835156) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1351813) (lf 16980484285) (lf 96768029491236) (lf 1351813)) (node (lf 8412526040113556504708) (lf 837755301926486044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575929) (lf 9297942725255005323292) (lf 4362575929) (lf 4362575929)) (node (lf 59930162274341) (lf 120955675049996) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5570207763) (lf 3326221) (lf 122058944790596) (lf 5570207763)) (node (lf 1062946280693858444) (lf 1116999921246863400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794253) (lf 9298113863140357341214) (lf 1794253) (lf 1794253)) (node (lf 128108608430249) (lf 8559982882616152113166) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 50031738740763) (lf 3260741) (lf 7305793462074738245692) (lf 50031738740763)) (node (lf 134702322458773) (lf 1144021520219095098) (lf 134702322458773) (lf 134702322458773)) (node (lf 8043744303020015894674) (lf 9150539918246993887276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438324271) (lf 6936669407425293664276) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 105014032031887) (lf 3391859) (lf 8560289163674697580624) (lf 105014032031887)) (node (lf 68723570860077) (lf 1144050657881211000) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 9298185950421209350228) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131061) (lf 8707908119275567382548) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13355835527) (lf 17114816703) (lf 8781442902787499622436) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 1080949681804935196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 900825489059872796) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 7674728317161321299980) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 83418980732527781374738436) (lf 3326235) (lf 1802332) (lf 83418980732527781374738436)) (node (lf 855780697969049742) (lf 1008900883859898412) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 9297969753449839362088) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 122055320911886) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946378253) (lf 3375445) (lf 8707854098070271393852) (lf 1946378253)) (node (lf 1564823) (lf 117661167542358) (lf 1564823) (lf 1564823)) (node (lf 134704470204565) (lf 7084387492795500675124) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 8117306064141126238228) (lf 1974385) (lf 1974385))) (node (node (lf 6510092319) (lf 3391869) (lf 8781650099156684619868) (lf 6510092319)) (node (lf 106115557187757) (lf 8486511163792654336024) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 9150666050922397696102) (lf 1826911) (lf 1826911)) (node (lf 9298276040562678857908) (lf 107762474844186) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 548871) (lf 16980599003) (lf 8781496940485470027802) (lf 548871)) (node (lf 55528357437477) (lf 878296495538143256) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 8412471988117571960860) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371950412022486253726) (lf 6936642381429482881036) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1155085) (lf 16980582625) (lf 130852890460196) (lf 1155085)) (node (lf 15637749925) (lf 1008893187278503966) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768159698950) (lf 8855446047466539712540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 127552744914956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230220957885309074) (lf 3326257) (lf 8191237171017337569328) (lf 7822230220957885309074)) (node (lf 11216124835161333661736) (lf 1026927929101942830) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14966972615) (lf 9298167911833444024360) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314408036) (lf 8560172033800502018062) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 103914386186389) (lf 3440993) (lf 8707863109667572662340) (lf 103914386186389)) (node (lf 16711688377) (lf 1117010368419266646) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 9298167921729048674362) (lf 1794139) (lf 1794139)) (node (lf 132507192074417) (lf 8707655917696434176020) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1335443) (lf 14020088513050138345532) (lf 127553684439066) (lf 1335443)) (node (lf 99517413531813) (lf 1134990678310223896) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 9150359765465805717532) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 6936714439023520940044) (lf 15772475619) (lf 15772475619))) (node (node (lf 1171597) (lf 3195139) (lf 130853695766576) (lf 1171597)) (node (lf 103915728511141) (lf 864783496760524840) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 9372062967922403770396) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 8117234003248553295886) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429708439) (lf 3195197) (lf 129754184122416) (lf 14429708439)) (node (lf 1482805) (lf 1144021519816441908) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 7084387488397454164012) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 8191345238716696985614) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080595983) (lf 3309933) (lf 8560289158177139441734) (lf 2080595983)) (node (lf 1126004373065261210) (lf 1117018065000661092) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119067) (lf 1080987069293920352) (lf 16846119067) (lf 16846119067)) (node (lf 1666398940121808978) (lf 8117504222524730900500) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 13221601413) (lf 139104664395965) (lf 114360215797796) (lf 13221601413)) (node (lf 2751782919) (lf 109961632899100) (lf 2751782919) (lf 2751782919)) (node (lf 106115691421873) (lf 900818891990007836) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 130851279847436) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10403094675) (lf 3260687) (lf 114362497499206) (lf 10403094675)) (node (lf 1433647) (lf 783720902490964012) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 9298239963929923944478) (lf 1794255) (lf 1794255)) (node (lf 136904835899561) (lf 7231862345302922264590) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 102815008792731) (lf 3211591) (lf 108864268189756) (lf 102815008792731)) (node (lf 1098979476296204436) (lf 1008911878976176192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 46734814781461) (lf 9298167914032467279916) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567638062) (lf 8117261028144852451348) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122608365592719) (lf 3539315) (lf 8781695128555888640080) (lf 122608365592719)) (node (lf 68723839311925) (lf 7084252369413516525592) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733455517) (lf 9298239993616737894484) (lf 121510733455517) (lf 121510733455517)) (node (lf 7852564565) (lf 6493992588950267789338) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 11342651527) (lf 140204578824415) (lf 8117414159328276348964) (lf 11342651527)) (node (lf 57727649128485) (lf 1134992877333479452) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 954873082634993692) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 8560172032700990390284) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 83418980840616371656237060) (lf 3277089) (lf 1949806) (lf 83418980840616371656237060)) (node (lf 8781505959783715618958) (lf 1080958477897957420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 8855274917277769089064) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 7231916388498450808846) (lf 8255299691) (lf 8255299691))) (node (node (lf 33537051025429) (lf 3359063) (lf 8117459212916736180292) (lf 33537051025429)) (node (lf 4362543157) (lf 131954818244720) (lf 4362543157) (lf 4362543157)) (node (lf 1098995421161226388) (lf 8265006135112823734324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856913489) (lf 96766955749396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6510092313) (lf 3539325) (lf 8707908159957497610334) (lf 6510092313)) (node (lf 103916399665309) (lf 6420178592157042720796) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701855) (lf 9298276037806919712880) (lf 69825498701855) (lf 69825498701855)) (node (lf 206716307144760) (lf 120956614574106) (lf 206716307144760) (lf 206716307144760))))) (node (node (node (node (lf 1106053) (lf 17114816699) (lf 8117450182627737239578) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 864774700667502616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 9297915703657241051164) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338129) (lf 8559955859918876213260) (lf 6510338129) (lf 6510338129))) (node (node (lf 9887652997285959254020) (lf 16980385985) (lf 8707863092075386617892) (lf 9887652997285959254020)) (node (lf 8560118009301034123428) (lf 1080950781316562974) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489772093634) (lf 8486529180390187106332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1071984270166999206) (lf 8707854071681992327180) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1237015) (lf 3473717) (lf 108863462883376) (lf 1237015)) (node (lf 11879702697) (lf 1135014320159031342) (lf 11879702697) (lf 11879702697)) (node (lf 14966972559) (lf 9298185926231953539112) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314358828) (lf 8781541969884674048014) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 121508719730843) (lf 3457381) (lf 8781713136357328388164) (lf 121508719730843)) (node (lf 9150449853405299277976) (lf 1026943873429831776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087635) (lf 9150666026733141884986) (lf 6376087635) (lf 6376087635)) (node (lf 16175177961) (lf 8707709960891962720276) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1409392645) (lf 16980598973) (lf 8707854079378573721626) (lf 1409392645)) (node (lf 125905424130181) (lf 756690508633669660) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325103) (lf 900815593455075356) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 8560027917512914272268) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1712271) (lf 3514795) (lf 120958896275516) (lf 1712271)) (node (lf 130304812916909) (lf 963877533915988008) (lf 130304812916909) (lf 130304812916909)) (node (lf 647235) (lf 8264916051025648255006) (lf 647235) (lf 647235)) (node (lf 132506789404901) (lf 6051225688587089690638) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3825410069) (lf 3375425) (lf 8707854091473201627184) (lf 3825410069)) (node (lf 11363716799950966136852) (lf 1008913531397734458) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107619411) (lf 8265006130714777223212) (lf 6107619411) (lf 6107619411)) (node (lf 9298240007367613317292) (lf 8560289127390813863950) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6375596047) (lf 3309935) (lf 8781713137456840015942) (lf 6375596047)) (node (lf 35738222026805) (lf 1080990367493259366) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 1117018065336205412) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056419) (lf 129752305074196) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1105927) (lf 69827243663455) (lf 129753378816036) (lf 1105927)) (node (lf 11745435815) (lf 963856091493089308) (lf 11745435815) (lf 11745435815)) (node (lf 12953559217) (lf 900822190524940316) (lf 12953559217) (lf 12953559217)) (node (lf 125909316706469) (lf 8191147079233580695564) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161240211) (lf 3227925) (lf 127556637229126) (lf 14161240211)) (node (lf 61026184060943) (lf 837764098019508268) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 8412499016312405999656) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 8191093037137563779086) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120409073901723) (lf 3195211) (lf 114361826410556) (lf 120409073901723)) (node (lf 466967) (lf 1035935129564659776) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 9297969756748374245422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203907735727) (lf 8781343814799604269076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459918) (lf 3424633) (lf 130856648556636) (lf 999903581552459918)) (node (lf 33538661785629) (lf 7084360455804573614104) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 9372081013107238862932) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114389) (lf 7674584209669826576410) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1384601) (lf 1148555359906676926) (lf 8191237164420267802660) (lf 1384601)) (node (lf 10920940896786378440740) (lf 878294296917508126) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1459221259480481796) (lf 1080973872201596956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9003074085041038983332) (lf 8191246158425383026700) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626131) (lf 3309861) (lf 130856648556636) (lf 99516339626131)) (node (lf 35737416622125) (lf 1135001673426501676) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 9298023796645367906344) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 8560081961807954444302) (lf 16846266603) (lf 16846266603))) (node (node (lf 51131384569883) (lf 3490135) (lf 8191291225207982391364) (lf 51131384569883)) (node (lf 4362543145) (lf 139651400097918) (lf 4362543145) (lf 4362543145)) (node (lf 52232641470535) (lf 8855446060660679245876) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129722695729) (lf 114359142055956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1297089473536049176) (lf 3441023) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139100906021021) (lf 7895918118056491204636) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664121374) (lf 78074720927756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712016057) (lf 130852219371546) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 90117) (lf 8389615707) (lf 8560081968405024210970) (lf 90117)) (node (lf 15235063971) (lf 94567328669740) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472877) (lf 9371657643955939688476) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862815) (lf 8190993956846249820172) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1138699) (lf 17114800369) (lf 8781541981979301953572) (lf 1138699)) (node (lf 128104447402149) (lf 837756401438113822) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 8855392004271011168284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365639) (lf 8117504218126684389388) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 117108525703317) (lf 3359023) (lf 130857453863016) (lf 117108525703317)) (node (lf 35737416605737) (lf 837765197531136046) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302181903) (lf 8265096200508301541416) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930667) (lf 103363622961166) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6241361933) (lf 3277149) (lf 129755526299716) (lf 6241361933)) (node (lf 8120639513) (lf 1117009268907638868) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 8412580091001303466042) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312605488242360368) (lf 129752305074196) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1138823) (lf 68727732019293) (lf 108861986488346) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 1008913529116033048) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523358271) (lf 7084324429206577840156) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 6936669403027247153164) (lf 15101321425) (lf 15101321425))) (node (node (lf 9961593097067773902854) (lf 1144052860462170336) (lf 108863462883376) (lf 9961593097067773902854)) (node (lf 33538393350157) (lf 1144001176099864606) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614661) (lf 8855473069064303984668) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243941) (lf 8781713105571002810380) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10268893331) (lf 3424567) (lf 114361021104176) (lf 10268893331)) (node (lf 12953460909) (lf 963877534721294388) (lf 12953460909) (lf 12953460909)) (node (lf 184725470322766) (lf 9298239969427482083368) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507057823917) (lf 8707800029585975410702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 846763051944411276) (lf 3506535) (lf 122059079008326) (lf 846763051944411276)) (node (lf 11585104751533025091610) (lf 1135030264486920288) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853203) (lf 8855446067257749012544) (lf 14832853203) (lf 14832853203)) (node (lf 16175145169) (lf 8191237155624174780436) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 4630814725) (lf 16980549853) (lf 8707908122574102265882) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 878297595318222876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 8486285986010308657180) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 107761535320076) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 114361021612172) (lf 3244301) (lf 114362363281476) (lf 114361021612172)) (node (lf 130304812884109) (lf 1035935127954047016) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328519692063621130) (lf 9298023791147809767454) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132506789404841) (lf 7674539167076483022862) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1269787) (lf 3178821) (lf 8707908134668730171440) (lf 1269787)) (node (lf 103915996881045) (lf 1116999922454822970) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 1135017068803883052) (lf 14698602707) (lf 14698602707)) (node (lf 62129856897071) (lf 6051225691885624573972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86441664369572064459407374) (lf 3457393) (lf 130855843250256) (lf 86441664369572064459407374)) (node (lf 33539064504349) (lf 1135039060579942512) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 1135039060915486832) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389599349) (lf 8781641052375011262484) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1237127) (lf 14093884496544365527102) (lf 8117360116132747804708) (lf 1237127)) (node (lf 11745419399) (lf 1026927927893983260) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 9150422815860589019164) (lf 581699) (lf 581699)) (node (lf 134705812644005) (lf 8117414146134136815628) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 46732801155093) (lf 3162395) (lf 127557308317776) (lf 46732801155093)) (node (lf 131403519221903) (lf 954870334929666092) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432133) (lf 8412526037910170271784) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579047833768) (lf 114358739402766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 8043618172539877081226) (lf 3260753) (lf 130854501072956) (lf 8043618172539877081226)) (node (lf 1515687) (lf 1135014321366990912) (lf 1515687) (lf 1515687)) (node (lf 134705007206597) (lf 8855446057362144362542) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762365821102) (lf 7305649324896429572116) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6509813789) (lf 3187075) (lf 130857453863016) (lf 6509813789)) (node (lf 95509714816837451367415836) (lf 8265006119719660945432) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976811278492) (lf 9150621013826612281444) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16443547861) (lf 8781388854094412939290) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 90119) (lf 8255135803) (lf 103364428267546) (lf 90119)) (node (lf 55528088969251) (lf 756688309610414104) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971869) (lf 900812294920142876) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 5682263784414951669772) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1155211) (lf 17114734785) (lf 122056797306916) (lf 1155211)) (node (lf 128104984289445) (lf 109964250300446) (lf 128104984289445) (lf 128104984289445)) (node (lf 12027664488512300269574) (lf 8265105201110486532124) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643271) (lf 8781587004781436207116) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136348821) (lf 3178801) (lf 7305793455477668479024) (lf 117110136348821)) (node (lf 11215908654132681343016) (lf 954870335063883822) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448519) (lf 9371900844932887904296) (lf 14027448519) (lf 14027448519)) (node (lf 62129722662957) (lf 107761669537806) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51131384569877) (lf 3211615) (lf 8707854102468317904964) (lf 51131384569877)) (node (lf 16711622837) (lf 1008923977362178134) (lf 16711622837) (lf 16711622837)) (node (lf 118211594469526) (lf 8855392020763685584954) (lf 118211594469526) (lf 118211594469526)) (node (lf 132507192107217) (lf 8117360107336654782484) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1204363) (lf 14020088513050675347548) (lf 8707800036183045177370) (lf 1204363)) (node (lf 99517413499043) (lf 1080971123154092056) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228243487) (lf 8412490002516081475612) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 8559982881516640485388) (lf 15504023779) (lf 15504023779))) (node (node (lf 11745353871) (lf 1144050660901912768) (lf 122057602613296) (lf 11745353871)) (node (lf 59927477723173) (lf 783718703467708456) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399367) (lf 9298239962830412316700) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 7231790287708884205582) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671546515) (lf 3391803) (lf 120958090969136) (lf 10671546515)) (node (lf 16174686377) (lf 1080971125033140276) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 7084360466799689891884) (lf 16174948557) (lf 16174948557)) (node (lf 130307497500845) (lf 127552879132686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 990895282651824268) (lf 3195245) (lf 8191345269503022563398) (lf 990895282651824268)) (node (lf 138001394393243) (lf 1080989264223535204) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846151899) (lf 1026937276695609428) (lf 16846151899) (lf 16846151899)) (node (lf 1007733) (lf 8117459186528457113620) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1613957) (lf 16980353213) (lf 103365099356196) (lf 1613957)) (node (lf 8412526040113757855876) (lf 878304192388087836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362575921) (lf 9371729701549977747484) (lf 4362575921) (lf 4362575921)) (node (lf 64328208785445) (lf 122055186694156) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1812127763) (lf 3162383) (lf 127556503011396) (lf 1812127763)) (node (lf 1062952877965025420) (lf 1135014319756378152) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925325) (lf 8486511167091189219358) (lf 1925325) (lf 1925325)) (node (lf 132506789388489) (lf 90169483231246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 85232590831888008332066826) (lf 3293509) (lf 107764756545596) (lf 85232590831888008332066826)) (node (lf 846777897163456660) (lf 109964250579008) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 7231817312605183361044) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122606218076303) (lf 3424627) (lf 8707863116264642429008) (lf 122606218076303)) (node (lf 68723570860061) (lf 1144052853146370172) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 8855473099850629562452) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566565) (lf 8781695095570539806740) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13355901063) (lf 17114718431) (lf 7231970443788607258660) (lf 13355901063)) (node (lf 1384489) (lf 1080971123422527516) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 7822284264148849655836) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 107761535320076) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 83418980840616371656237074) (lf 3490079) (lf 1818718) (lf 83418980840616371656237074)) (node (lf 1071961176731410598) (lf 1008913530458210348) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480325) (lf 7084387486198430908456) (lf 15906480325) (lf 15906480325)) (node (lf 7315742819) (lf 127552879132686) (lf 7315742819) (lf 7315742819))) (node (node (lf 4093878299) (lf 3391829) (lf 8781641074365243818044) (lf 4093878299)) (node (lf 1368215) (lf 123158725681248) (lf 1368215) (lf 1368215)) (node (lf 1098999269653364932) (lf 8264979113515059462196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946281) (lf 8191093040436098662420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4362313753) (lf 3416479) (lf 8707908158857985982556) (lf 4362313753)) (node (lf 106115557187741) (lf 8855446045267516456984) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690034719) (lf 9298240003512342544486) (lf 53332690034719) (lf 53332690034719)) (node (lf 2039929) (lf 108861986488346) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286739) (lf 16980598971) (lf 7305793443383040573466) (lf 286739)) (node (lf 55528894308389) (lf 878297595049787416) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 8486258964412544385052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297))) (node (node (lf 1206980094170578948) (lf 16980582593) (lf 8191345250811324891172) (lf 1206980094170578948)) (node (lf 12416589993) (lf 1008913529518686238) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 9150593952646429409308) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 129751768203276) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230218758660702340) (lf 3375413) (lf 8560172052492199690288) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 1080959577409585198) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 8486529186987256873000) (lf 16040714439) (lf 16040714439)) (node (lf 13429734148749317144620) (lf 8707745986390446866446) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 121506572230805) (lf 3490145) (lf 8781650085962545086532) (lf 121506572230805)) (node (lf 12416524441) (lf 1135024766928781398) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 8855464078357723643962) (lf 6376104027) (lf 6376104027)) (node (lf 16175194321) (lf 8781442893991406600212) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1597587) (lf 14020088509751603462204) (lf 129752707727386) (lf 1597587)) (node (lf 95119098552453) (lf 1135014318682636312) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 9297933718055750565916) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 7231862344203410636812) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879440525) (lf 3227907) (lf 107764756545596) (lf 11879440525)) (node (lf 97318390243469) (lf 878307491728326696) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 9372080982320913285148) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 8191020979543525720078) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429642887) (lf 3277117) (lf 130853695766576) (lf 14429642887)) (node (lf 31339638464533) (lf 878307492936286266) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906966728) (lf 7822257251347178405932) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8855504637150434525356) (lf 8560280120191559106574) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6375596059) (lf 3342701) (lf 8781650087062056714310) (lf 6375596059)) (node (lf 137451571470490) (lf 1135032459752079460) (lf 137451571470490) (lf 137451571470490)) (node (lf 1810525) (lf 1135030264822464608) (lf 1810525) (lf 1810525)) (node (lf 2056437) (lf 120956211920916) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11074183301) (lf 139104127525053) (lf 1343524) (lf 11074183301)) (node (lf 6912548903) (lf 109964250284060) (lf 6912548903) (lf 6912548903)) (node (lf 12953575613) (lf 8264952078723155656732) (lf 12953575613) (lf 12953575613)) (node (lf 128108474425509) (lf 6936768482219049484300) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14161191059) (lf 3293455) (lf 1622086) (lf 14161191059)) (node (lf 26941189316623) (lf 878297596391964716) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925327) (lf 9372080983420424912926) (lf 1925327) (lf 1925327)) (node (lf 128108474212521) (lf 7305649321597894688782) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 120407194837147) (lf 3227975) (lf 8117459208518689669180) (lf 120407194837147)) (node (lf 1098981675319459988) (lf 1008913531800387648) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327672045637) (lf 9372080991117006307372) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192090855) (lf 8191048004439824875540) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 855771350710796430) (lf 3252619) (lf 122060555403356) (lf 855771350710796430)) (node (lf 35738221912093) (lf 8264843990133075312664) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928845) (lf 9372026969911710318676) (lf 123709890928845) (lf 123709890928845)) (node (lf 7852433461) (lf 6936714446720102334490) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13490135175) (lf 140204578824383) (lf 8781496945983028166692) (lf 13490135175)) (node (lf 57728185999397) (lf 1135014318951071772) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042021381) (lf 1008916278163537948) (lf 55531042021381) (lf 55531042021381)) (node (lf 8707908163813707907236) (lf 8707745985290935238668) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 86321931657363) (lf 3326241) (lf 122060555403356) (lf 86321931657363)) (node (lf 1071961176664227982) (lf 1080971124496269356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480269) (lf 9150422822457658785832) (lf 15906480269) (lf 15906480269)) (node (lf 13355992209000642732130) (lf 96766553096206) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 51129237069845) (lf 3408215) (lf 8560181070686570725444) (lf 51129237069845)) (node (lf 3825639465) (lf 131954818703472) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 8412580087702768582708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 103364025614356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1297071879068287000) (lf 3359103) (lf 8781695136252470034526) (lf 1297071879068287000)) (node (lf 139100906021045) (lf 6862900449926877265948) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451359) (lf 9372081028500401651824) (lf 69825364451359) (lf 69825364451359)) (node (lf 1693419988130267192) (lf 122056126218266) (lf 1693419988130267192) (lf 1693419988130267192))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 8191237158922709663770) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 878307490654584856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 9371702679952213475356) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 8707529812508821061644) (lf 6510321745) (lf 6510321745))) (node (node (lf 11611119757) (lf 16712081633) (lf 8781650068370359042084) (lf 11611119757)) (node (lf 1417261) (lf 1080971123556745246) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 8855464061865049227292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044962122311188646) (lf 8560289126291302236172) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 2080579607) (lf 3506485) (lf 8117459201921619902512) (lf 2080579607)) (node (lf 12953460911) (lf 878304193998700596) (lf 12953460911) (lf 12953460911)) (node (lf 16040714383) (lf 8855473075661373751336) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091627) (lf 114358739402766) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 103914386137229) (lf 3359079) (lf 114362497499206) (lf 103914386137229)) (node (lf 1531963) (lf 1080987065200279648) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 9298239979323086733370) (lf 6376087579) (lf 6376087579)) (node (lf 132507057856721) (lf 8781496937186935144468) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483134469) (lf 139105067180253) (lf 8781641055673546145818) (lf 2483134469)) (node (lf 99517413499013) (lf 878294296783290396) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325087) (lf 7822203199355556839452) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 8707601870102859120652) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1450125) (lf 3547567) (lf 127555966140476) (lf 1450125)) (node (lf 130304007577741) (lf 1008898684836642856) (lf 130304007577741) (lf 130304007577741)) (node (lf 745551) (lf 8412490003615593103390) (lf 745551) (lf 745551)) (node (lf 136904835916005) (lf 84671925010446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1261038683667218452) (lf 3408193) (lf 8781641067768174051376) (lf 1261038683667218452)) (node (lf 11363716797751741415444) (lf 1026922978950807610) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6107586579) (lf 9298023798844391161900) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 8781650056275731136526) (lf 1957999) (lf 1957999))) (node (node (lf 17044242358287) (lf 3342703) (lf 120960238452816) (lf 17044242358287)) (node (lf 35738222026797) (lf 1117019164512288870) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 1135032463845720164) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1543626759) (lf 1720444884832075870) (lf 130852890460196) (lf 1543626759)) (node (lf 11342766215) (lf 963877533110681628) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 7822257242551085383708) (lf 12953526449) (lf 12953526449)) (node (lf 134706081112293) (lf 8560081960708442816524) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 945840594210685075) (lf 3277077) (lf 129755660517446) (lf 945840594210685075)) (node (lf 11142328850567662002214) (lf 878304193461829676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925339) (lf 9150368779262130241576) (lf 1925339) (lf 1925339)) (node (lf 9150666052579048063176) (lf 8707601871202370748430) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6862900449933387776138) (lf 3342667) (lf 120958896275516) (lf 6862900449933387776138)) (node (lf 516135) (lf 1080969473014235200) (lf 516135) (lf 516135)) (node (lf 12544308438262509879316) (lf 9150422825756193669166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773452463) (lf 90169885884436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552427150) (lf 3449251) (lf 127558247841886) (lf 999903581552427150)) (node (lf 68723570810925) (lf 8855247886883911794712) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 9298185957018279116896) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114357) (lf 90170288537626) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1646745) (lf 17114833145) (lf 8707745998485074772004) (lf 1646745)) (node (lf 10920940896786848227366) (lf 774706006654812190) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 11953940565910645915652) (lf 1117002669220626460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 8560181039900245147660) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670547) (lf 3375401) (lf 127558247841886) (lf 117108525670547)) (node (lf 62125695688749) (lf 1135014320024813612) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747535) (lf 1026930677478359080) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 8707655914397899292686) (lf 16040943843) (lf 16040943843))) (node (node (lf 1946329101) (lf 3539287) (lf 8560226106682844512324) (lf 1946329101)) (node (lf 4362543129) (lf 1008922877850550356) (lf 4362543129) (lf 4362543129)) (node (lf 1540282755446358038) (lf 9298167918430513791028) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 62129722499121) (lf 1212436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1297089473536032792) (lf 3473791) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 106115557138605) (lf 8264852999531353325596) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025195679) (lf 6936615359831718608908) (lf 123710025195679) (lf 123710025195679)) (node (lf 136905574121656) (lf 6936768489915630878746) (lf 136905574121656) (lf 136905574121656)))))) (node (node (node (node (node (lf 155653) (lf 8389615675) (lf 8707655920994969059354) (lf 155653)) (node (lf 15235080355) (lf 702645114081869848) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472861) (lf 6346436651858344083484) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 8559928838321111941132) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 106507) (lf 17114800353) (lf 114360215797796) (lf 106507)) (node (lf 11879653543) (lf 878304192522305566) (lf 11879653543) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 9150539909450900865052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208364209916567371814) (lf 8191291194421656813580) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 99516071190661) (lf 3408175) (lf 130857722298476) (lf 99516071190661)) (node (lf 62125695672361) (lf 878307492130979886) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449862223) (lf 8486457129393218813992) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 8117414147233648443406) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6241624093) (lf 3293533) (lf 130855037943876) (lf 6241624093)) (node (lf 12953526453) (lf 1135023663659057236) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 8855301948771138011194) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312604388730732592) (lf 130851816718356) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1204359) (lf 68727732019261) (lf 8117459189826991996954) (lf 1204359)) (node (lf 95119098552483) (lf 1026904287253135384) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341807) (lf 900814493943431196) (lf 4228341807) (lf 4228341807)) (node (lf 15101305041) (lf 7674539165976971395084) (lf 15101305041) (lf 15101305041))) (node (node (lf 9961593105863866925062) (lf 1144052860462170304) (lf 114361021104176) (lf 9961593105863866925062)) (node (lf 59927477755949) (lf 1144021518340046878) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147973) (lf 9150620974244193681436) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 6051198666989325418510) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671562903) (lf 3473719) (lf 8560226095687728234544) (lf 10671562903)) (node (lf 132504104607917) (lf 1008913530995081268) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890756686) (lf 9298275998224501112872) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057627309) (lf 8781587005880947834894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 990878240020267148) (lf 3309929) (lf 127556637229126) (lf 990878240020267148)) (node (lf 1414197357230645274) (lf 1144037463741677664) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 16846135515) (lf 9298167925027583557696) (lf 16846135515) (lf 16846135515)) (node (lf 16175145137) (lf 8560172037099036901396) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1155205) (lf 16980549821) (lf 8781695098869074690074) (lf 1155205)) (node (lf 8412490009117514285188) (lf 810733704162213916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 8855220867485170778140) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 114358605185036) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1204243) (lf 3260685) (lf 1605700) (lf 1204243)) (node (lf 846773498580074636) (lf 1080956278874701864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 8265096195010743402526) (lf 1695949) (lf 1695949)) (node (lf 136904835915977) (lf 84671925010446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 32437673631771) (lf 3195205) (lf 8781695110963702595632) (lf 32437673631771)) (node (lf 134702859460773) (lf 1135009370007896122) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 8265096202707324796972) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 84672327663636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421577519247) (lf 3482023) (lf 8191345275000580702288) (lf 87421577519247)) (node (lf 68723570860085) (lf 1144046259834699888) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 8412724220483030745172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131109) (lf 8560289130689348747284) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1368199) (lf 17114816751) (lf 8191147092427720228900) (lf 1368199)) (node (lf 15503581351) (lf 1035913685531148316) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 9297996768450533867548) (lf 680003) (lf 680003)) (node (lf 128108474179749) (lf 8560136003903971360780) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 46732801187861) (lf 3195163) (lf 129756331606096) (lf 46732801187861)) (node (lf 131403384938639) (lf 963864887586111532) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771277) (lf 8855247895680004816936) (lf 14832771277) (lf 14832771277)) (node (lf 9150666052578913616040) (lf 1163278) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1286173) (lf 3293521) (lf 8191345264005464424508) (lf 1286173)) (node (lf 1515671) (lf 1144021520621748288) (lf 1515671) (lf 1515671)) (node (lf 121510330671253) (lf 9298276001523035996206) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762097385646) (lf 7674584206371291693076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362330137) (lf 3219847) (lf 130857722298476) (lf 4362330137)) (node (lf 95509714830349899516968988) (lf 8855301930079440338968) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298154428528259072156) (lf 9150666049822886068324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16443547829) (lf 96767358402586) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 155655) (lf 17114833147) (lf 8117414153830718210074) (lf 155655)) (node (lf 55528894275619) (lf 878294296514854936) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905906333) (lf 7822176177757792567324) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 6051198665889813790732) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1171595) (lf 17114603713) (lf 127554355527716) (lf 1171595)) (node (lf 12416524453) (lf 954870333990141982) (lf 12416524453) (lf 12416524453)) (node (lf 12027736546106338197510) (lf 9371909845535072895004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 120955675049996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6641530511650192507012) (lf 3211569) (lf 107763951239216) (lf 6641530511650192507012)) (node (lf 11216124826914795126824) (lf 963877534318641198) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14966989007) (lf 8855446054063609479208) (lf 14966989007) (lf 14966989007)) (node (lf 68727060930605) (lf 8117450176030667472910) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51131384569869) (lf 3318163) (lf 8781641078763290329156) (lf 51131384569869)) (node (lf 12953526441) (lf 1026938375871692886) (lf 12953526441) (lf 12953526441)) (node (lf 122060220711062) (lf 9150539925943575281722) (lf 122060220711062) (lf 122060220711062)) (node (lf 132507192107185) (lf 8191147083631627206676) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335435) (lf 14020088513050675347516) (lf 120956614574106) (lf 1335435)) (node (lf 125905692565667) (lf 1116976279800709144) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341871) (lf 8486276978811053899804) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 8707556834106585333772) (lf 15772459235) (lf 15772459235))) (node (node (lf 13892837519) (lf 1135043461647171776) (lf 127555160834096) (lf 13892837519)) (node (lf 59926403915789) (lf 878300894658461736) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 9372026939125384740892) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 7674512145478718750734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429642899) (lf 3440955) (lf 122057602613296) (lf 14429642899)) (node (lf 16174817457) (lf 1116999922052169780) (lf 16174817457) (lf 16174817457)) (node (lf 15101206729) (lf 8264952087519248678956) (lf 15101206729) (lf 15101206729)) (node (lf 139104127393965) (lf 129751902421006) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302559) (lf 3244397) (lf 8560280150977884684358) (lf 1302559)) (node (lf 104466222637210) (lf 1080989267981631588) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070875) (lf 1080980472224153684) (lf 14967070875) (lf 14967070875)) (node (lf 1007715) (lf 8560181044298291658772) (lf 1007715) (lf 1007715)))) (node (node (node (lf 10000375941) (lf 139104664527069) (lf 107763145932836) (lf 10000375941)) (node (lf 1368103) (lf 864776899690758172) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 6862999529118679597084) (lf 4362543153) (lf 4362543153)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5570256915) (lf 3211535) (lf 129755526299716) (lf 5570256915)) (node (lf 1062952877763625100) (lf 1144006673658003496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 8855446048566051340318) (lf 1679499) (lf 1679499)) (node (lf 132506789388457) (lf 6493992582353198022670) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 85232590957989897477251082) (lf 3342661) (lf 8560172059089269456956) (lf 85232590957989897477251082)) (node (lf 1098981675520925860) (lf 954870336271843392) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995625029) (lf 9371900847131911159852) (lf 51132995625029) (lf 51132995625029)) (node (lf 110621361578709332567834702) (lf 7674539170375017906196) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 122608365592731) (lf 3473779) (lf 8781650092559614853200) (lf 122608365592731)) (node (lf 35738221977645) (lf 1144052856904466556) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890978005) (lf 9150621005030519259220) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566549) (lf 8781713109969049321492) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13356032135) (lf 17114718399) (lf 7305757420083579682852) (lf 13356032135)) (node (lf 26940786663461) (lf 1116978478823964700) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 8265006121918684200988) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 8117450174931155845132) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 83418980840614172431630340) (lf 3178785) (lf 1900648) (lf 83418980840614172431630340)) (node (lf 1071953480082833550) (lf 1026915282369413164) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758931085) (lf 7822257249148155150376) (lf 13758931085) (lf 13758931085)) (node (lf 8255283307) (lf 129751902421006) (lf 8255283307) (lf 8255283307))) (node (node (lf 6241361947) (lf 3490133) (lf 8781695117560772362300) (lf 6241361947)) (node (lf 104465954029718) (lf 125357748936804) (lf 104465954029718) (lf 104465954029718)) (node (lf 990909030104334484) (lf 9297996781644673400884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856946257) (lf 8707601874500905631764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6509797401) (lf 3441021) (lf 8781695135152958406748) (lf 6509797401)) (node (lf 139101174472891) (lf 9298239960631389061144) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 206716307144808) (lf 114359544709146) (lf 206716307144808) (lf 206716307144808))))) (node (node (node (node (lf 548883) (lf 17114816747) (lf 7674728324857902694426) (lf 548883)) (node (lf 55528088969221) (lf 878300893584719896) (lf 55528088969221) (lf 55528088969221)) (node (lf 9298023808194401632412) (lf 8855193845887406506012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051153) (lf 81373255860236) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1206988890263601156) (lf 16980517089) (lf 8707854084876131860516) (lf 1206988890263601156)) (node (lf 15637815465) (lf 1026907585788018718) (lf 15637815465) (lf 15637815465)) (node (lf 127007083520135) (lf 9298167905236374257692) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407143297191) (lf 130851279847436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 8707746005082144538672) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 1080971124630487086) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893165199) (lf 8855464068462118993960) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314407980) (lf 8781532962685419290638) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 103914386186381) (lf 3514795) (lf 8707908145663846449220) (lf 103914386186381)) (node (lf 16711622825) (lf 1144031966183538774) (lf 16711622825) (lf 16711622825)) (node (lf 8255152219) (lf 9298185936127558189114) (lf 8255152219) (lf 8255152219)) (node (lf 16175194289) (lf 103364025614356) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597603) (lf 16980599021) (lf 130852219371546) (lf 1597603)) (node (lf 125905692598437) (lf 711654512359882780) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 9371720694350722990108) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 90169349013516) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026924173) (lf 3252619) (lf 108864268189756) (lf 14026924173)) (node (lf 130304007577765) (lf 109964250382376) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 8264898036627138740254) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 8707529813608332689422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7895918115861830975622) (lf 3309885) (lf 8191345257408394657840) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 109964250529850) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 8412553061706957799468) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 8707854072781503954958) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080563215) (lf 3162479) (lf 8707908146763358076998) (lf 2080563215)) (node (lf 137451705688218) (lf 1135032463510175844) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332555817045) (lf 1035953272043389028) (lf 53332555817045) (lf 53332555817045)) (node (lf 2007267) (lf 122055723565076) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221666949) (lf 9335178535360133824700) (lf 120957285662756) (lf 13221666949)) (node (lf 6912598055) (lf 954848892238331932) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 9297969746852769595420) (lf 12953575601) (lf 12953575601)) (node (lf 130307497681093) (lf 96766418878476) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10403111059) (lf 3326223) (lf 120959567364166) (lf 10403111059)) (node (lf 34637904994319) (lf 810742500255236140) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695883) (lf 7822194198753371848744) (lf 1695883) (lf 1695883)) (node (lf 136905372803273) (lf 90169483231246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 102814874558611) (lf 3342663) (lf 8560181066288524214332) (lf 102814874558611)) (node (lf 516153) (lf 1026926277485690944) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 6862999539014284247086) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735787) (lf 8559982885914686996500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 999886538786652302) (lf 3375481) (lf 127558113624156) (lf 999886538786652302)) (node (lf 68723839311917) (lf 9297870665461944008728) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 9298276022413756923988) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980582645) (lf 7231862351899992031258) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1253509) (lf 140204578693311) (lf 107763145932836) (lf 1253509)) (node (lf 89464347826477860678582308) (lf 1144000076588236828) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1459221260487139394) (lf 1026930676673052700) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9003056068993060733092) (lf 108861046964236) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 99516071190675) (lf 3195173) (lf 127558113624156) (lf 99516071190675)) (node (lf 1450033) (lf 1116987274916986924) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9297996775047603634216) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 8117360104038119899150) (lf 16040960235) (lf 16040960235))) (node (node (lf 33537051025421) (lf 3424599) (lf 114362363281476) (lf 33537051025421)) (node (lf 3825639449) (lf 136352865214584) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653250196) (lf 8855301945472603127860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 62129856716849) (lf 107762072190996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1297089471254331416) (lf 3383707) (lf 8781713150650979549278) (lf 1297089471254331416)) (node (lf 103916399599773) (lf 900806797361922076) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825364418591) (lf 5460875833932270125068) (lf 69825364418591) (lf 69825364418591)) (node (lf 206716307046456) (lf 127553684439066) (lf 206716307046456) (lf 206716307046456))))) (node (node (node (node (lf 1204357) (lf 16846119099) (lf 8560172040397571784730) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 109964250251288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592315) (lf 6420241642551826022428) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457348688) (lf 6051225687487578062860) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7527046286980775231620) (lf 16712081601) (lf 8781713118765142343716) (lf 7527046286980775231620)) (node (lf 33538393350181) (lf 1116999920575774750) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 9150611967044938924060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071984270166769830) (lf 8707863078881247084556) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1677910023) (lf 3522869) (lf 8191246178216592326704) (lf 1677910023)) (node (lf 16174686383) (lf 878307492533633076) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9150620980841263448104) (lf 1712209) (lf 1712209)) (node (lf 139104127639781) (lf 8117504219226196017166) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121506572181645) (lf 3408231) (lf 8191291226307494019142) (lf 121506572181645)) (node (lf 34638710399003) (lf 1080987068958376032) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107586587) (lf 9298276008120105762874) (lf 6107586587) (lf 6107586587)) (node (lf 132507057856689) (lf 7305793440084505690132) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630618117) (lf 139105067180221) (lf 8560289133987883630618) (lf 4630618117)) (node (lf 125906229502117) (lf 774704907143184412) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 7895990175650529263644) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 8781388846397831544844) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1712269) (lf 3383707) (lf 129754989428796) (lf 1712269)) (node (lf 103915460010125) (lf 1008913530189774888) (lf 103915460010125) (lf 103915460010125)) (node (lf 876623) (lf 9297942726354516951070) (lf 876623) (lf 876623)) (node (lf 128108608659657) (lf 6493947546356924235790) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893333) (lf 3440961) (lf 8560289146082511536176) (lf 10268893333)) (node (lf 103916265447589) (lf 1026927929907249210) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 9371810775139363586092) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574827) (lf 8707908115977032499214) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 52228882915351) (lf 3375473) (lf 122059750096976) (lf 52228882915351)) (node (lf 35738222026781) (lf 1135033563021803622) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 1080990367828803686) (lf 53332555767837) (lf 53332555767837)) (node (lf 1859795) (lf 8191345242015231868948) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2617368583) (lf 1720444884832075838) (lf 7231916400593078714404) (lf 2617368583)) (node (lf 15503532199) (lf 1008892087766876188) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 8264979100320919928860) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307766132933) (lf 8707655913298387664908) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1220629) (lf 3375385) (lf 1704016) (lf 1220629)) (node (lf 11142328850567594819598) (lf 864785695783780396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794187) (lf 9297942731852075089960) (lf 1794187) (lf 1794187)) (node (lf 9150666052579048063144) (lf 96766553096206) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 8043492070650799079562) (lf 3178833) (lf 122058407919676) (lf 8043492070650799079562)) (node (lf 516119) (lf 1080971125838446656) (lf 516119) (lf 516119)) (node (lf 121510330785989) (lf 9297996778346138517550) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762366017742) (lf 6493992585651732906004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8191210140077751713934) (lf 3473785) (lf 129757271130206) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 9150395792063801491480) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 9150666047623862812768) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980549861) (lf 8117306067439661121562) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1646761) (lf 17114833137) (lf 8781532974780047196196) (lf 1646761)) (node (lf 10920940896786848227364) (lf 878296495940796446) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 125908377215173) (lf 1135017067730141212) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482311) (lf 8707754992490189996044) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117110136283283) (lf 3408169) (lf 129757271130206) (lf 117110136283283)) (node (lf 35737416622121) (lf 1144008872681259052) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465167) (lf 1035937876733116456) (lf 5436465167) (lf 5436465167)) (node (lf 16846282987) (lf 8781442890692871716878) (lf 16846282987) (lf 16846282987))) (node (node (lf 4093878293) (lf 3490139) (lf 120959433146436) (lf 4093878293)) (node (lf 8120705081) (lf 1026937272601968724) (lf 8120705081) (lf 8120705081)) (node (lf 1540278906820018198) (lf 8855464075059188760628) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 62129454063665) (lf 120956211920916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1335331) (lf 3506559) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 8412426952121298173980) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862871) (lf 7231763265011608305676) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 96767358402586) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 286725) (lf 8523833435) (lf 8781442897289941483546) (lf 286725)) (node (lf 124255955353763) (lf 878287699444989976) (lf 124255955353763) (lf 124255955353763)) (node (lf 103915996946589) (lf 6420223628153316507676) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 8707502790911056789516) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 122891) (lf 17114800321) (lf 8117504231320823922724) (lf 122891)) (node (lf 101716705222821) (lf 864777999202385950) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172895966150788) (lf 9298113862040845713436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208337187768711561254) (lf 8560226075896518934540) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 117108257235077) (lf 3440943) (lf 103365904662576) (lf 117108257235077)) (node (lf 62126769446957) (lf 109962840858670) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989263) (lf 8855392010868080934952) (lf 6375989263) (lf 6375989263)) (node (lf 68726792478765) (lf 8560136005003482988558) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 33537050976269) (lf 3342685) (lf 8191345268403510935620) (lf 33537050976269)) (node (lf 12416622761) (lf 1135023667417153620) (lf 12416622761) (lf 12416622761)) (node (lf 122060220809414) (lf 9298023806540972556346) (lf 122060220809414) (lf 122060220809414)) (node (lf 132507192107241) (lf 7231916391796985692180) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1335431) (lf 68727329366109) (lf 114359544709146) (lf 1335431)) (node (lf 99517145063587) (lf 1026927927625547800) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 7822194192156302082076) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095056) (lf 84671790792716) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9961593105864873598986) (lf 1144052860462039232) (lf 1441840) (lf 9961593105864873598986)) (node (lf 59926672416781) (lf 774711504212951080) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 9298194926834138529820) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 81373390077966) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893319) (lf 3522871) (lf 8707800048277673082928) (lf 10268893319)) (node (lf 16174686381) (lf 1026919680415924276) (lf 16174686381) (lf 16174686381)) (node (lf 184725470445649) (lf 9372080988917983051816) (lf 184725470445649) (lf 184725470445649)) (node (lf 139104127590605) (lf 120955809267726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 990895282651873428) (lf 3391851) (lf 129755660517446) (lf 990895282651873428)) (node (lf 1414197357364863002) (lf 1035953267949748324) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 14832853147) (lf 9298239982621621616704) (lf 14832853147) (lf 14832853147)) (node (lf 16174948529) (lf 8781532965983954173972) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1220741) (lf 16980484317) (lf 8781713113267584204826) (lf 1220741)) (node (lf 8412526037914533249156) (lf 878300893853155356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592305) (lf 9150368772665060474908) (lf 4362592305) (lf 4362592305)) (node (lf 64328745918501) (lf 1146892) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1812111379) (lf 3293453) (lf 120959433146436) (lf 1812111379)) (node (lf 1062952877965025444) (lf 1080971124227833896) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679555) (lf 8855392005370522796062) (lf 1679555) (lf 1679555)) (node (lf 136904835915945) (lf 8191048001141289992206) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 32437673615379) (lf 3227973) (lf 8781713125362212110384) (lf 32437673615379)) (node (lf 134702859460757) (lf 1135014320964337722) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569875) (lf 8412670155297269645356) (lf 14698569875) (lf 14698569875)) (node (lf 61030076833839) (lf 6493947549655459119124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 122606218076311) (lf 3359091) (lf 8781641085360360095824) (lf 122606218076311)) (node (lf 33539064438813) (lf 1135043458626453624) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 9298167936022699835476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131093) (lf 8707863083279293595668) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1630343) (lf 17114816735) (lf 8707655926492527198244) (lf 1630343)) (node (lf 15503515783) (lf 1035935127148740636) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 9371783744745506291740) (lf 811075) (lf 811075)) (node (lf 134706081079493) (lf 7305793435686459179020) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 83417800140907063963435012) (lf 3277083) (lf 130855843250256) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 963877534184423468) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906513101) (lf 9150395800859894513704) (lf 15906513101) (lf 15906513101)) (node (lf 1925227) (lf 120955809267726) (lf 1925227) (lf 1925227))) (node (node (lf 1946378261) (lf 3342673) (lf 8560280145480326545468) (lf 1946378261)) (node (lf 1564839) (lf 116561655914580) (lf 1564839) (lf 1564839)) (node (lf 134705007206549) (lf 9372080992216517935150) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372022478413690945710) (lf 90169885884436) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509813785) (lf 3375485) (lf 8560289170271767347292) (lf 6509813785)) (node (lf 106115557187765) (lf 9298023787849274884120) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976408625308) (lf 9298240002412830916708) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16443416757) (lf 103364428267546) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 286727) (lf 16980599019) (lf 8560136011600552755226) (lf 286727)) (node (lf 29140078370853) (lf 774702708119928856) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 8264898035527627112476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918370892693662) (lf 81373255860236) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1269899) (lf 16980582641) (lf 129753378816036) (lf 1269899)) (node (lf 128105521160357) (lf 963877533244899358) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504384708614) (lf 8412724189696705167388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 122055186694156) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 8117450194722365145136) (lf 7822122132367603810436)) (node (lf 11216124835161333678124) (lf 1026916381881040942) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040730831) (lf 9150593959243499175976) (lf 16040730831) (lf 16040730831)) (node (lf 68726792429613) (lf 8191237152325639897102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86322065875085) (lf 3342687) (lf 8560289157077627813956) (lf 86322065875085)) (node (lf 12953526425) (lf 1080981571400237142) (lf 12953526425) (lf 12953526425)) (node (lf 999917328870719638) (lf 9298113878533520130106) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16175194345) (lf 8560081965106489327636) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597579) (lf 14020088513050675216444) (lf 122056126218266) (lf 1597579)) (node (lf 125906229436579) (lf 1116999920173121560) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 8855211860285916020764) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 90169349013516) (lf 15369789603) (lf 15369789603))) (node (node (lf 7600842271574514024582) (lf 3162371) (lf 129754184122416) (lf 7600842271574514024582)) (node (lf 59927477723149) (lf 878304193193394216) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035269) (lf 9298275991627431346204) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 81373390077966) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671546503) (lf 3522875) (lf 127555160834096) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 1135014320561684532) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16174948553) (lf 9297969755648862617644) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167116) (lf 130851414065166) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080595991) (lf 3260781) (lf 8781641079862801956934) (lf 2080595991)) (node (lf 137451705696443) (lf 1117018061242564708) (lf 137451705696443) (lf 137451705696443)) (node (lf 14698569883) (lf 1135023667752697940) (lf 14698569883) (lf 14698569883)) (node (lf 1007699) (lf 114359142055956) (lf 1007699) (lf 1007699)))) (node (node (node (lf 11074117765) (lf 139104664527037) (lf 108862657576996) (lf 11074117765)) (node (lf 3154452519) (lf 878307490923020316) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568176) (lf 7084360458003596869660) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130307766132963) (lf 129751768203276) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10134659219) (lf 3244303) (lf 130855037943876) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 1144021519011135528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695939) (lf 9298194927933650157598) (lf 1695939) (lf 1695939)) (node (lf 136904835899593) (lf 6936714440123032567822) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 85232590957988797898440714) (lf 3162439) (lf 8781532987974186729532) (lf 85232590957988797898440714)) (node (lf 1098981675520925844) (lf 963877535526600768) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995624981) (lf 8855446056262632734764) (lf 51132995624981) (lf 51132995624981)) (node (lf 110620845065368920025317422) (lf 84672327663636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 122606218043535) (lf 3506547) (lf 8707908152260916215888) (lf 122606218043535)) (node (lf 35738221977629) (lf 6346382606463792283672) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766869) (lf 9150666041026793046100) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566517) (lf 90170288537626) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1253511) (lf 17114587327) (lf 103365099356196) (lf 1253511)) (node (lf 31339370061861) (lf 1116999920441557020) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 9298023790048298139676) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229124) (lf 8191237151226128269324) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 83418980840616371454885892) (lf 3211553) (lf 1933420) (lf 83418980840616371454885892)) (node (lf 1071961176731410574) (lf 1026927928967725100) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906611405) (lf 8412553059507934543912) (lf 15906611405) (lf 15906611405)) (node (lf 7449960547) (lf 130851414065166) (lf 7449960547) (lf 7449960547))) (node (node (lf 15944730714125) (lf 3539285) (lf 108864805060676) (lf 15944730714125)) (node (lf 1515577) (lf 126457260564582) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 7822284277342989189172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946225) (lf 8781388850795878055956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6510092317) (lf 3473789) (lf 8781713149551467921500) (lf 6510092317)) (node (lf 103916399665325) (lf 6346391615862070296604) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 9372081023002843512934) (lf 53332690001951) (lf 53332690001951)) (node (lf 1693419988130267192) (lf 1261594) (lf 1693419988130267192) (lf 1693419988130267192))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816731) (lf 107762474844186) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 878304192119652376) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298010295745849426076) (lf 9150341751067296202780) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510338141) (lf 8117234002149041668108) (lf 6510338141) (lf 6510338141))) (node (node (lf 1206988891270258698) (lf 16980517057) (lf 8781641061171104284708) (lf 1206988891270258698)) (node (lf 15637881001) (lf 1026927928028200990) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044231) (lf 9371954881531346681884) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071984270166999238) (lf 8560280119092047478796) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7822230220957885309060) (lf 3424565) (lf 8781532981377116962864) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 1116999921649516590) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845519) (lf 9150611973642008690728) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944845590572) (lf 108861181181966) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 121506572230797) (lf 3391845) (lf 8781695121958818873412) (lf 121506572230797)) (node (lf 16711622809) (lf 1026943869671735392) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 9298194943326812946490) (lf 6241869851) (lf 6241869851)) (node (lf 132507191877809) (lf 8117414150532183326740) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 7158066364012550996100) (lf 16980599005) (lf 8560280126788628873242) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 878288799225069596) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 6862972507520915324956) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8191093036038052151308) (lf 1876069) (lf 1876069))) (node (node (lf 1450127) (lf 3318163) (lf 1540156) (lf 1450127)) (node (lf 103915728511117) (lf 954870334661230632) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 7084324430306089467934) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282196226605860028456) (lf 8781316789903305113614) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1253401) (lf 3350935) (lf 8560280138883256778800) (lf 1253401)) (node (lf 11363716799950966136868) (lf 954870335869190202) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107603027) (lf 9297996777246626889772) (lf 6107603027) (lf 6107603027)) (node (lf 9298226494919463764140) (lf 8781641049076476379150) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 4228112399) (lf 3285391) (lf 8781695123058330501190) (lf 4228112399)) (node (lf 1548349) (lf 1144039659006836836) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 1080989268317175908) (lf 68725987057755) (lf 68725987057755)) (node (lf 2007251) (lf 127553281785876) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13221798021) (lf 2089087) (lf 122056797306916) (lf 13221798021)) (node (lf 11342766243) (lf 954870333855924252) (lf 11342766243) (lf 11342766243)) (node (lf 12953559225) (lf 7084387479601361141788) (lf 12953559225) (lf 12953559225)) (node (lf 130307497681061) (lf 8117360102938608271372) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14161207443) (lf 3195157) (lf 122059079008326) (lf 14161207443)) (node (lf 61027123601455) (lf 878300894926897196) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794243) (lf 7822203205952626606120) (lf 1794243) (lf 1794243)) (node (lf 136905372803241) (lf 8117306060842591354894) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 102815008776339) (lf 3162443) (lf 8781541995173441486908) (lf 102815008776339)) (node (lf 466983) (lf 1026927930309902400) (lf 466983) (lf 466983)) (node (lf 64327135043605) (lf 9150395804158429397038) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 8707556838504631844884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999903581552459926) (lf 3408249) (lf 129757136912476) (lf 999903581552459926)) (node (lf 68723839311901) (lf 8264898033328603856920) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 9372062998708729348180) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114405) (lf 7305649328194964455450) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11342651525) (lf 140203773386943) (lf 8117450188125295378468) (lf 11342651525)) (node (lf 10920940892388331929636) (lf 1144021518205829148) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1459212463387459588) (lf 1035937875927810076) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9003074083391570215076) (lf 8117459182130410602508) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117108257235091) (lf 3227941) (lf 129757136912476) (lf 117108257235091)) (node (lf 26941189365801) (lf 1116999921515298860) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 8265006128515753967656) (lf 5436465223) (lf 5436465223)) (node (lf 15906726115) (lf 8191147080333092323342) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129237069837) (lf 3473751) (lf 8117504248913009967172) (lf 51129237069837)) (node (lf 8120639541) (lf 138551888470140) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 9298023803242437673012) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 108861583835156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1297089473536049180) (lf 3408255) (lf 8781713156148537688168) (lf 1297089473536049180)) (node (lf 139100906021037) (lf 7822131141761518780444) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 5682236762817187397644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712114409) (lf 129752707727386) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1335429) (lf 9372081034554964132026) (lf 8707745992987516633114) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 954870333587488792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 6641602571436743295004) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212113) (lf 84671790792716) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1171471) (lf 16711950529) (lf 103365904662576) (lf 1171471)) (node (lf 26941055082509) (lf 1134993976845107230) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 9298185919634883772444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 8781650055176219508748) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5838675991) (lf 3359031) (lf 8560181059691454447664) (lf 5838675991)) (node (lf 11879686313) (lf 109964250480692) (lf 11879686313) (lf 11879686313)) (node (lf 1513271053890756686) (lf 9298194933431208296488) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127639725) (lf 8191291195521168441358) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 121508719730837) (lf 3424615) (lf 8781587036667273412678) (lf 121508719730837)) (node (lf 67624059232283) (lf 1117015865977405536) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 9372080998813587701818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16175177937) (lf 107762072190996) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2483200005) (lf 139105067049149) (lf 8707863086577828479002) (lf 2483200005)) (node (lf 125906229436549) (lf 878296495806578716) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 8264925057125391384604) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971973) (lf 96766418878476) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14027202701) (lf 3178765) (lf 130854501072956) (lf 14027202701)) (node (lf 130304812884133) (lf 1026913083346157608) (lf 130304812884133) (lf 130304812884133)) (node (lf 647179) (lf 8264979101420431556638) (lf 647179) (lf 647179)) (node (lf 128108608659625) (lf 6936669404126758780942) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12416393365) (lf 3522881) (lf 8707863098672456384560) (lf 12416393365)) (node (lf 103916265447573) (lf 1035935129162006586) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698586323) (lf 1026930677746794540) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929839) (lf 8781695092272004923406) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 52228882915343) (lf 3408241) (lf 127557308317776) (lf 52228882915343)) (node (lf 68723839311931) (lf 1144040762276560998) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 1117019164847833190) (lf 68725987057693) (lf 68725987057693)) (node (lf 137455329886418) (lf 8560280123490093989908) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 4764852231) (lf 1720444884831944766) (lf 7305703376888051138596) (lf 4764852231)) (node (lf 11745419427) (lf 1008913529384468508) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 8412553052910864777244) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 7231970430594467725324) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 29139004497941) (lf 3408153) (lf 120960238452816) (lf 29139004497941)) (node (lf 131403519221927) (lf 878307491996762156) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925259) (lf 6862999535715749363752) (lf 1925259) (lf 1925259)) (node (lf 8855486620552901755048) (lf 103363622961166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 8043618172539944263818) (lf 3211601) (lf 127555966140476) (lf 8043618172539944263818)) (node (lf 1396149973103722518) (lf 1116999922857476160) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 121510330785941) (lf 9298023799943902789678) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017710) (lf 6936714443421567451156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080612377) (lf 3506553) (lf 130856782774366) (lf 2080612377)) (node (lf 68723570745373) (lf 9371756720948718764056) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 9298240000213807661152) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549845) (lf 8191093043734633545754) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13490266265) (lf 17114833121) (lf 108862657576996) (lf 13490266265)) (node (lf 97318121824421) (lf 878297595452440606) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 8265096193911231774748) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 8781541968785162420236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86321931657349) (lf 3424553) (lf 130856782774366) (lf 86321931657349)) (node (lf 62125695688745) (lf 1144021519279570988) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989319) (lf 1080973873006903336) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 7231970431693979353102) (lf 1941613) (lf 1941613))) (node (node (lf 6241361941) (lf 3178845) (lf 122058944790596) (lf 6241361941)) (node (lf 3825541145) (lf 1026937276360065108) (lf 3825541145) (lf 3825541145)) (node (lf 12617996332616565440534) (lf 9150666023434607001652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13577312605488510992432) (lf 122055723565076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6644080675) (lf 3539327) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 8855148809891132719132) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025162911) (lf 7674485122781442850828) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 8117360110635189665818) (lf 8523849851) (lf 8523849851)))))))
set_option maxRecDepth 524288 in
private def p40086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16844359364a6cf16849b2c6210c194d8e27e8f16a6c306142e3535f88d213b4028866509054d7604780d124d94d6e0c08096a6b303442d6815ca6af4ccc4b25355897a4ce29a9c4fb21e14d461468080a69f043c1fe8112a69b05a499580c725cd239e4db88e6a697186c87453498f2a1d8a9a3c61b1d194d16435860ca687012c0405341907221143df533f80ce129c24e524984e2492299ec4cb098a1e3c346875ca5d726a44d889e3131a238c46392eaa6734ce404a533b90520abc0c68715242e025a4c2d32313094ce690b8714a66f186c8e9533590421c52999c98d121d4cc643588a2a65f259c4c385210976171296fc03d25bd0a5e14b813f01014cb602a84e90aca1202995c085007205ec049532984a608ca993c61b0a4d4c9601c8099242e1c4a991c98d13614c86276809c8c1f015c242460b8c1e1344305531f825a162298ec3ef069e0d341d680530456034401b531b8ffe1d1442e531982024c5e1c4834ea62b023c98441dd86ca0d840ee495b92b6130a989c94512bd4c4601e930f812a4c36290930b919224dc4b3530988760eb2983c08d062d4c169828a49079228f2982c3cb07be2b62981c2e904ca1d72959c4dd09aa183450c860693e74acc4f952db919a4afe4f289aaa50f023c04692da96c34a1c19c4a3194622d825d0c08b011a4afa5a8c4cd09aa01ec2994a87834a28d2510c5ed22592866047808d086a04c40e94a0994122d445d08a2094132a1c5048a18950f07c454353018206050297fc20f20914bf600d80230a5a020297dc1831ffd4be60a283a2a5ef023c0468aa386ca0d840e94a83883a108c541891d15454bd649c92f393ea27ca978c59b037e052a977c0c702954bb696e8094a5d7024c002814a928b27944a252e9a4ae11e2973c14b25cb486c45f52dfa5be024a971c13125c314f42c552df88ee4b76464893712994b6e21f82e906d6074a96cc95313a6233a96bc98913c6257249fc93f128227c248bc9db122d4b560718338925327d44944a0983d228225d0c1e503e22a42518cba103e228c2581c41d083e2c0a969c25905d20d8414c52d1887e0ba2967c6c325954b3604783f324d54b2e12e869a862f10cc18b52c98c9e1efa963c1d906710c5e12c831705d14b1612c82e8a4ff0ddc93f52c388821d824b8c7c701fe1fcc9598970a553062c71448e1a582238248ec43d255122ee45d891c92d727ac4b552c1811e022c95e52bf8a62030a950d2a102754af60bd92bb82ce05fc71452b987fe0e1495bc7e1069d2dc635a8b70a56b023c045802b0036043c089840b03514ace4fa89d4a5630e0494f52afa53609ea480c9c512010c5604683150eb14ab61b182e8a557023c046860303a94a063019280a553023c40c83b4a54f39240b68e1ea54b03942de81451ea14a8e49e89d993b62762543c1e7150d4a8645c89de8eb31d64176528d811e4a3294fc27b253b1fcc94dc901138a277294cc385069d3d260b48f48a52f0e043e4820f24ff1fcc19b81d9922a275a0eac1d506d20762470c08f0116238493f52959e9205dc7cb5293917624fa93fc08f01164a4a470c8e124fd4a4e4708f50a52340dc0b48e96a51f18ac337528d88620eb24e3c977134327144d048bd917a271c3d8528b85de237246fc91511bd4a26315869aa50f24ec48ac9eb1229247e45e891f06bd23fe4ed88fe933727d44cd522186be488446e49c3938a270a942c80d0f7d4a0e3f28350a50304d41b6527f8306382a470c16902da385a45cc8b911c149f640c87be95ab2b54108820f164d2b56576821315a949ee045802d0036091c1228409059549e60468ecb05b2416a93bc08b24eb412485782ad1c7d427e157909ea4e71094938c80507410bbe4fa897085db0bb41b382eea4df080413448db936e236a936c5a702b949ae40983b2a4d30df41bb8ce0a4cf04a4932c53d0b11498e3eb9252a4c31f7c42a525f86be488449c525d84c218cc34c46798f661eec2b746738ce61ed433c525b908e22b42ee8395872a1f643fd52598fc619ba4d2c45b08aa0db245bc8b71349495e4d6920793a6251a2bac051240d1276235849c8adb15b43db8574a4ab1ecc3dd856a921327ec4e289088d3b097434e5253872a1fea928c1090ae1493e1cb87faa49b0994925c62b0d31492601d829f012a491e18692459182279448648b5812a230c45a894708f1490e31f8712a483231491fc9b7130548f62308649008611e291dc26104be1d8291cc6f509c148de021846108f208844a588f9931a23e291ac5a90f7d48ce3c586f50e6548c602f922f85b20292916c5ad09c1485601d9215012b021404a40a5810e0292915c63304c2081a914c57b0f6225cc913c9eb1391253e4f1894ea44b1dbc389522386be244c910c9f5123d487e02f80a4a43b22fc465c9e31195486e4f188e2a43323944f288cca42f26c44c688c6a42b0874909c8c311ef274c47b52118c821c4a907c5bb0f9a20ba4c9c995132503fe29a857a81e703cc07f8036a41b145c3b2520b84ba0db2904c51b015d08e61148239006d481e2768482a40b0e3c0a04de98eb63486132869e9a3b34846f486b11a39348635186a71a41480e3518dc0a403097434c51ff8d4618a432651fd863e026c16751fb825216228fcc3710772113a119c6290d0908961128233006d2f761b8837b17b9) (ReplayFast.packedGroup 6 0x12c241532181164c8298dc42d26354c7e2a2931e8c1f11a4307526d811e49b2934c38124d1057e047815e82b7023c0ad4161811e05820b1c08f02c5128623584a0893311ac24c5209811a4822057c08d015d2f761be8bdc82bb023c0ae454988da152204ec08b013912062348480893f11ac24f449b88d6126a31ac46f0c69121e2348486890b11a4242448388d2120a9a2c46926894cb6234932c9507108454152638da2498a2bac4690ae94b9e042816f018e4b9c04c53598d2a09a29a2c05709d2158c3368486a5d7144c2704f258b4a3c92956c4c509a2177a4dcc98d1371491632886610f7d489e0298244a39b00f415686491169472e031806506d9471e92b8712a38b00f4291895f1182024a8cfc2ad2095467641485c6a1cb0d7c3d8922712410a3e147836c84970b2c121c24b003e090a871c6bd0eb940ae3ee8854a0530e141c7810ca02b07141b64f258b461efa27fd19d09fe14048e64985930a1c5a4c0c98113ca23bc0fb492786be250449348e593ca2392791c6b50fdd3c8637286e30c561a7a78fc2ff19e93c7623484e309013b0e31285e29d5b3a2c711816d1cc53a2e0b4818320193a261538e40918327944604e2988d2015c24149b7811e4d624c1c983136e2522712c8290e29384e1b082ea9bff49141874d3d90da0b9c3b14955886a25540ed4cb788760ec25e7c45d06ca075a4e4c7930a6526c60c0816b030a38a24d7caa915be0bf456949aba55a1172471c4bd097620a4471499f8b16182a4aac36508b9251e2b387bf272611bc270493388960c3a488c9db133d243e49b8910919314f43df41c3a1a6070c46448e3a6d61c52464c4f722b10b764e487b08387070c16e90d289eb01340c780d1022912fe092843f03a512e60b581852051123e30981f685bb140c27b80b11dc507ce013824483870b7486984ff09ee12fc25e81c3238a3a1499d91ca83870b74869850309ee12fc25e81c31bfe3c7499d8f228387434c27b85030896140427a848f21a613dc16e8503128e112c28084bd09760a940e181ad039606a40f988290e2a26a44d589af1362278c4f289b7131a238c47789331306231c9bb84b883e73a0c0f990288387434c27b850105ba140c46482a5011a251c22584ff05ea13d49b482e70596243c43581c3184623ae4508c2e838706a40d581430b5a03443088163075e1eec3fe858b02320d9422e8cb71a7a10bc42d81c313fa2654475490f85ea13dc28088c909ea4da416582e7054a251c225890f035216b49a2494783020614741490f98462fbc614845d03ce0e3c5e748c9897e12f48e3933b1d150b7686982dd09fe13dc31091bc891f3a24151935b118e2634487830f05a24da40d681cb03e640aa16ed0d309ee123c87241f382d6112c25f84bb05464d6c46388bf118226344f189e5121e238c477830f0622052c0a681f3049e1094065837f05b9123e86985010a0613fc27b84f5097a0a942478715135226bc4f189b711c624cc464808b09e202c478f8f250b4221ac9b2844b0c0e06b4098936f1d5a05f497783e11d860e6c0cb81610bc600cc06c88432731232686982a5097a123c38a89b1131a231c27b935b1c8912e625f84bb26b638940b592ef02960f940f98e13018a0cc409b8110891f434c280850309fe13dc27a8821091e13c446480b1091f208486985010a0613fc27b84f5091e12e4464cf1f1e4a16848cf44b9a1a6123c410850109ee12e427f84f7237912e627a93972385123e41082a50a02140c27f84f709ea12fc26584e9091e3c7c6ff8f251e1221ac0c08097274a231c790898d0f1e243c9bd448f904213fc27b91bd09d20a9428084f705ea13d425f84bd097612e42478e8b1cd24d949d781ad03961e3c7128e8702d618fc92189a9135a278c4e988e3128e052c0028478891f13a4264850109ee0bd427a90e710d64d949d78607035a072c3c78577054a13dc25f84bd097612e4871901522f6112c0c0935b25d6231c46488bf0e26263449b89e3121e2554471831102961a9c006848ea1c70a9425e803d012a231c4c689b12486438a9d7c86b275d4ede01e863f11694ed62e293b3a6e2257a9d8c9ab13ca257a9d7c8a911460e4422e81d105ce183426d8762a6f722a49bd8762a75b0b441875397a6ca073c9cb53a389d24e8a46bc9e511ad4eae27184af27394ea61b4845ca5d3490c31f92e8a74711a49d185dca74f158c2ae9392a74b12fc25e803d2486485c04c53a38ac615749cc53a19152228c1c8845c91b3274c46c499193b226429cfc8e313c6250a4bac9db12e94e763d18532a7370e5c1b648f3926e23ca9ccd39309c14e5e2d0862110d617749708606a72b0eb440f53938dfa1bec3df5369811a4da29c8c44b03ed4e3e1c2845ca33f4d9443585dd25c6181a8ced1b3233e14148ce51b389f613e48d9538d806613829c5c8770c194e263c9938790d61d8a9c2c43b2707204c1d7538188de1efa498c9e512614dfe1c7845ca6fb04fc1b652ef897e12ec977537b85a21114187537988d212c499653778a9617229bac93711914d6e25f935aa5d712fc25d816925d54dbe43585a109e2067431085df26de181a9b9c78f10ca1d8a478c9b711e14db69b68922a6e327944c042dd9246276c48382dc9247248c1af536f8abe162a9b6c9db13f14dae4d7923f0b8d4da603080aea6cb)) (q (ReplayFast.packedGroup 6 0x130aa73c0390129539618680a71217232c48554e388d618bc3158037093e1274288931ea6a304fc9a854e18c42178aa6fc5070372029aa6ec51124cd52ce23594b2a9b71a441b654d98a221272a6bc3890281535646594baa9a716b40ed54d1847a0442a67c6f50ec553360e589b6815b134405692f0a9731f94a5c54cb851a0a0411294c9819e0db2a63c3af10361382a62c8210e6d0ec640983b0a98716ac2d4949aa983249c4f054bf8086192423d54bb80be52eaa5ec509014552ee28180a2a97308f41a654b78c5609841168206a86f12cca1b54b58bee15dc24d54b38a264e62a58c2d9014d52be0b0938502b948be284922ea95b15549fc94ab93064f72a54c3770fdd529e2f185df0fbe203c3df54a5818e5122a51c43b02c14fe602093f8a943265c416549f8a7a15ba468c1b90c2e2342a4ec5b10b5e526e32a86670f7d52669ee9459292f23544c3549583621424053874f1372234aa49c64924495246253932ca91f011c2b292e7021e04543f2813f069952362c88920a91704c42c652258dd24892a44c1370101521e460932aa90b1f74338542ba8560262a41c079048d0b9617282e706d952062af9424a8ff073ca3ec1d106d951ee2a2858aa7bb185c9ee5479832651de0688160a8eb13840b0881b075d51ce2c08548925f08bc01b47b1925e1ec2a38c20106d951260d9859b0295405627594488cff140433f41c983924052a37c55b12db25b44ac546d856a090aa35d42509c125ce29a857b0ab625ac4b95469a4a218429e6c59703624f340a55467804e091aa32c91f11f609eaa31c86b0c2125ee493897aa87f11aca1f48d1a8b207d447888d0a4b7064c92d54618092020414480c2a8bf01b41b654598a0e5162a2ec1b125de028aa2dc0c701d151660dc80a2a8af10ec1d7545580be140c0d8816928a7028c90e8092a8a313bc42685670bc9513e37a922d811e48b2a26c5e528974e140b054498cd64f82a23c66b25cd511601e863f288750ac04942938a260a4aa20c4f30582013c04e543f8dea4baa9bbd2dd26ed50f6049943b91b62312a1cc29f0129083610680eea86f13ac32e935aa85350a490f5435844e00daa19c10d0fce043aa18c813196d50be01e829f0c8650b604a942ba5ba11e2a14c8cd284f230404a54258df21bdc3df541389de504aa11c10d021e1f9c1a654218fca0d4aa0fc241048a19a41a7541d891a0b4433d8760a83716c497854199e4a1efc37c84e0a82f18dc23c541588d213ac2705413908e1cda9fdc4eb27f506fe28381bea823080c3458634a81f034c2a4540d80620912913d227069d045e24692d9243d044608b801d0221502e27586550cce11f479285e50e3a1382a04c5af0f7d501e15a828b00a60914018810ea80b10e49c153e18dea0ad49f05403831215544fa41bf837e028aa00c4ef27ff211c39753fd89d6129c9fdc66b26b54fe62aa8476a7ef23344608096a7eb1da4410872ea7e722fc04c53f180ae19ac24353ef915a22ac9f6c80d10f14fae21e881910f14b2632d92c8a7d319344cc8924a7cf13142698732a7cb26841af53e38dea4f863c68732a7bf1bd43c38732a7bb164c2e253db8b0a04d29ecc94d26ea024a9ebc64308f14f5627586670e6e1f7c243533d90d64cf29e9c86b0c0d4f46063817302954f3e40e8cb6a79b239c46880a2a797031c0a5522d8a2e48b29e4c481278f1f8c33853c5a4ce126a9e1c97f0b894f0626d875c8d13080c34453bf90ee0db29dec2dd13394eee3b3860b0cf64ee62bb8490a76f080401b53af8ac21efa9d2c92f13fd4e5e02a8486a7171c549c4c4c10b8d4dee32c866d0f7d4dde2aa847aa6e71f5c35d862b0ce14d9690d859726ca052a9b7c54b0b894dae90d8597029e4d9600a8920a69b165c063814e8cff19fc24653258cf6215c3a652f181a20572973c4e900aa159424348af8a26126a344c6530d1218d2106c20d115d4b7e49f882ea4ff145403480aea4b703440875251903210f41d7520385b2487a8fcc1bf136a473600680a28d1b1ba416c875085271a3424e4285850a0a4c1b651b389d24d6a69ec4ef24b527d604292de93d702249a649e9810a4c9245ac03d1169279601c92e693c713dc29149db88c24eda4e9c7c924fd274623091cc939f146c69e49cd8dfa4dca14bc047052d272e28b9388938b145c9c549b581124bc24d3c7e724a111de230847688f7118423d447588c211d223cc46108f112462318490829f02240a7414d81120532246c463091926563529202829702240a540a7810e029a050c0870141028e04380a28917118c2454957883a47e2049c0850125025e04280968133021404c44ff89fe13dc8d949418a2e4d92497c941125d24de4ed89569247276c49148e9926e23a246ac93711a9130e4f284c2802f279400b48f593ca23d22cfc9950b3d25e64ca897892db26544b64999938a266216ec9eb05b91bce4f586f2932f27ac4f4498d93d6265a495c9eb1255240e4fa8902926b263449a48b393a622ca4a9c9d312a524864f18920915f278c457498993c626d24bec9e313111ec64e887b092b3273c3d8495793961ec2492c9cd0f611bce4d386f28b3f25f42cf44c392b2130a490c95709850d7e492835e916324841af40179162005a459c8b3002d22be4578016a6d3023c04681d4a43f140c043921ea6b7) (q (ReplayFast.packedGroup 6 0xc32b23c04f2c8d592630d8524ac8f0af404e564587120d2ab21c4f90a4a257c46088e501260014a24535180924d42b20c207006d1d463a880a4ac7f017c33f563d826e07eab1dd3b30b8d58e626c8036aa03540428f563780b606d405156358fb64c62b19d4330ad6043a0f9c01903e51d4646989b90ea158c6013925d093958be28584ab2c5b019c24e562b8c561a5ab14c98f11aa028ab13c185272158961a18240ac470644a66562185020804120561f819e04f4089561d82ee052a920d241012d586e33486570f7d5866aa9954eac2f1854b0ac4f90a49546e264951aac27012c2424927884e249ab08c2530d0f18a4343560f89f61db4292560d8efa149a9c6c08f0b620eac9c6534d8a064d32b05c6690cae3c92714c4e31c514fa637486f127d158264fc885eac0f562cacf56058cbe13cc16093dea83b017c465894f283a0292b01c2450486080c1a287beac03112c18855ff8b2e05b40a555fd830a185cafdc593233957e69d88712abef12cc9ad55698c5218fc37693bd046552d62c9897d1196185ca2c81b900b252d29a6c94f1196017c9a680a30aee55a238dc4ef09b61c6c2f255f5854e02529aac2a726a957ce32f8730abe3138c2518480abdf16b42c080d90a9157b627386230f3e14caaf5c7df0add57a69728092abcf212439854fb8b421884a7d5565aaca025aaf2c4a51c51578e09080fe90b71ffc42d55e186ee1fc2a2fc06b28bd577e2768480abbb00e4049930b13c5576e0928608938b271434f55d998ba31b41dc8c52abaf014424355d5836240caae9c31f05955746018801f0225573e94e8274ab9b026c165530d875e05826b7c8f118d7258c2904bd998d62f640708d6ea5d74c340494d6f81be35ba5eccbd917a12f8623592ea97b32f640728be0ab9705a492955c980d2145424d4973824225caae3c1290b155716108821307c94e369c68160ab8713ecae0c7750a4556fe0ec833aa8af0584a2b815cab7b00c412355bb883a5302adcc4e92b6f012c24355b58a064d32635cbd1189e038c63555b389fa1482ad8c2a9013156be0cf8110aaff1f1c3f854d989e2068404e41078b1653642c440f7820e03dc01b4d2b8402135c26e804900ca00da694d37b00ae121a1e9c3d307b20f1c6b44d019a520f0c60f83b918450f0e69483bd078634aa67ed57f1a021aa467e55ada2020abc85d4d31855e3fda694cc211a520f3c6984d3b8546427c8574d2fab5a34ec69783b91a6d56b6ad68d31078a34aaad6c3bf07a234a2acbc2a50542412a093c1092b2d048e0938123006d56ae23c95a9a6261482ad3c03d0129569642585e0ab4719243208e70a3f3486c465850723f1239e4738962ab4323044af8522ab3f18fc23c559d8f1254c2a21c03d2885566e0968036ab331a4c25055978fce0d4271cce390c923a82acac8430fc61782ac9c7ff2a7e20bc4cb89f6ab2317b407f558f89fa029a75ed42f1d79563627e8522ab174c4c2915589808211daac3c4db09921e2439754a98f9252a2ac2c8bb13e1560e3568ca2ab0324a44f3557f8d6a1aac6df557d807a4bb423b521980d612726f3c0530219364e36287fa9afb379c6c983c51af926d690c89b4aaf71af494454c980a653240875579a3960202abbc4810ced33ee67d95771b6e1acc6e055778d621ad46dc4cfb99fe34043578cfaaaeb1df44f15573917e02524e4c50f139155c637484fb124155be3bd8524a69321ac9a4556d87c60f841b8833aaad70a9c3b78714aad306b43045567a39a052aab2d2410b89558ea7e895f128a4fe2ab0c59309f2130aaafd30b24a5557646188c1240e257c23b85210a96184c2f045e780be12322f0c5e10992179aa4ac2d92929556e0b482a7012d554646088cb2aa2024aaacc03d2a114d3602f848a8b934d3407783c50b914f462cb93d0aaaf23a44c3555588ee260c2e25553a616149219fc13f067e0432aa8c0010145553e01c8189012555369898476a4a700f404949259202249246fc33b11be04ea408c2530d4e09e236cc6d924a51ce63e287ec8e631cc4265873884bf00dc12f836c901f203c40884e0aa9702ac0ed5549885a2172aa3c019004e0922149c4ad00ce0a4aaa2c46909d21382a77c03b0c8253ba45ac4611169550e40483a2aa831f342e0882eaa7f1ffc42e553d8f9a0dec1e892d4aa77138c9ad553988164c62a8ac7c72a2a1fc265bc151196d54dea9b8d0119fa1a9467d5537aa6e1acc3568db4aa6f36fc3538db8aa6b12f44b08522aa6713f42919503014954c637a8734aa5f1e6ca96c4e70a6554ae2d0851709c154a601d82ad0129549e0008092aa4b13ec3b88522a42b190490a5523aa06487a906c86b2419548633f877129ee278a159c2b30139547e0c194f529f9547637388210e6924664808918a947528c97848fd84ea23f4326551b89b61cca4c6c2d1243d23f64c688fcaa33136c2ef55178fde5456951844eaa2718849e95511809a067404e53af8ad24ebaa87c5ad2a1b063c978550ba61653f2a84c18301254f4e28b93d2a80f197ca035507855a42f2a82c6f90dee158c2ae87beaa0723544b3550192422572a7fc1b1014553f630d8520a9f7211c2ee546d8cd651b2a7cd38302c553de4a98960a9eb4c2c04954f3a766172aa78d32312ca148aa77c713242e0252a76c9e329d74c2c04a54e98b2e) (ReplayFast.packedGroup 6 0x23c0468acd8c42075254fc6212cdd2a6654c8a9f15771c348774ab1811e34c48054a2d941e29ec0f28adc9407023c045840b1405282e1dd90b6940717640d4497b870e1f9411b8350926f429c15190b6916718dca21459d901217c442f457f801e00040414219acf2026445f88cb2436020c00780130362032a0a3c7db10c5032eb47814a8107026446188bf243659e4073808f011a051c08e8a0f147a08641fe969315ba1074b3491f90196020c006805f00ba06c453d81d506f606b40a5859d0afe07c4574457f8bfe2b944bd857e8107280c04188b3018e248e82983431ef50f8e02d805d1245032e90d88cb0195086608e8a3d01ce283c04c9679216e086456e83e315b20efc57c848f811e022c0d481f10bb22ba21f1c08f1fde0c5698a81b114f5086685b808f1fde231447888c7126a59e419884dd099a022c222968d07ca06a441081b1091e177208ec099118e24d4b3c833109be1334045811d0432111419183fb058a08f485b90a707ca0c5441082d90e5e1e248784219823a051c10c82bf20a5086610c8a4d023a051c04683211472414c15a90a705fa0c245208a690f120bb210cc11d028e026482984070642231c198823d056a42dc853821908960c5649a933309be133418793f507c90866b3c82d921e2112c55882ff0f122d6a0a4c77d0a4504760a380990116086416682cb064208f417a832306260c9c08e88bf2cf2023c0458fef23f243ac0a481a9011e022c18a834903450c5626e84cd0c421774456810b03770e2c1a74149917e59e40478fef23f243ac87790b71196231c49a932301ce0cc42668083003620843f092cd07ca0f8c5818937090e4314230831510d643c428486e90e2a24843b5814903750c563f090eb141617649668b03011e3fbcb3c80e709be13543b19367115643c40d688630a121a840ddc0a703760c52505c08f011606a249bc10b0bb619e4930486387161fea18ac4df09aa282c5628315159a1d8c3a290f0862b203442a85d903e22aea0ddc379049e09d447d8903123e0b6c0dd805b2979047617a8099117e486c465967901ce023c5028a4d147229845208a6906f6093c20f86b104ea24047f7835f019704740654219828e0264b3c808b011a0edcb4b83fb080e0fbc5268219059208c411e8a3915ea29345388a61126e29a4524841d100a1cec18a82fd214d0c5645f808f14823fbc1d0831523f224ac53a89f710c524de3848309226108661589052828f026446388f9117e59e419884df011e022c26a82090432088431b81472d2e24dc1fd8407149a29c451690e52d320b2481991e506260c9c8fc876310d64772b4cc4df099a0ae439790f1214e1e1c13890eca1cb023439d90ef05722bd685382ed05fa2902516c08b0dfe1c24164832714d124de0a39697076e026446388f90662088431b88bf2cf2137c266808f0106280c51e8af90e6e0ff4b4987cb15ba201420e8a2d0a123fbc1d090ef125a1ba431d89370b3a2482516c3310132231c47c82190442051c51e969715f2039c507837f145a0ff456e9693083a201431b84df099a1cdcb3c90e515ea0e2c3fd90f121de1e3c3848af0a1cb1acc3e5837f117e1fccb3489d5036207c48fc92f314f62ba443192ab15f928b6b4988050f960edc047808b0fb60d1c57a86b30fe6275c4cb839f834a16cc41741478132231c47c8331044208641048147147a0e7457a86b3073e18dc10484cd003643b487290f127be0d4c877810b0c92121c862439facf2026419888c711f20864110814701ce283c1bf8209073a59a457a86b30f8a28f45018637117e486c46588c3099a023c00d808d0e7642dc872834d06a60d8c1b0838501ba042c1d682f315ba121c56c8ad1160643141cf824f05fa18f451650e58c6e137c266801b0fce1f842438737218a1924877439d87161f6c1a64147811e051c7f742518a0650720a3c20909be022c16684cd0132231c47c8331044218dc16283270e5e1f841a980dd069a0e2c1b7882106260bd410c88bf2436232c49a88c32cf2039c041801b216e0f8c1cf839d2d32042c24390c508c2192c321863d145a093c12880a1028e22ca516c08321ca4ac451650e5a1ca016c910d2210275439645980cb019a4392b4cca4114d229b412786b10f8a4ac2b4bc40b081228f2b4ac4090bc95a4e20383f115b159fe26f84cd0f3e59fab48c923120e0b6a065c11b01965a3e25d80a28643137c266808b070e08c416282cd069a0c843f287e10e5d5a363f3810b25315a2e0b4818320595a260b4900aad0f0f9c946568582de3fbab41c4df099a5a063d0967f90921cd2b3ec8ff04e9039e073808f01163fbc0b48e46acf706c47f75679811a3b92073c0e7020201ec5285677811a59bab3ac439075959ce0468ee52ce305a40d88a34acdf06c40d98f28acdb0a9c87740e78116391c04780e71fdd59ae4298734acd3023c7f740e7866204dc7bd8039018e05bca1e80e6accf599c2de85bf1709599e52a85bb14e15996235846d2b8d598e0cb81d4acc31f6492752d9a5b219fab2fc3690b1158a6b1485f6931f23544c7565da69a2572b2dc0a712160c3ab2cc183012d595e024833d051a0902a91d52313c559561868379061d594e14e8932aca30684b23564f832e0272a1cc03b2871214642887be8197032c08d814aac9b0a74b00564b9216)))) (q (q (ReplayFast.packedGroup 6 0x28b45cb4a658fb21b62516c083164e0e7c57681e903e22a5451284bf883a023c04693690bd212fc0928b0f03a60be4221895714ca2eda190d2ab26d20c845db439f8432022c1cf8bab064e0b2c16483bd864e00b400d8ba1172e07bc0f88a61144a101ca41439f84320e7c56683bd127224a420e893d122e276447f8a2d24e22eca581c7c31e4528b6045887b175e0df45168409164e1f24a5483370d6a082455f831f059128b604582cd0596082417a831f06262afc58786b51247093c13a43bd8ed210741cd808b005a006c0468b5b05960b241de8923080e2c9c123895706022c3c22092c4877b022c5ad83bd0591248e22290a708260c241188abe877b022c04680c3099a135493d887f00fa14ca1cfc769083a111410c84cd011613540468bb7145a27dc4ff89151256265c949839f14c20ef4aa18b5b028a030c1648a9526d2188c454853300fa49ea1cfc41d088a0e6c10c808b12462e5c5818bb3077e2d6c1658407073e2c9c06e837117371f3c19c4b5b85ea0c7c2278379157d2c0e20685d916b5248e22282190116184c454840d059a020c4914a2d901210740468a2d10ba2c3c39d831305d9086604784df099a2c0c397884924d62cec423821916aa2d6e047808b035229841de8eac8433137c2668b030e5e1ccc045808d064622645cb821901862a545a881e714492c0e045808d0f421e7c0614af5811e0eb41d983610f661fea574c381164e2b54572c7c9066d2b761c28ad98fc20d32566c3b901062c9a54fcb27011600b400d8aed04920f0454cd04b2a0e390253dc101028129d608081a2873f2cec1db8b27011e022c5d984130f9e20141cf4a6592724bcc57e44bf811e023425f4a598f92578252ac02d003628c61448244945b1d1440495489453023cb3a4a198ffe217a507c43907692826045927705922bb2500c4390ec5248e045802d00360924ae982468ea3023c1fb926a8aff4bcc42e448f899a006c36286bb0905020e04580831c8d0dee31189ff01864a4c17a844e864317a457e4315932e275a08ec5090ea1039e3568a648107020c0b496688197484c1104083811e3fbc08e80e7019606b404190e90b2e587497280968107004c00280828197032cb3940e781ce032cb39829b01964c5418a8a71260a42da18ac0cb262a292410c8a0b14990866047808d03aa137426a8a191132220430340e781ce032c5029679076e0864966969707fe292452696711092023c04681d50bd20dec20e966d089e07c449c8a5d25e64aac57e8a748433032cb3c9671023a032c07384dd011e006c26a802b011a06b40ea8219147a0c54087854b21d2165c19084150736247421d814d03a6486c4bf85c50262184c303432181ba248c14f8459214d0c5606581ad04320c54047808d03aa17a497b811d06623dec01c80c70642293450c8a59091e152ca1e80ee891f039c502811f099a006c52a848701fe1f944bd897906a228e44ef866506fe55fc4318a6c8643023c04681d50bd229c42228415123a10ec53a81d3076a108c3ff885f023204c433c89f914b229544ba80fe8433047414d8219000a00e41908fb32bfe4b94b2c43218536039c0658a0507f6293410c803b023a006c0158343021e42242a581f10b2e559218ad0c501960474073801b00560c540878a551ef615548744315819628042a589f4823b032c047808d023a0c5419043e58bca18dc2a5847a864328f426e84cd011a28c42f18a9f15ca28d218ac315146a075426e84cd1096538218ac4dd099a023454f884b0bc5047606584dd099a023c046811d0812178c54f8acd1469047614d8321023a431401e8218823b0a6c10c801b0046039c04080cb07ca29a451c802b007200ec08e810f2b7208f47b3411d8966159423e8fb70d622982065c0cb0076414c04783150116101c0d481a3019600f411e92e72189032e18a829b0afe023c0458407035259e4073811d0132004c45f88cb2436032c0d6848f0646283c3108a08941f023c046966f28b240ba065c4df011e028c05080cb09fa141c28482d1204e40bc4e59034891f023c045840703520c8404680c325fa0b2c4238b0287cb022c00d8023011a0c9c061852f01010c56247831507ca022c04690b7141e5a0cb3f80c2941f1da4b3c966d214e1e9c87790dd055a56344918a03a90e257a1f2c3b7055e24dc3d090ee862b123c0738331141e0c541db8a0315b228a456e83bf07ca2be2514c89711422c0a501c0e72d0e4c545164315acf2280c04783f1062a402a501ca03091e28a469883fd160528a64508af49407123c50188971a61123e073808f0116023454c8a29081606a45188a0f15d234c40f3888114f64acc0ea43e5811e022c0d48a311042025c4638935091e0f92518d0b7055e211c8774a299532039c26f84cd0e6a2c0c1fe8d31146243bc3868b5b145207c45cd4d3181ce283c57481f115b92c0e26e84cd011e022c0d181a90216177254cc4df099a280c39a8a99076e0ff41f88af51606023c7f790eb21de59dc2cd82ad13d6248a581c08f011643bc156892301ba18840d24afd9012217a57ac08f011a2be456e8ad9083a201457a8a7b03aa4aac2f48afd10be27dc49583a095eb2b7407381e5141d2a6626f84cd14061cd4b3c808f011602340d48ae5153229ec54f8621156306e48174a99811a2ac454f8a9895cb) (q (ReplayFast.packedGroup 6 0x5a1e26d85e2ac2b1864b0a568388ee59fe9898526acf31324b3bc4db0e6d59d64af9616ace7554c049566b804200d412056698a3202bab28c33d048558ce0688162ac53131426987369407280c29356258fca0d32b10c7b30f7219d2b0fc13106d9587620881510831584632193f0ac0f269419755fb807a520c4f155158686090a3a4c4bd0e914e66096939891bf0dd446f545d86fa54529e6c16728b94dae0b693cca6cb02249b5475181124d921e9c7cb0ea100ae184802a87870f4c1e155ed89ee53f2a77c2ad29dd1a363b7868ca677021499d545b856a516a69dc3b71a75427e153909e867f011c19f519f855e467aaa5c43f2a954f6e02193d680d701ac9ed540388c2500a3d3c6a30f4d5786023961e95cb0ddc57255df80925882aebc4231431179e28185e695fb10a457e55d58d4e5842ae9c50d2bd9566628995989b271f646c955438852550a994c6a72651471e8e38478aa2313c4a88553b89e25942a9cc3fd2d192b761ff8adcaa2f0144aef550789da575a093c389024d53163f09538a5c304a497046898df61a22a5ec4d30e6952b623c93132b19529630985e2a927520c291548789de59aa913d2270485520e9898478a8b71e7432f944d908e1cc2a1ec8210bc9501621982f0a7eb1dbc3a753f188f24c4ca9253cf8b2617da9dbc7450bf11d262c986150e7e1d24b0b92d70bf14e6609485832c654e063f2866ea5874b0c3ae4a31809228c235fc62b0d7e48029bbc0532c494d7601e93772a9d4c863bb96068c1f1994307531588c227d2983c79f0e694c0e30d85c4a5fb014499052ef83264d72974c4a726b54b96258953aa5b31de438952d38542524a966c5a703321792962d3130a3d4b060bf94aca463017c28192d9246149ee3bd82a724f359249859658a4ef5094a62521382ce4bba884c50b0935239e57a88e7176d439628884e0a04f1d942fc4f2381ea00da761c4f90c2a148257ac4f915e93ab62c985c68b331664729c8bd13ce20ba698c46d270131ae278819d01a2169ca26950c976f059ca524bb385821cda5d7c4bb0a412eae0b3945a974f4dc495f85c509821c4a2e6c4690aba17349cc4ba189f61db42914b97895e19947144b7d8216090a5adc4eb095e19742414b558b8a13e491f8c6a9677141ca5a4b2789d64fc2587c04b094e12020acc159279d2bd630c852095db06e428386170b2658a2574c15f02c603440d54ad589fa53f2566c04d01392afe23092e8953f1ddc4f14a9587ee50123b2c42910120e849d2885c8ebf1d94269875e950713cc04e4a618c2a55c44bf95fa945b03440ad4a2988d601b49db4a258cea13ac338447f88fe19bc2778572941304a40a049ff900a20ba4f8c7cb100a1c24416439f8f960e7a48ec08f0116244e4d88eac91c317bcaf148638fce042498b47a784aa1d0c119475187aa1c3c416459d8f8a1acc1dec3810fdd0e7e3878805079220b21bdc3832afd0c861c086b50fe90c5e214859c85f3137c26a808d26060bb210cc9d90fe100ae1bc86b50f92545a00dc08b043200ac59d891d176e006c3a88bb305f20bd418f832306260c9c55f8b55161e2eac4528379049e108c98d89f913fe23fc9498b5b076e0b3457a82090d4209d217cc91d176e1d445d987ff01160b2c16483b707d20fbc1048b55164e108c85383710f9e0cdc48988bb25e627c4a9f882d077a1dbc5d5401b80562cec10c808f01162bb418b928d24d628a45aa8bb3161e0f5417c801b1ca6427c884401b80562cec18b928d16aa2bb45148b0f05f2023c9358bb307aa4c54541891d176e006c593832106e20cac2278bab12724bcc98d401b80562cec047831707661ecc1d6836115da00b400d839f048a0d3218bcaed00562cec48e8bb7043202341db831705ea11645aa842306f64b345d9839f157e0de4227893925e654fc39d87a7063a10e45d582f30e8209945d347a786f600ac59d83f114c20edc48e8bb7259a2ecc3ff8219062e0bd422c8b5508462bb41cf8abf06f2113c49d89972a822df43f3893925e628642f4832f0f4a1e9c4318baf114e1f0c41784bf8b66189a1cfc02b16764b345d9891d176e086426f84d506560c645d58763161e1c343a2910486f700ac59d891d176e086418b845916aa108c17a83b7164e0dc4227893d1272245c979832106560c645d58b0f26361d145d9954907f2212c3d58a6125820ce2190c2f516aa24745db8423164e0dc4227893d122e023c55f8ad515d20cdc5d787cf1766204c44783b508720cba18bcaed011600b400d808d064209245048317157e0c0c17b8b55161e0dec0614317805a006c576832104922824046839f16aa0fac18b8a61161e01e417d8a25175607b44508b96873f023418382f917562c3c176878f25a50c86046968716aa429c18182f9157e2c3c12c843905d100ae041832116aa086426e84cd011600b400d802b011a0e7c19182cb0592100c20082470186298403c810d1d8623821cfc32116aa0864045802d003602345768249153e116450480c306f62c3c17d8bab0f2649e414f82a11d250dee046930705da2afc3c9830517550c861cf8083145a12fc5128b2706e22bb41dd841d011602340f28a9526d20dec19044bf805a006c1cf808304922c9c5768219011612fc54a8e47159a023c0468ecb03623f3a566c08f011a0ab4aea8eec945b) (ReplayFast.packedGroup 6 0x1062bbec4fd26415dee1588199281a49b2bbcc55f0ace194c1d587bea82f481ca0b57778f4a5dbabbad2f310bd5dce31b95faaee300f40e790f0aedf1164197565185625942ae7c3812b9d5db62cf89b912ca2e82bb5c2ad20b55da63248712aecf141c4905711ae22231abb2c7e5262d127e033849eaec70ab482944a1a8be161425057618eee5632bafc5930b855d76324863f21195b56b6a8ba09bcf0d0c6f3401f8062007c08a56f98c2656ca4d1d6f913455d6e15790b69bcf379c9bb5759855e3b7ab84c34128bd5bee76f96cf85625452a16c63728595b1e324908cad4713f4a75484b909622a2ac5c6e90eda1c52aa6c6e90eda1c4aa3ed68d02c54ef640393bca8df553429153ada706494445440a185a206b4050539d89ca18944e4535580d2126a96ec03d0bba178c2a5816525b94cf61a196c6a4271394312939c9d5b064cb674283a6265a8a013c027214d092e3b684fb2b1507460b494f4839f1db427d94ea829b185c7564027804e4372066c29f054e423a013d6bd21de1dec01e82a729d64d54410957d2bea23044af85270b76184c2a584f9116a18e432295c329da54d445f921b118e4cccbac80cd004e422c83f90890b424cf42ee40cd904216ec309854b0976477c8ec91a90bc2073c0b281d1206a484c0a5814d019a2014a3741d18396066493f947d22c5009ebac82932d7a5d6487781d1007a57d4460895f0ef6149c15394eb26aa55f42dd94ed1186481cb848fa9004e46820e8c03d2bea23044af877b0a4e0a9ca7593552afa16eca7688bf24360a4cb8491a1128206b40e592132045073e0d681e9275a49fa013c053007a11e431b80911282073c0e882832df6009c1255759ad7a00f487795f51186481cacf90ecaeaf0a349055755a3c2190c84755a5833e5692ba9c4f726210fb621883ed270547463b7877923a157a60b495e92e995d462378203006d5d3e3598c9aae9b05a4a2457478fba19da9f4c9f310b9491e92395f48b3f13ecba340c98192031c2cf46ef8dde4fa2ba5c38506d95d2636187a8ae83251491e4abf8eee2afaaabc0d30ad538963b786e927f2495c71253d1ae82555c9e857478dd21d3aba2d2550769260e9fc89832e815d0e2bb81ad279d5d062cb855502e61712b9fc34102215cf62c58610ae7720a40bc85c6ae73218c1a787e10bc15cde12c8298ae6b4ec438c57338a7a47ec08657318fc615aab97c19b06860a3c6f3c0311bcd5b8e3748501124149be3748501098548a62a9854d2451092e93783412dc6092a99ad58b2479256627881970b4e027499a85e48b3f167c4ac572d92be4c9ab95c61b22555ca634a84a0ae4f54d48445473a8e61efab8ed5112e3a4cd614d9334ae4b1dec1529600ae27080c31a54e18cf61272910c0892e250b5e2d094e084db112c0c2964d2ca6589c0fd826f04da0b5c08d9220ae470a94414938b830a4e2ab90c871103d5c7e08d88deae375c6c123571d89e206742f2571b80620452b8cc75b094151de0c79476aa6b1deca9a499d85ba267499456e3833e0d0c23b84790a9618dcb718115072656f2b8bc8bd13a95bd637491c7210951f61688932827f04fcb7a526f85ca4824937947cae2b101c12357138b2e55c2b88d3230e315c3e21a840108b94b16962923c94c3164c530570d87a2274ab85c64920c15c26b0a852309ee468a8e3c0430c920a848e357078c3644d29abc0412641377629193570619343668686b31bb95c16023813d019e043ab81c77d13c65c0698993daadff0a34140836cadfb06440b056fb848a091c1a182caadf325e407f56f7824a0db2b7ac3411bcd24ce1528932ade704f40678134ade306ccb7056ef82fa4e42b76d31324795bae0ec8a58aa6b48f402186490542481ca9a91c6add31ddc3b69144adcf1dd43be91f6a9b712b414b94db09395b9621c82eaad9b012414696ccadc70d0cad756e182d64e42b6fc2e724fd5b762208433114d38961528e24adb74c7c01b53cb82ce4f2ab4ac5972db531ae27a818f09e2169ca88969518d503be00980eeadb705b42e256d9824a0354936564f89e2593a9e1c5930c2e05fc2aa93c2adaf02242cb96492dab55c44ae428f857a4dda141c283051d5b4eb24875112b95b460cb96cf8b4e1792937c68f24dd5b361a08240ad9706cc2cd85f6ad8b05fcb6256c981a2063c08756c781a206446f356c58aaa4f72b19c5ad2c655b0e1a18140ad83198c3df56bf8c920a8438954a7a94e1382b5ec0b11c8d5aee21a845cad73063c51655f9abf25852a3cc5a728f15ade0bd816903063d42497c23f125d503600e940c9e930a1c1a082429d1706040bd8f48936302444d88e8aad6b06acb1981a8ad67132426d8734a99b53340ba818d20755336808817722d51c6e27787310e361cda8b2c165030205ec7459165299a3e5ab58c53d0ad54b7604c92dd08ed4e7e9fc939f27a15abe27d84f923d15ab615c96ab90a61cc2a75d4eb0a455a1e27788532d0e5aa615c9486a83313bca0c56a783064f72b52c4ef0e5e136c2ee54bd898a52f2b51c4fb0ee2147a171c7a10a320b8c37a9386ad43520c57a569f89f2166c49055f38f3a57cab28c2872ca15a762cd81b302995a6e5d785c6ad33186c30c90f2825704ac0928de6ad2f1d8c42b85f8ad1f03440c8968ead270344b47c05306860452b46c5b12811))) (q (ReplayFast.packedGroup 6 0x3ce07990ec92df019c25591088e3718dc2a5871a81e7030407948b386d60d8c0a040f381e63b94459896f13eb500c874496f9f5e5e2c7be48b39dca55b4459879d12de27d486e496f8f3a25bc14d944c916755b4a2d8ee50f3a03cc4598f7913eb00f404a88c3240e11e431b88c112be55f42a595b30c2627d2459cc5105361e744598f78a80f13dc29053ff81b215c2868c1831ef931467b982a91eb527d642396a492df18dc0bd944291c30d8cb5548b3ad5a22cc4b7471f89de1cc4b5988b30bc503ce87680c12ada3b94470803d01e650b44fa871f052a011c3ce803d01220254abe88bf0a96232c4a78c512336487c2f382d10cf61b7c36e807b280e06a40688113073a0ad4b3f95f298a300f404a88c112be421456a91a093eb1e74b43471f852a011c3ce803d08d612b403386df0dca02043458691012a230c90396870e3e27d486e471f811e1c7a4fac03d012a230c9038479012226c40d48c0b184a0ad41ce8c5104265e2c844471f852a011c3ce80d1006e081c15a8243020227d2079c8e1007a50b4470956d01e61e74b498ee50e3e5be27f6c6f527fd1c7e38f9085007a51547f6471f89de4ffc01e80951182257cabe854b0e3e5a9430995b321a15be63ce944cacff224c19740f389de1e74a2d8295008e11ac25680670dbe1b94040868b0d2255f4103854b108e5a94397967f09be03cab3fc79d112259fab55c36105e55a4e277947925de10ecb49569b838e0db2b49d6ad075e4e0c37c872ea80f1e74a038111073a5a1e15c95e6acff1cbca25c4db0bc93cee27d8f3aa10b00f404a88c3240e11e4460895f117e253c465957d2d4622ecad948e1a1da55b447080c1210a516c77290dd2f1643a2842c79d05520a6c01e8ecb0302510c049863711821cc44af9085108e4222842cad521094d8e34f86dc91c3030447048b382ca22ca4edc18321d125a60b4903891c325a4470915f13b646fcbc59363033e47529b1c29b12de5e2c8ea496f807a4d8c31b8479240e2584ad9958d0c261da4b4348e18536073c47091592f1645843ce896f02ca510c31b8731108e456a4b7d78b12de456a4fac0d108f218dca8d873128964bc24b7c79d053600f423084ef12de3f9c0b489f52886024c2a586371182546c4af96f90bbd25be277879d0536169c9779479087625bc31b8479240e2584ad98613108e178a4b7d3830e61238614d956d0f3a23840b2896e91c343743ce829b12de00f414d88e109fa0a543ce804702d2060c7f8967f1286481c46589612b66078cbc080a6acff034423c84770c6e152ca8d873102c20fce1f98114aadb073c8775313895a126a45dd787117525bea2186372bcd23863ce88e12d0e18dc3098479262656ca4b4ceeb1e06073c4b4896ea94b197cb675427acfe11e24b4d42712d2510aa13c79d053605a40c18ee71d76238442984ef2d52196ca4092cca7cf20d43df536390a613bcb5689d1104a1da426d854b294a5a0a4edc1cf2201274642984ef0e6d25ce3ce93e692df073c77649698c6e0a6c776879d2bcd23863ce96aa904b214c38d4715904a1c52425c1b92975073e060884b039e276a425c84b055e456405b82af039e212c01e8969262623824b4c2af0dfe56b4bb08ede91c3567c85d41cf8182073a405c3970281073e05b90dd039e202c77288b5007a025445f88c112be1a8439d957d1196253cad988bb0526434a45dc5e72b6a52ec90f82550466271c470480baee2073e0e7884b055e3dccbc78ede839f073c06090dc8e0310dc3b145b5807a509a0e7d69313a2212c05b803d012a23044af88c5247e22fc4638935116a18e4322957d01ba082423080850b6a0604b4d81cf09ee1c04a7641cf81ba08240e7829326c6202a0e7c03d039e082440584fd1e5d202e01e88b5012a231491f88c112be0604b4d88bf118e24d431c86452afa118404294eb0e031c0438489210a6e156c4b4896f117655b440588bc8b6b00f404a88c112be22fc4a788cb116a19140e7957d08c202144b984f729da148438089210b6a3c0a4b9d163052645422dac5b5297656d42f58972ad27212c157969301824562b49c0b72f22257c46682af13a20a54425969328865bec1498edf216a56cc0f194baadf75e444af82af10965beabc8c9d100920a5414d82af109600f446089452ab2024c23c847702ca05a431b854b1e920914a06970504023f9c85c836d0b4e058421d815cadf72e848b15693855e18dc385958d2df55076281851728390b7e16f9790909702dc77280c121ba5a4c01e80951182257c57a96a315aa56cc0e787690c2643a487590f110d61164425578d83224bc2bc0c2d12eed5a4e05b80c12d263b9486e978d2ec705ec7bd5693aec60a2414d86ff08e25b3c31b94432d260594bc0569385120a6c9bb803d2d9e18dc23c920712c225349ba80310686577c02483b7288655640b28169021a0cfcb49813d2f26437c7f6836d075251e2bc9c29b2b1a1db487897772f230b841b6578f82f65e3601e809328862304385895f2b195e2e56a9789a6165562bc3d21f0e86179a4f2c1b113c95e160b080d90f7d14ee29d8e52a70b4bbca3c93851d595de6b6790b6ad270a2c76f8ebb1dce5beca3c97792d2527464e8905293b7276c876578394520722b4dc61b10525a6abc0c05306865b3c9bb80310406496408a577f88b2) (q (ReplayFast.packedGroup 6 0x5a9ac36c8650eb960de27b9837240561ae4659388b0d303440c785ad035a0572c33c05f10d6145c08bc7630eba0b4433d8116b0cb141c04388cb12420044a2c459f8eda167aa6dc06729b55b8e23196e2a693145c9a44ffb9ff602dc75f50bd9182257c293509fa13e42f2c31c29b2ab9618645f88c3129e481c2f386a308f153b601e94ecb0bf129c03382910cca4d0c9e2d2e92c2613149e2535f89664d7ac19c95f30662572c2ed7010291616e021877d30b3190ca1357dd8c9e5f7231ac2030d2618d2c2bc0b3004d16de4af85b72c1d61563de8670a5b7489496d9202aad71ba4ab552498ee60b6492458538f7a1ed42b754b18a1252c2c28c4fd26420004a99584f8eba0bb2c26c2a11c695c56b8a8244aeab5d74baa504d9cd641348c1584b887e0bc2c24d10d225615547c4545d8846517271cd8491c714f6601e93d908f5612631f86431c75592eb2580a491a305fc4684c6b8aca31aac23c63713a161162d381930bbd5a9eb5381832932261c00093752a115bf62d896fcb0874ba4253806729c64f1aa47c04b01a2064c2b2948f07e70fcc96645c5837218542c985c512fe261c91f88cb11e6258c05381f70602585ac20c6372a0d60fea8392fd0e521792316c04b26b612043f1862d0ce160f628b886b0ecd60ee37c84d300ce2c3cc08853d093543962d6808f08d64392c1cc2c329b160de3ba88cb12ba5922c1ad6e111de23b4c19c8e511964422c18c8cb245d60be466895112be60ba00cc01900da492c241582faf0e5632c16c1cb0c1960ae0459517274f4e9cc0758298c361decb24895f26e24afcb91582785866096424959c9393188c4e453c7a5d24f1c58758238eea13ec2925821832a591aa7dc4ef29f559a603096688c670984319869aa71306c4a5d4717812e231c4629323247e4e2438b43f3833e03441f99478b03f02dc079549f8fb2527ac0ec38f1411606e1ba80e3067560661b18698933b18a44ce5817a97a1d8a986c4e70a5e1cd2680c56d01a204fc04792550092472c6808109027a0db4b7f8201048e00dc3f18d309a0315b4068925528664cf42b5853f2619315e33592e4878734041e18c57189a0eec6274c57879a0f0462b5813b026314ac0ac05306860922711ce631c2205cc711581387820f6462e46358dee18d2c08d49b25d14b8e2d093d325c62502c07c46909d254aac06c775245e540c293580bb0163a5c0bd8fbeb01705fc0c18e18a8cf0124a338080b01320241d058078606113ac02c66b00ae0912c01c4ef108e5672c00c545025a036a159c04f05655a8e01d96a2afff132c26484370862207a25ec77700760ab4a7784bd29d55ff6034851509395fee28b9386aff30ad4145865f04855fde37a84ef2a555fd605b8026afe7147406157f1813e030abf7c0612411557601e9443012a0594aae55638efa4922aaac61b0082558c2aa84bb2aa92f8e27b956297a32f440f381df18d92f465f181e317a15fb64858932afd74874929555192be55444ae5797807e5e5abf4d37109fa021c30d816d0b2e592426187030b8d5f9e4ae960ea9ab535445f57e589de50fa975c03925d52d861dc8b6112ad31be63783c518ad5f8e28e8626afc31f3c4ff57df85862a0ab20c10f071204529aac0690a2a11ac0469355093a4c7c3489640afbb196ca0c57db855a54a490bd2172a995b6e034851508d602349aa96312db55b4e0b696d28017002c0089570afb305a480457d7830242cabeac8bf2ab15f4e47681f4adfb03441d596fcaf470614bd157d1915a22a43fc886f06d95f3e30c8e8eaf8f5f1c8de57cda4ca1792be5c6310d315f263f287beaf6b1994bda57c78c2e46eabe2c9a527df0d849f757738ed25dcabbfc19f10a60d0cbbf469d8d3a58ac92e8244af8703440d457c182d24062bdfc0d302295ef626885e4af770a2c33296cea94b0a2ca525675aac259d2bdcc6410556553499189652a495ce61c49738af6f072c05757b580ae13a424142838c360a0c9fc57b390a61c6abd8c61b2c315ebe41085caad4b18dcb52579583662edc2cd979492db3c9427486210bba22a42ae88670f7d15664b68558af5b1864af455c590425712bd5c1cb2c655ea606896fcaf4f39044148e48af4b0e0413a57a39052172ab4fc7b70b114db6a1289d0889311249b655e98b3606cc0b480850a0a57a40498015117e23044be969f12be17e439e9614ab6300ecad841d183a25852bd0cad704262bbabcfc1290b195e761f48160af3758548bf504d855a4132bccd0b305524132bcbc3350441032e0c38335019602629d8d3b12a99584602196108497092c91e579591ca262c2fc5793817638d2bc8d3db1d213a7e27d84f91d3d40360b58e6482df05bc8064969830625a294ac12528453d4620c961d034905d694a8175031a3d42bc7c5430b111c6e01e88c1128a024c23c847702ca1c6abc4c17b030606047cb5771af1257b28b2c18322c9505e46194170e5d5bee3b494ea90a3084c846483f907e214286dd0db055a413ab7cd6f9075a3402b7ccc1f02c2308c9c196ad87a230cab55d5530129370663c8c770d5231ea67fc18303023c1267eccfd1b8236f43568cfead271f8c2b587bd0ce959fe13f940ca9a7534c0b051cd880e044a8b4c55523ad3e660bd81811f3109fe143827f06d944260d891cd2bfd31460c0818322d1) (ReplayFast.packedGroup 6 0xcb403d8cfc8caf32341948323065a0e24b158105269213bc9f1865702020d244318f25108e17929f1c6a1064a09149f1925cac570d3c95c87e50e614d261968329020201ec67d8b71269233f25b8c91d16e14d266468657020a0d2407a832d06361a8443193492b1b534cac1ca290d312dc65368b711471534e34a86f50a2648143b153498cae0cb418d83230d3a4a2437a93492f3e34ac2a487bf106a2194c0b5305a60a51c460986a9182951c635a9582a60b305c65486ab19494aa621a8dbc95f3182c5fc915c94e34c1457c8b45078e29c263bcc0b0d5a31da946c549103e1efa902c4372e95382e07a975104b611ac34d4dbf88660994ba54dbd82b6074a601c62b02b2125434d4995932a36fc3578dbc96f718dc6018b7a9bcb04049024db99b72379470581791c2d37960b892a89b73061c0ba4db798161acc63d4d95869e1edc06d4c8d81060e241a687b52c8a0e74b1286a1191a0ca46ca4db59b7236d43548db69b2b365434d846b065a33ec24a922b04b5378e0b48fd2991b0e24b22810101ea041456e839d2c4a055c646825702b2365619683249a3b32943538c169a2f0f7c1e38d9482b7534c0ad4d13993e317c1e48c2a82b309840ac4c8d86520cb426c84c70e5e0c8c04e8b7b18062cf45778bb507922a62601c6b30d5e2b1a5bdcac917821ac45d84157871210c40ab98bd06990c966898d1d1bca345c6f142b38b8216fc5bd415984ce096a0abc4310712472cc60928d071210c41d7836d08ba323460183ad02ae1ecc1a781051452093413f881b0f7249449c1815928e2218c12d8269099e131c2f283250ec662e41594325864a1e943ca962b244d0ace1c4845d098e0acc267827f05ea218c3b18697318a0c8cac698bf318e1f0cc6592b1156d632e2e08e8d319306048ad58c797062f2457b8bc1162e17043a283df22d5631622e827f0d76630e1919226b1830e24218831b08b962fe5c38acb178e1f1c958558d9476295c5398a6f0f9a4ac2646d8bd2631322e15788290e2d300ec5f843118064bc41d64c0389a2135cac64bf997f2300c64585f5192d300e2f885ef19192fe65fd8bf90bda300ac5fc38908620d3cc5ec7b3075d62ee30a980cb1731a8434b58b78926162a72cce5905460abc89f4e599cb20a9474e58b5985230cc2dd8c269e4724bcb12425b820a3c8a12bc25b04ad612e12c80ab309562ce4949686b163278ca7b95b4b15f06c48fc97d2a76f1bf4270498b8372164c27e861b119a257c4c580a7276e5922c4ac00130ad52660bf94988e071c0c0a653ab8c464eaa9d8d3b1174156362649894a96b141ca5a467f80be19fc3b8958cb15b4874a2c411780be140c08b57e989fa06c49b580a3002a2334465895d2fd162ae0dc94b0b15313f44a192071196253c4b098a7a97656d42f78520b14b13dcc3358a3a166073c72052c784624b1a12bc257006d62862ea856cb13f1f1435787ee90c31d1421687ef13e62182c4ec4ef0b42211ca7d85e30a96059498a566f8f1654b210dc7990435546627d87712c914c1e2739306a9e709641784d29a6f634a43df87e7049148e6046851b2471528630d94f329f9485e90b809690df21bc21f860ca7cf132ca8c4ab1acde2ac4762464f8f9252a4111d4a113ad086e10d94251082196c398421b8e661cd432d864f27cd001e11180070435522e3248641231137866bd83b91b4917fe2ff948a99a71ecc3dc8676997b334465e874519a5346e3de87b50ad5345e3558d169a2b06e40d8903c9a27344c6f08d150d4a346a6f0c6b30d5a3782689c6b50d521abc68958998d8e4b2a5b0c741313116361be87c916c1125e98f8037092e04cc2c6589b8e8a626642e8783312f270c4fd4acd83362b32c4ac3ad075e03442d89474a8d711a4a61946aa98f16b4a869477039a6084a63588f89fa60cc56a48bba62a510c8e288c11176623ac49c613312352eca819406b11f257ca03588d8dea145ca0a588b8ec61d74132869ab11313ac58758878a0e060ca5a588580aa526c241588382d2620aaf4c619007a57a2bf3d5712fcd620e8fc88bf2b95502e268940ab103017cc2b558da9ee5632c3fd3b12c1d61f69a6987b89b60942c3cc61f30c3143429948bb917e253c465986111750b9e1739208b0ef16c42d79244959b13cc1618acc922324444e0493f877e113c49f89f0b0eb2014416958107454fb635982132e194b1e1c38ad8906320c43d588329adb1abc39c4b1388824fb21eccb1307820f6c1ec8c6496272c4c62683df1ad92c4e1e483c718a92b461ed83c91ad12b1662582ff19592aae3e492c729512a9e5538ad115560bec5624ad1860a0bdc5894aa795e22a9c17f8ad0b0e70eec1ea83cd1ad9615e57a950328b1610e0259842b04f5164a819614b02313acc0856c78096129c0338080a13f5b1c8a64f97830605ec7cb4d3b9a76427aa47c4e9291d5f861e297e0a3a31dec8e856e78ef65b9ab74c77b2dd11a36284868c8c6b195c31a581b816a615aa51c0d129455bce3e9981aad0f10a4c0455f389e6609aaa5c7a12d0d018e03196f2a8f70ad4af94b0387022c0a9ddc1252a9504b6096947a841b00fc10645d38a2e4eea2e6c5d30b9955a63229568a8eb023ca3a540b88d2502ac38c0d129463402a93c04b0cca0a44242824310c64d0aa5ad4b515da22fca93586f8a96))))) (q (q (q (ReplayFast.packedGroup 6 0x27e25b8cc97187e31fc6498c91181e1f1c3a293e9158b1ad41de4a7b873e1f84a62838915b2510442a87fd0f76225c4498899319a082495c804f086a106cc65920502ae0f1c03c8ac516e22fcc3e38a7a97e730046588c471952305c18b824f05fe27e447f827696e317a48fd8bf8958b632c9f14a7b8fda27544ee92f312022bf46258c1b158a093cbd243c797e6319c6318c610be2217c4fc89d91ada0c8462f823718110e7e4ca804f319a10d453d839f00f62fd21cfd205009e2654c668a7b29ae2dc41e3815702ea632c20d84351b2a371c05881050712022c03c807b00de372479198c1318a0824115839f0139376e44f86e4873f0e7c44f98cf15610e7e6ed8cb11942306c3e2839e9bb720246ed8afd13ee24acb1583a09bb717a45584dc9820a022c4318035098e6374639c2c701390f1e4319441073a01e403783c72cca295c5378a77147631cc52d4dc780f631626e2cc5d2e52325263bcc7718f52dc63508389132a29ec0278175028e2dc4b1282991b6f01ec6624b71a9ae218c045920502ae63844ca8a7b28820d243508147319602c4082804f319a10d4902809d00f201ec5b888a1319e2ac45fa439f8fda0e044ee89d71202265c13c824f188230dc624839f183929ee08081a6932b0e2453d89949b6b324c62e8c971b671fb44f98afc998b36dc63a499582ae633421a83891329013ec66843502ae0e240b2804f132b28b40a047b5932a36d20a2c4f30e5d013e1c48145114233146ca889f1b66013ca888140809f0e240b2808b0f6a013c04e84c700f201bc7918f4c8f6b022c1c49645069a04143da809d040e131cc6b4db3828a228444f8389297201ec03c86e519f640c40b5915e9b135004a5c84ef0e69345e26297bc828b0594c66843502ae535c5168145198b33140b581811c3d3316b448e40828b055cc66843502ca535c51680f5020a632c90288630712022cc6985e1017a6394c6a97ff08d6019c791825b00f605141e388f7a07206148b043c781165104c624145a4fe05942f088f70c920514838822b013a633c85c84b92d322ac41e34145828a078e2de85c11b6505160f18d89198a371c0a288292015078e2df81e3199123de47b89ad935a16f42df8dc8935b37142e08dda91ef49fc0b285e111ee0274c6790b91a2e2ac465d48f783fa0cc414d822b073a41c445180430ed2088447c88f7129626b438986e931b60a4cacf9036b1b740ec0b5916aa07345840b59038a0e33f740b59070afff055cc66843502ca535cc69920531b65ffc1c494b902ca28b443185e1011601ec037807931ce1e3c451839d04566372c73c147206e54dc319869b08de096ac72d50729724bf2c6dc0bd02ca634c0ab98cd086a535c5168175240a0e24bff94b931b6059443185e1071251041a6839d00f601e43da88a30d3e1e64a9b9036afff022c07a8105086a218c04e84c70992633cbff806f2f3e096cc6285490692638e10187beb1b7218c04583892972636cc70c22b31bf01bcc6ec34901ea041412d975109ae1364b32928cb1b70e241a6839d0f6a228c34f87a900f601e437058d381160594a6b886307122b64c6995111a7e636611598d780de096ac69c079319a10d4a6b815702ca28b4449889707122b6404580f5020a634c04e84c71e9a01bc49758d5a166061486358d3912e224c1c48157319a10d40b294d7145a52e47a6c07b19f61b9481b418ba2b2062c0bc8f4c9a07340c2e08d10b1a3051481658cf898a132430658cd871205d422e58cb82ea0e24c63c43308b963161c49645069a096c3da8206b183096c01b80492c8962f621a81d684c710cc131974a9b2b0e2407a8d94ae530f24614544b9486093c51d531980da144cb94509f82b24812711c0b71c0a607c7884db98402091269fc4c709ae177a32bc16d1d7d05d603d865682df36e469f8175031205ba69fcdb91c4532e607a81408caf020c1968656991b093cae74c518996512a32bc65702ae32343ed87e5197259140808c5128f234fc84f9318a917309c62d83c9190d4c6619183290dca403c846509f9c560a543724e718bea578a69fc3232a21314664687e510c632e4b228105090a040407a87db0fc2195c0ab832906461b94398908d201e40dc51692a9016634fc73895ad18a2350c84f8829291539c671c8e709a7f34fc68b8a98a01f302c63a8211184932fe262849c997332341a494d6878f32e41e38cbe991b0c8c32b8389069e055c646947926320d3405d8863201e38acc5e8a3104022692c5fc49f0936144c92e58bd87120d341a780f5263262f2807d00d051203d437286531e4a01bc49784c70bbe22642f2500d9126227c2f04e2ba01e4034715500f82d2060480758bd80de294c49758b997f243eac0bc65f0dc931ce1c081210bea25c2638cc7118fa16ec6395037a06e403c0b69166991b02dc6468389069a26941008455069e03d498c81572552056c037825b146e3fbc0d88ee4991b0e2422a834f01ea4c640ab80b70176323281bc18502d640da32bc6a1028e195ab15cc7d18b20f24612465787120ca41968657069e1f949a4c07b19f532360ad89128caf4d24194832d191a0c6c32b834927c701ec5b8c101020a1a844318cfb16e233f4315866f08d212040ac84c5099648143b18698a69332341a48657065a0ca4350934900f633ec996928ea693) (ReplayFast.packedGroup 6 0x29d602783ff07f6228439849c5871204240a0499580f2013c1fd80751b72049c1c48141009e0ffc1fd873100ea0ff44128a8300f236e403d8799113a59e43e8875307ce0564bd49537211a403c475d29102da40c2431c5551e9d1f4626684df0e6d1ed695d8e148ea7131c26c87368e7313ac2434427ac52633cb3b860c88370624aa7943b01e105d664f8c810b76323a027c1750712013c165c36708b907f621392f882af17c42178a1881cf0f2c4ff404f85961a840a382cb132a07f453a8d95009e05d41c4807701ce133426381571e4636da0abc04f132a36540fe8a75059605d403b815700e633120abc38902ae013c4ca8d9503fa29d4165841b02ea01dcc6594b900e6302cb158c39184a0bdc88340778d420e2414c807700e201fc11384948e4b298c00d8036892b2944529803681cf0b2c4ca81fd14ea013c0738db6878f08fc68e8c9c847f08fc60886a5182508fe35686b31931039e4ca81fd14ea106c43183c705961a846ca804f240a055c1c4823f092a039c03983890fca0d3cb12822f10c66372073ca6d01ce28e224ac7e5251218ac925846b092a124c3a98f2309ba4a3211fc3890fca589411f94b908360b2c350899503fa29d40278863090231dc947959d24950f1e165899503fa29d402798cb10c60e2439287e52c4a0f1c1a74725a6920b2a20dc863009e26540fe8a7505960e2456c92b9112e632c3f083c708360414350822700e201fc3da80831c15106e43198cb009e26540fe8a7505961f841c48ad92572225c9a483c7820a1a84902822f046e4c14944862b0d32534c947846b0a26020c3b18e0b0996300c24042cf98fe1f1c64942cb8596224c0ba82cb11324ae4082838915b21f844ca81fd14ea365402798cd086a106cc65920502ae225c16785e917f201ec037807901061ce48fd96652ea249fc3dd98c11e46030c372850b2c5e5634b18939d10a90b3e1c48ad910c60e2403d806f00f2020c16783c70dae45748ed86e5302e52e44978e59147d1b5ec679860878f030cb3497ef24fe02bc79092ad266e47221d3c7452a910b3e62e8a7b192d0b2e1e3886302ae4814c66804f132a07f453a83890dae52e41d385e102ea535c165834d059e1f0445187250f321e7c3c493971d2240c48f191d5237e460430d95e91b690b2e431822b0106637403388a3045629d421a87390fa2182c8ed879905951f46431979f2566637a39cc5e92f3e2fe21e3c3a707121b5ca5c899503fa29d46ca804f319a10d4c65920502ea055c43187db073a0d3c1158231113a051c1e387d12f3e2fe439c47d1886a4acc30598dd2b8e01cc3de8543138a1b7a39cc5e123a6637cb338a5c878f11ac93f806701862d44c6043a787121b5ca5c899503fa29d402798cd086a106cc65920502ae218c450889f11d60e9c61d8bf11896311c6208c450fa201e460383bd13aa4bcc50c953f0bd217d439d8741187a310c8fd979f0f7a124c3728698874f0e24431841b297223ac1d38ca11902326c64e931b17e60f1a1d3c389083652e447587cb0e7232a46308bff195a0e9c03c8c14874f20141278381077a275449492f3123e28640de83a68e730e2420d94b911d61f2c39c8cb100f2306c12789f187020ef417f92ae8e731c243a2931b13f227ec4ec89c30efe0bfc39c8079182d23ae6328cb31892327c6558caf10121d1442e89f913b21ce236bc99503fa29d402798cb240a05d40ab86d70c6e23ac5fa89f116e222843988c27186632ac38590ae984f309c3878d3b1cb9309e61a8c2f0e8a4c6c5f7c709312e1dfa5b8c863291618dc2f08dc516e216ec8544b71986638fc8568d3b14e31e6439849f182ae632c027899503fa29d40ba92050dae23ac5fa8863291627c415182fb05ee29c445085e11b8a39242dd8079183129c665583c918c127c636b886302ae013c4ca81fd14ea05d490298cb11d6522c3e88bf5319a10d420d8bef14e227c461488a1185e0bfc03c8c0493e330d42f88b7091d718dc4318c371866309c61a8c21100a62cc4f3920f13e223aa61bcc3f186e1cc261fd1071d12458261bc799217529c61ce83890fb60d3c51e8a3f183a29c4602822700e2096a538c2ff113a30ba36bc99503fa29d402798cb240a05d40ab8a71220e30fc1ce86d7046e227461b8c1d180a0bfc61746d7988230ac17d82f72176326c36b8c10987f441c4318389187e310461582f700f2304261fd625046e300461bce8922c2197c85d4c019866309c61a8c21186230143e698b313aa0ef2538c99503fa29d402781571a26055c4ca81fd14ea29c4902886307121f941a79625045e637a5fbc6cf028d23ae4758c2897eb30dc62483c918392fce3e387cd195d2dc66198c35186228641e3c9f30fd907f66f281fc862f0bdc64641fd862e218c1e3900d03f90f1e44b88a10bc107f61c483173196013c4ca8d9509e2535ca8894b905360f1c43198e50116633420d920502ae0cc45b8889900f631442f2807900de33ec37284d7318236240fe822b211a46048f08649246d2dc62f08c5d192e4b1c53dc80916e10f1e18b808b10c60e2430997390bc234fca8898d915b10e7e1c0957e862f013cc6684350836632c902815710c60e241cf87e1298a2b64104944110aa226444988970ffa01e45b883c714f62fdc61d8c89190a320c6068317049e0e0417f86b52cfa)) (q (ReplayFast.packedGroup 6 0x279c494804f076e0ffc1f383fd07f6056c4e288a1111a240c40b89e725e60e2402783b707fe0f9c1fe83fb02b6271422988a1111a240c905807f132a329465884290e8254fa4cac9ed13b21f0c4b4cdc10fd9240e6108c6118ca319c62d8c630e1a1ffc5f9882d13da27645818c0900fe316240bd68718351ee621283a0840b1c341024671860a1ad41c0842713aa277448189010ce235746df8d970f6b094c13d4671860a1d14127842d05b5178602783ff076e10a440481fd2a862bf442e81430bd262f465e8cd11b7e1d046674427809e0ffc1c487c7158a0ef43568dc31bd60504039c07313290c56404892925e607f4aa18afd1992050c2f498bc840b0c544184075871205042f0804f111a228422989c507f60ff41ff8c510c42521c02783ff07fa109c68b8c51068603d4082801b0fca0e241028f2500ea19c23d1c675144a12022f0c07b00f2013c44688a108a611640ad8389239626543718cfd23a9056e44f804f29ae042400d8bf707fa0ffc2f0815b21d11d4e72486e1a1520a7c82a4263959a4bf433b425f8866098c12f4451ad6e1ed2140c2a72151081e40b92348037271400d417580920a02038c16d02fe3d2a00dc04f07f60ff403d94d7020a0d0c00d808b013a131c0388079154e1b8491598d680e3013c1fe807100f60ffc0ba815b82b631c20bac04f07f60ff4a6b810500360274264889f040e22840ba83e72f5201c403d8485068601e467d908d201e1144bae816d208511460b6901c82eb013c1fe807100f60ffc228401b80e201eca6b804f0686006c10383fb07fa0ffc1c480790ea605d422c8453113e300c5b88e5b1d4242341508d431a8e170461547538712535c082804f068601e4038807b090a006c10383fb07fa0ffc3a98e331ce6568c3d18453113e2dc23a9c2070036013ca6b834300f601e40388e390ea625a43dc845917e925a61fd83fd07fe29c4412c45903c51d4e103804f29ae0d0c00d8e3900f601e403883fb07fa0ffc71d87530f461ee62988dda8f4729c41088a748ea7081c3dc8bf488a331d46d585c11b7501c6038820723ae013c22c804f07ce0ff41fd807108a21d4ca6b80f5040e1e8c9548a2d104a0d0c05448259a6a30acc688cba8f4702e4bfa475380f6535c082848500e245f2228c07b29ae0414242804f068601c4103917d23ae192484441e3b09a49d20adc1e31b5e16fc6d440a9a1520a8482a401b871205045a88aa700f601c4103804f07f60ff41f3810501ea0d0c2428079003602a4372832d02b502a66128969145a5ea495480a9104a48aca9b818323d5056e04886e523061e8c5fa401b80f6013c07a8b51154e024403883fb07fa0f9c1c4801b08a20cb43a98cfb02b623ac612415b816e056a00dc07b020a121402780f516a22a9c038820707f60ff41f383ff076e0e245f88183003629ec60387a30dc929ee027834701ea041404883fd07ce0e24475808f145a29ec21a820480370e2402783ff07ce0ff41fd820700f62a9c5a88105090a0edc5f8818301ea01c467d9537180e1a8403d8105090a03d45a88071009e0fec1f384530f265d2c92e8267104a5ea4be08ae10c7e006c0ac4c07868e02441f380c317ea023422997c1040a29ea601c8a119f52fd6bfa80c297e330c46158c331842301466287c50e120e0461787f311162754c598c3496a32a9c048807b040e013c1fe838916a2535c0828343180633145fa82ad17e20332601c091065203325fac09107fa33140668451065a1d4c880441b8072106a5f8c3fb08a20cb43a9908d1b725d2a5a8c071009e0e240c18b51054e0ab45f8834320a92fc6048807921521144196875319f6602a5b8c8a10ea52d46038820721ed2a9e3dc807b009e0e240a3814108a62274443807900de265436f49ad804e44520bac9ad02e929c6c5a8aa714e23542553c5c10b7e351253acaa714ea16fc2dd8c0c954f342468885bd183129eebd496fd281129d66818c0e94e316f46a54995809e0d1c07a810507f60f9c1ff8dbf2e96098441284df103e34c40ac8aa7214d137e26f9638904b137426b80368ea71b9490586da80eb013c1a380f5020a0f9c1ff8389040a536cbcf928c80e30e2465c8753009e0ff41ff807100ea187c27291fb0a865f3203ac389009e0ffc1fe8753138a109c0389665303a04141f3947907f6345c3dc8621317a5e7c033845304be01d23dcc459009d01c63a9888d009e0e243dc80708fa30114a6c407580ea536453d47b9868e0502038c04f07fe0ff44e2842718a20fec1f383890fa201c41a8810508a60812066c0cd24e90816237974b2396081401b4427899a2092038c7b908de1ef40249603084e01c4412c4dd0bc91f46792928c85030a046dc4753809e0ff41ff89c50bc1109e26384cd00e301240389434840f013c1fd83fd040e27144124207809e0ff41fd8753084e081a3a9c0451505109e02783ff07ce0ff41fd89952cf2057c21a974a840f29c402783ff07f626549028a75071258a4b3c8b510e620cb41038a7b08665d2a103c07b00de01e41ff83fb0e62109c3e8875307fa0e24273879b0e6e227437b8cc5040e2824c5c4a718712013c1ff83fb2c5259e44ca920514ea2d443988a71113a23ac196807900f654dc6df8a7b0f16139cbe58736840f0d0c103825a96a310d4b0f860703ad29ee061806f015d) (q (ReplayFast.packedGroup 6 0x2d5630a859316a926ce28b894330f62fda4cac6e9132926a61539225135226cc4659375245e0004afa4c1b91825cb260cc5f905a2215c3b14c1380ce12b40404c0d8b4e0344a574c0b8542441a604c61330fd301ea829400980b21ac8ae4c039cc250e48374c01a976540c54f4bff86f2601a0fec80503f914ae286852b09c11d660558758874b0f141d24bf79286481c9a689610c26501a5f8c4db28a252025e5c71b12bd2e16310989c954f00f45534b7189ce48ca036c06d0d2a12725a8c78b0ec5147e9da851e968b159497386370cb22b1638c8f252879174628d85d0954f0944ab94a7b8c6e500253ac77b001509be137800706e20c42538c1230281289625997b493df116445245d18bae17442ed93a293db1bd43c696a88b9b158c2e649c589c64b9431593c6932b1daca77498989d660442b08b0e92d31bd4313895b8a2e1e249c3492b810e5d9a29ac34300a65c6a16ec7c70a6a0b7248fc43f2ded1eae3e783d1066d0e2e1c587db244e0e722adc7ab0f5e156a481c40711f7026c0d548258bea10bc7388a1912f227f20ddc7db0375205e0a887b9815607523b2c151261119c63ed838b06a104ce099959a87f3047c09d43b1823e14d4071857d251604ea083c53d020d05561fc83b081f7150407d815501b518bea2084f10cd62c9ca8285db176517862a5984088f7043c08983430351114e28584ab0a65109e2eb856a87ff17542b543e38dd214244ad43a18516090a18ac4e530f1098e31b954c82b70b64284964a801713ec4d489891366243c46582d90d1a48bc053830f2caa108c00585f307c6201cb04415980be60c2082c3a12b0220ba039c66728d5013e23e856c8037013c1c496c3003501be63d8c0b0d6a31e200dc04f00361f941fd83ff01ea020c037807281eb11a423784d90cea19dc3cc807680e7006c1c4928301ea041401b862f024e0564027807302b61f9403c807b0f461a841318799111655dcad283e709925ea422c83fb07fa0f9c1ff83b7062a109c53880cd1049109e0548c012d163a3218ad0f707f60ff41ff8a71019a3a4a131c07302b6013c1ff88a3213e1b8a0acc01b0fca013c1fd83fd0712022c022809d00de131c18a928302b2098a18ac3892d86013a12fc03d25da11ea12bc81f1a6106f60668e4682b318bc12d407f83064a9a03bc469098e1cd433b407598a2521a039c07900ea01dc03f85c100e622340278453138a056c1fd83e7076e5d2c12681bd0e1a095c0b6815919da363458183810d6a4aba0acc25f0f86375c0ac95431b9a24ac6df89f72636358212fc805105a61d44f6842913b2375c5818d0a84af0c1417d8d0b19da335c6df87650e8234120deccd51a9a35246998b0307021ad43ff87c3085227544ee89d725e624044cb885d04f61dbc416415988521d04aa193a52a7d01fe0278453138a006c1ff807f170a2e1c0de81591a1106f602783b707fe271403b807f07ce363c4468dd9062a23ec0ad8dd507f6352c0398453060a0e0435a827b049a5d2a03fc073111a2284027845308b2056c1fd83e707fe01fc69b8d9d1b3e06f43388cf4837b013c1ff83e700fe2d1c5a28453003605664bd810501ea095cba5407f80e62234450804f08a6116403f974b0712050402783ff17962f341fd8d530712041407a815904ae097c6f78d270ebe359c3a18305216101fe039807700ea2234450804f08a611641db8429101201fc4ea81bd10ba27dc495816d2a8506f60ad804f07fe1d143a081bd04d6109c6b28dbf1bd906f602783ff071206f403c8d1e837b36fc9058cdc80ff24a497985e080e701dc03a888d114227140ad804f07ce0ffc1db807f00e6275449492f3037a17046f985e11b3506f66e98d8b1012550c57e81fd028617a4c5e8cc680ff37c42e08dce80e701dc03a88a1009e27141ff8073037a1704683807f1b5906f64508d2300fe370a039c04f07fe271445081bd00ee01d4446845308b20e241358141077a1ab43dc85c11b5a01cc6e547b984d62234450804f08a611644e283ff084e37420dec7c70f86374203bc88d1142013c22989c502b60fec1fe83e707fe0edc1c48903102e29a46568a6b00ee31143b2874b19465d2c0ac814080ef013c1db83fd08b2114c45083ff07ce0fec0ad89c5111a240c40b8ca9195a32ac40281bd13aa1f0c00d8dbf0f7230544bd825901ea01dc3f647b9a8e20ef20dec42912524bcc3dc954315fa217462281430bd21cecc5e82eb17fe093412c81bd182a0e0448f48178712013c1db83ff07ce0ff41fd815b138a114c450888d1206205c6188c33186a1f0c402842912d22754979885d26361d0460e8dbf185925a66188ac512d2301240bc8170712013c1db83ff07ce0ff41fd815b138a114c450888d120626546578c8719662fcc4f789d514ea30644b4d20b00fe25a24f7c809085224a497987b910ba31243a08dbf194d2656402870d105a2fcc3e18c84902f013c1db83ff07ce0ff41fd815b138a2284446890313da279c4f789d91252270c40b826b132a29d44028b030f72311c6df9305144929d6135888d1142013c2298459138a056c1fe83ff195e109c6434a25860a2c0c3868ca519621d043bf499598622c0c619481793ce4bcc1c4804f076e0ffc1f383fd07f6056c4e28453114222344818817183232cc9058429101221743a08ca6902f) (ReplayFast.packedGroup 6 0x4bfa8e4c4d909ae10c412b49a788d211b44d3509fa4fa2d1a659cb7f16222a5c5d48b29144e107c12a8371196654f2838c46f08d62dbc9678ab4a07317047be502b8a5a12da663c7e70ae5287e6638b2101be287a338c6712c8e06ea80cc7df08d211b42b5500f95020394546500d88de11a49c04c8d85fa32327cbc09b059917f6236846b0bf9083e2378469041e08445978bb51e9b1f9433b4f2388de11a43eb86769e3b11bc234866f0cee1b44b354dcd806a00843ee8dcc9d131364267870188661c0273ec70915dd39ce2638021064602726e3c46921891c3e5d6870f17852dee5bd8dc6868b11bc2348035004219cc337834504811d5e086857086af017cc06427d88de11ac3ab8d2084ef09f41ab82769ce35e8410782111651397626c84c708de11a439a872f057e37ba72dc0350042197c12343ff8fbe0ffa64dcee1193642822fec5fd0b0d37ae5dd86af1751373e6e78deb178139664068d308f570dc43d54ded9bda2db270bc52f096d382e3568b749be716ec52f4def8fae19d26f6c6a516e937ae3568ac69bcb2dd435a8ab49bb706e4a294a5394be14b45294dd980be0b64374811c9baf072c6cbc4d71b2d37569f286849ba71dd4a754dd19196253cbc34dcf8d521aac564425d84ba1a7a6e6c7e1048d372e183830316e61b4c5634dc9963a0f145994dc7975a2b0435a8bb09b8b37141dd83bf15f5371656f83c916c530b66168adf07822c72616c3bb07722b5a08dc3c915a62bcc5548ad714fa093c1ce8c2d15ee046c5084dc39b822b5c59783c9163537066e08adb07b62d1a6e0c3c1078a2bea08dc3811606046c4f04dbf8c36328a6ddc30515bd22ee281803d010a22ec9294db98cbe4f7a6dbc46b08d212da6dacb63165e0ee45a345c98f8e1fb20b8c171008217226d9c7dd0cdd36be01e816509b2131c14d840d282e0262142c519011a16ac9db407389d601ca035c13d00d508ee1429606845708ac11d80369b5b047c1c192a10fe131beb4c97c698cb019c9894c2398de0ee41e88c64983f307cb568c228c5b132c3164dab830e56c26d4c08f0b4e5f926cfd20712c2501a6ced30d096d365e019815d07ea058a5a8c6f50a1e2d426b6cd6d28ad365601994ae9b1f177408585e29b1b0444aab810c9b17197c7484d8990e6533a6b6c0d92c35329e6538181030a05f470b4d678a1e358613292890eb9354e2d4961a9a9b510c7484d4b988a13ac241496b8ede0a9c0ad82d90002491a419d8ad2655156e1bc92df1a150d2e4eb899712d627744cc87690e121abc456883310560e141db87ad0ab6193406e820906950bc61b083630156316c17885e90e76216a6a4c7ff2a810f4e108870f0f961acc2ce89dd13ae26644cb864d0f5a0f4a6a3c43306364dfa6a2c38301be1f2466742058b7e0814491400b8ede002cac54d439026215269bd6cd006204fa653cf97194e398a69ac5ad0a3260b2699d12f016e3caa693d131016e3cb268fc3eb196d34761c78433123e0db409486109a2f0dfc3e286b30fe524661bf827912325bca491c7c30fe10cde3e7820f066e24644914d139062561419b4d118b7620c2685c309089d34260a883b48f071a8c3c14d0781360b12682c729205510ee2ed926082ab054421d81549a0710249634cf587ea1d92676c41f089d337635a929699af0e141fd845c92234a7413e47838e861e9c488878292470bdc4914cd58b42178a668d5a1012d333eb75833899930dd45cd4cc781ca038450a4cc5a4462e6a65ec4772b12010c7b18f4327123a92493ca3b148e084c531407188a20b0cc0d80711f42059c80c411b8236249a65cc04328dd32ce08d922299631b2c25b4cafb12239f2656caa32d7509963ae82650ec532ae275866b0e65329e0bf81851c21329601d82a90129263e27598848e7f18cc34d846f006d1cf62c984fd010e186c4c595610e7e1cf4053898f0bf1328e27e98330a49251e20f824f06f251922afc55f128d32863cc944c993f0a7c7214c9b85b2433a0f1c3c5183d033606681e29933012c78e4c97830242da649c03d2be901d6429807497e30afc9b64075a90e2fc403a4c3d8686007c61e4c8f907a213c593866b0ac2638c61e4c8989fa5aaa642d553287113762748b0f0aba158c9748067094e012c26e85a529c61efa641d5f5261655ba640c4e9009612ccafb84810ca219842ae8f25107e178a63dc8cb0dd22484008922e98ef157479294a689531e6c28584a92a5931d614f94ea98e3257c14d871a98cf1e34a984c639e4a15749c9954498c302ec70a4c5f81763e2262dc36506c2076a05ac197016a075262cc0e5067131463e385ed1b651c7638e872709c1312e1b0836502a2075a624d1cd021d0fce02a84e90aca0fca623c5a309ba1344bee4c45a9866232621c19b2c8d310697185dc987f0a6ca75494989b2131c16189490e6930f615f981495570ddc5554c3b89b211bc23684cf0cc61af4c3687be987320d44208d30929320f44278d3091b7130438845c9818e165c2aa93f91286252490d88db247e172215bc195056e4bf261bc4f1013930d601e8853290e1cbc14d942c9863093c17f97a4985f09543a58232985b0404b224c2b849e0bf413a4baf89fa028ca818ad48b872524903923f12c22ebc2e14c27a6e2130ca8e85c685770aec5414c1d8b2624aa5fbc5ad02b9)))) (q (q (ReplayFast.packedGroup 6 0xfd6219831b16ee08645b98035004200a401983f5105a1bfc386802717ea2b8404d8473092a1f8caa08b6688e711bc234866f0dc60ba434782ec87eb008401483b726fe0202015cab5070208645b986b508de11b4184802b16ee1f7443f8b7908460c0c4f09293089e30e43df8837076e1f741fa8b1f1e9a350c57083bb16690fd61db87dd07720f3459a8ae10e52350a181c7ef0f8e0ffc5b3402b888a0e043f58b7308de00d4010846d005200cc4108b03114a275c4f0891525262cfc59a881924fa4e043f18b1f16ce0f440158cdd18b21084570849515160fd465b421986062ad4838889b16ea228444a888916962ddc5bc837d0ffe08649848473161108663e1821913f111ce21187ff08da11acaeb885d0bd21cec2c3928f16d217d4545430391362dd423983030a0a22545bb450591362dd45b687c508da11ac45088890b3a2d2c5bc89d505fa1ffc4cd92f31612575c13e85e916de161c31495d516d215e445e43038ed222545bb87c3114222245a58b7905fa0c0c3ff842316122b8413e872316de3d343568b1f077a0f44327970d13aa471c97986e910b911ce44d8b75070211cc44a8b770f8622844448b4b16f2108c3f889e12526113c1ea83d115c22c7c3918f4c884f11a423687e3084d11ce44d8b7516da11cc28283ff16ed14161c08035004200a401988a1111216745a58b7913c24fb42119293163e113c66383d7092911ce44d8b7516da1acc3e283810a621da401a8021005200cc5b384730fe627544f092f3252622545bb88a111122d2c5bc83d30ffe575c2118ae110ba113c193850507ae448ca7584950136395273eca6f079e2cb25dfc6a108de11ac3ee8e7d177d2d663f087be960b2024214846f08d60e9c42e8b591609530e1e68ada8aff0ee44ab915922c224e43b6857ea8af515c52c87f10f8e2c82a53cb4907762bfaa45c423083a2d222b9c10b0ae52d6639d87411a422d62a35c46f08da4d04a355487969e17b45b24acfa3a22b3aa38c0210066295c087816ea05300840199028a8d71efca32c4d70066204c41b816112250ffe234846d07fd515e08187df0ae711a423685db0ae52efe237846d15862dec34b87dd25091a5e237846b274a1a5a3a5c74b177e2f123a5c7450e962ee2a15c435024a36f28e8d42b0be229e2892d451224a47448e75451adce5ba48a14e71806a0084123908d301639c42008926a89b4434b859130a53f0e0412986ad253d50f6bfa8ed4a86b11a423587990f3e12daa16c4690ada61245c3542b8bd217b49a48ab8a82f17a42f885ed15424d245c9541193361d04994540988d211b43f3856aa7d32e1c3848b809e9b08f47a653e3a74629ca9efc4d9098e1cbca5c8734a76f00f4a15536d8f924db29d5c40127554b1e9638a3aa7571364263873506894b3e5e18b2b07a22d726e7d2cf15952b0e6e78ac317721ad45dd4db59b9236d2902d2051b9e2b0a563cacb0e122b1a9d2c4d9004200bc01484cf006611ac132873f0eb939f69658e7ca74700d4010802900661c943848a6a9e9b11bc2348f4ca70311bc23697c8a5bf286c58e8b5f169e4e045a64c4b8c06312a56fcadf07a22b5a6e4d2df1b9142965e08b8f14562cac9c08b809bd737ac5e08e7d9bd62ee43528bac9bd737ac35186a917611b463688e7c9dc7429416c8ee284bb11bc235825ca70f135c23684cf08d6161c2c581310c194e060718daca6db0ddcadf8a58a69311b423581310b1d4cde26b80332d76058a989c46f08d21f043e187cb0cde2ec2985c3830fe14c263a59548a57b00cc26b8161006a008401492ed257a125273ec4d9098e11bc2348def0fae08d439a866e8e1f1c2c57d8e7d15e51c2e387870d0e162ed297fc74323ed4be623784690f821f2c3e1867717614bb65ba8b35163e0f145554a81950a0f145404b958bde2e5294dc38125352efe3a18bbea5c727044de89d925e62c0c58b931b17914b7e1e883bf16350d6e1bc92e3127a2cfc1ad8b43253709ec94d8b02967f0de496f435b86f20d6c1298d0b077e2cfa971c9d911fe2c0c13d825317754b7e20e83bf1a152fbe350846f08d6348435d873b16da2fbc42e52d5883a0efc22752cf955a0f445594def88de11a46f75205a40a373c35a8bb8a58f29bc35a8a6aa57710b4c4d420f8412083a065c03f0195471604291c4a39310dc8e44f1d8fae3c72035c0cf00d531663e98c5898570de46154c318d6a30c2959c2b92d011d6618e8758a55f0dd496a4bb389e62eca956c067317d2b461ea8ad0a54f14349d552a1807a11e2329c65328210f2e33295e483fb0f2c0fe5273879249ca94ec50f2cdd4a4602696c8a51f0c64c254c9989623262036c51300d94a361db96f8a517140cc3352838eda5b5a93ac6e92ad149be265983a81970aa406544a186ca12828e2c4f7238949862599526a48f13a4c1f52378c424b8a919c17f2aa9489e231926e88ff1f8c23f522588de11acc4c522382c211428e5c02705d129fe8e58b1685ef00d4010824114f229f453f82f715014816237846b0d42373c34d8bba86e739c45608aad042e2aa219bcab716162b8c5908373066d331e234846d0216175c66351cd88d211b43ec8572953700cc26b8161173a2cac5a08a6b17024a9454d43df87be28fc1e58ada87bf0f7c1e48a4aa3972bdc596803500422b2412082f785ee) (q (ReplayFast.packedGroup 6 0x265c38682fb224e186c418421996ee05cc4438b7511160bbc5b9401b96ee05cc4438b7511162dcc015846f08d6006c5b78de916120864177c079156a379417f824f253509f6584832308b22b849398235a4a22cd210cc46b08de37a45848b77110e222c5b9843709b2131c50e8235156a0bfc10c83230e6a2aec570421996e637945bb8b750f864c2c4eb8997099e131c2998b6b09ae11ac897912304320d8c30c972b1e423104896423596ee221c5ba87c32616275c4cb84cf098e222c299843716d60ca41c6821880372ddc0b9888700562dac5ba87c311162dcc26784c70a6610dc35487ed13ae265c00d8329071a01e450e821996e62ddc26c84c708ba0edc102873515c21c34418861b238108161db8035004200a40198cd708022c7c6a28494803705cc4438b7511162dcc354867b00562dac26784c70a661b8c00d8619237d006e33d8b7702e6221c44586e3156a2dd43e1802b16d62dcc35487ed13ae265c4ea82ef16d2133c263853309ae476c435860910ce006c50e91e3237e047c30d876d0af61ebc415401b84a62ddc0b9888716ea0e043e1888b16e61aa43f689d7132e2754494899b00562dac01a8021005200cc092801b163e08643d688050d0a2cd43a18d1f161212546a383dd040a0fa45704219963e06b45bb8173110e2dd43e1802b16d600d401080290066086468f84950b7e0f744174219963e2cd497697e1273e0e920b9cb770056135c0108029099e2de43ff8173156a4e1c3038b6904322dbc11a8b751c161f0c3f689d525e64c242828b0915164eec040423596de2de45b585ed09b2133c44e8b730eba1d048ef421996f22dac9c38b690bda135c267860716ee13642638219113a2dcc34b86bb16da1cbc38491dc84332de45b58b690bda2ddc3ff8b7511460e0413e892316122754216977482e72ddc5bc802b16d609ac0b98b73113a41c49c38b750f862da42f6821913f227644ba89230fda296498583591bda2c7c50e959112f604245b342198ffe4c24282885b16122a2c39d928e82e72de45bb802b09b2131c2678769114648943688b6f0eba2db4397874105e100ae10c802b06722dd411a8b7902e60df41c183771696287458f8899134e006c5bb8b67025204945b48825151505ce5ba8b7316f211cc01a8021005200cc1818b4b065222641c68b770f861ffc3f789d513ae24a4979899726362c24219845d076e20bc416870d15c2335c1f48401166a4bb424a842902e60e8a181cb7516e62de4239846f08da1114452830313aa27844cd892925260e4c2988b351026156c5ac8b1e8ab714c459a8813076e2de426c8035004200a42678033079e0f3424a8ae10bb22a54682876316122db412e8c2f16dd14c61dc83bb163e340c57043938846113c180830716122b8454a9809166908d610c8b7300560ce45ba8473006a0084014803310fe22345bb8b4b0f860df43f789d513ae27844948915252614c411a836506c20e1c1c98b1f143a0f4466481e501be2a2c24a86031896075c59a8143100a10741d1453185ea0c7c18c8ae116120f54676447388de11ac35086a925962dba11ac02b00f208d21f7c743228908d619c8b7504322dcc015888d16960df443f8b770f8628741f78b67046a1a843f789dd138614c45b6870908e514c619c8b75043221fc5bb87c3111a2d2c1be86a10fde278494989d7132e2754494861308de11b43f1927d166a20141df89ff25aa10741d1882d03ca372c9e886ff15c23d34976423596ee1f0c5b984d9098e11bc234846b25962dbc35487ef13aa27744cd89990a622db43f192590cea08d439a453188d611bc9658b6f0e121e9c8ff8b0904125cda1f7ca1d16962ddc5ba8b7309b2131c2a5837b13ba275c4e189152a7a2c7c1f78b6d0e5e1c2423986af23c111ce5b9846f08d61a8436d8de904ba2c2439d83010efd0fbe01080330fca08dc4bd9625189203d219cc339110a2de219cc33911222dda19cc219099e1364015922510ae1d745b98b6f0e82131c41086d116da1cbc178c70923c900ae10c8b730c2611ac55a802b16ea0bc45bb889f110a2d2c5bc837906121ffc21183390d2e4e945b787410d56094c5b0953f236e501c4fc89fb12be23fc4e1894504ea48f43bf433980562dd41788b77113e2d2c4428b7908461ffc55a821916e60c241bc83391a1624e4979931b10ba2c243a08bef16dd0ce610c8b73156a0bc45bb802b16ea227c5a5888516f21ffc21187f706722c7c3fc86a10612184c26c8035004200a4267803308d60edc1ea83d7073a4f7c5708495047a026c5b686df0e122fbc3b18b090e8a4aec751975323710ce61bc846908da1f3c1e88d0b0ab624f42d989170ad60ce42aa8b6685e300ac4488b7480572ad410c87eb00561b945b682f107de2dda1facb1f048e21421f7cb7310fe16745bc869713aa50445b742f196da08645b986b509b2131c4108b030e121cbc4f0929305e222345a593ed07a62cfc58f8ae1166a0fbc92842f196e62de434b93a516de1d048fb402b956a08645b9802b05e22d2c4e0889913b22c0c5bb42f184322dcc55a86b50fd6135c236803308d600ac5a58899111a2ddc5bc87c316061ffc4ea89d725e6265c98d8b09063610cc1fa851d0c46161c5b4847315c2141454580ab05e2075422e970f2f39141621785f5143111ce38683050f09) (ReplayFast.packedGroup 6 0x6147d947f3804200cc08a90b70fe649a44178a1f1f1255b4630482f924e244451d43cf879e0ee452547f39cfa2d7a3abc87f18722034180801b09ae131c234802108da00cc42a85df00f61d5a3d6cdb700351eae5e18b6306122b2a3c2c46f08da30e49a082cc8eb31f3c3d59585105909f63ac8b6304fa2c723acc759165e0f3457d475987aa2b7a0fec021098e02740198115057a5d745bf81fd16511d0e26c84c7099e11449c68ca68db729cc51f870d14d512e625c91588da319cc806966a8d5b0654bef43d787d20f5a354d6630c4d1a8e57f8afb15ce29f44128ae28d1f0c246dd464f9476293c1848a6a8beb0a9485b4307860e274c1dc94c2860f2cac1838ad68be32f245af8af71686522c1dd885d25ea2ffa2dfc4d708da133c235973c8b3b2adc5a682fd161515e65468a370b822a82178c4d700660bc40ae42eb85d62f1a2adc0210066045426b84c70bca2f1c5378b2d170607f6072903880e310040108033022a135c26385e507d205841db8469155652a41bb89d513ae24a448a89970a62316450f8071166e2e1ca1581fd201d14c65258a5714e615544ff449595c62bdc56b8a3f01ca2aaa239c337170d11068d891f323e244f479c8e9b054e10a616c803d285110961b9908c8807100c5d28b951549100e2018a930bda2a3a201c5f10bea2e2a1fac10d0ad90fbe0cd856c87af0fac04e43a595922aac5564393a70e181a1acc46f08da4d0219ccac715810c665ab8a27060707ac531430188de11b45ac42f181564b42177c46908da5cc2175cbc10e1a2bda13ec33107b62b7a12ed597135d09663e1837d04461fba11ad4bf24ae5afa108c09b17e90816b10879919a5055e20395cc805714745fa401b80562dac00d82050422055c11a887d16ee2d2c5ba837d006a0084014803303de07a424a8a8b0886248c4f0929325aa2cd440c8d08846b2d2c5b5815716ea0df401a8021005200cc45381ef03d207c424a8a8b143a53140aa8b1f28ae2cd4951895682af2d2c441815716f10846015801b040a08445a58b6b046a07a45458079156a0bf412c4235969608d45b542598eb22c22108cb4b16d62de40ab8b75114e112c108823583e22872108cb6b16f2135c237846d099e11ac1088b6725c2181c5b485ed26824572108c37d006a008401480332afe07bc4ea849503d22a2c0aa98b31669055e01a8021005200cc4478b7702ae0edc1ea83d707a20efc5708495163e2cd4b1a8a1d03ce33d45454157911e2ddc0ab89f7132e1ffc01a8021005200cc9078b6703de07a40f88495151628741cb81252601055eaeb81570bd217b4545934916d1081600d8b4b00562dac26c84cf16e60814455821106120c0455a8b09244a1d7494781e9151508460158b6b00362d2c5b98205115222ac3ea8b790846133c263853308de11b461c93410f7e1ff44098b350afe2c7c01a8021005200cc0f781f1092a58d450e4205803600ac5b58b4b09b2131c2378035004211b40148033040a2ddc456823504221bfc39786d10fae2ad493e87bf06f22cd43fe83bf25aa24ec4cb882d1a2220c43e78b670b6616fc58f91cd02161252108c235003600ac5a58205115a2ddc237846908da084436887d70cde3c8c55a927d0d421aec1048379166a2dbc96a82532cfa24f2108c235040a006c0158b4b16e622b45bb846f006a0084236846b16da1c243e58259156a0de4358913104222dbc6f48b09083e24fc59a927d0fb61fdc1fa421196da2dcc55a86b109b2133c33d862904a61b7c47e821115c20c4c584876125fd09661028b7716e61c2411a801b005622b49128b6f0d4644c418c8b090f4e1d0c4cd89bd0efd08d6102801b00562d2c5b988ad16ee133c263853309b211bc23682f506120c0455a8b09244a1b442208b6f16da1cbc38486a3004e53cc43287bf0fee4782102c01b169600ac43d8b75099e131c299846f08da396461c93410fc22efc58f82352952278494983b912ae45848ac953513a5006e00d88810036225c00d8b7916e6224c5ba84d9099e09641028b090ec61d1417f82fb156a2b84239825d1a062dbc58f8255295227544cd92f30d0a1eb41d3420580360814267802b098e14cc165827d071a631a165c4c7004210142018849013a2fd213ec01b08de008423680290595096600d820508de0084236802904b209f4165d3411a8e020213ec38d08de11b49a098c684b3006c5bc802b16e6224c26784c70a66081426c846f08d211b458487630e8a44a461c9341228e5ba412c825d0db61f74148867684b311ac790821986c60b2a102c01b05ea0cb418d832916e62c2455a824f07da2cd4212888116f21d140b9c8092a92242416d401b96ee05cc445888716e62dd400d831b065209f455a892d13b22c0a00dc01b02e611b4235820510d6161a102cb77005605cc26784c7111614cc00d8205161208644438b7516e611ac2378de916de1aa421b84d908da0bac1b582590b1e1b8c43391250f7e1cbc39a89490fca4eacaca83e925790866235843708da11741b283630b1e21ac1754205803605cc443888b16e610dc26c84cf05a2081422e8363071a08649028ab50dc62dbc3b082ff07dd0866237846d08d60d941b1858f10d61a7a102cb7702e6221c5ba87c311162dcc267802b098e14cc21b8b6b09b20edc10c8a1d261608144eb873515c2))) (q (ReplayFast.packedGroup 6 0xd8c1c2824111063b3482f8b7b022e4d8c84641dd987202ec267825d02f2135c1c981dc83df08244418add06e507760ee956d1d1d077605b846b2ada380473a98811d0105ce0bc825d09ae00cc1b881ef1156077417a8e7306520c6c22c94af07da05cca328913108634c20b9ca7714d6290ca258a4b0e8a10b40b941dd82f209741b881ef115630e400d84c7004211ac5fa82cb013a01f40ee82f108ba335c1d1836306de291c53792c714761f24417929f2af6299a178c8ab09ae11b4267846b06d210d4306858f080644b20eec17904ba0dc40f788ab0596006c61c807d00f6131c0108bf5013a009c237846908d60bc41b384311d1210cc43e869f15860b1c6e68d31106e0ecc81b81dd2032363442843b394d628ec17f8a4285e3006c61c807d00f605e412e837103de22ac165802708ba0d8c1d18a5f14d6281c51d82ff14860bc40f38cad146d0e8e0bc825d06e207bc45582cb08ba40a41b28c39004e0fb426b846d099e00cc23581611b7a18342c7840322ba05f40b58f5283df224c1b88c3902f2097400d84d708de11b4019843b2682204c41b816107460ecc47b83cf173a07bc5ae43cf8972136426787770ef61db481b86c50eba02ec89943b3912605e400d8a5f149e01ec0f88a0687470e8c21d88130ffa11b4237934111261f541b88c3904ba2fd4a35878505ea0c4c18f8a7714d6293c5258209148628eca45857f074e291c4fc8f4d11fe298c3588c2a874710ec409846d08de4d0444987d5098e008404e946b147e293c5058a4a86e3223c61c817904ba006c237846908da11ac9a097f506e20c044098837096e077603d84d70066058401084cf0d4240649c3810f0c0e4adc0ee8ab1151a2a4c54e8aa5150a3144547437182f2006c234802108da00cc03d810d06e234fc421857086e3006c03d817904ba225c0c584d7099e4e1c3038c6e8317297c51181eb16a505e6019837102f2006c448818b08121f841ff807b0042043c1a78301102620dc61c836106ca09741d1981b12110e8e26b803306e205e400d8891031610243f083ff00f6008408783011026058441b8d03112a0d4c11e8b7b1872082444c946b17ea51c45378a3b0c9e0c4c3e3944b2b9d0dc60bc889103161764481809b06e20d043c2437182f222440c5809b0bb210240d488951a061f8426b94b91872350cb5a862716f62fd40e580f31c8d0d368ac93111cc1062e00d825d02f2062c1a68895006601ec01083ff021e4ae4263809d0fc2135c1ac834f070e0c04409883702c251c40b78a77147e193c5378a4b077651721a6c1790316006c01084c7013a00cc03d802107fe043c95c87e128d6293a0c5c1790fc2006c03d825d0ae6225444c889103162d945a68b5f14362d741bd89d525e62c1459988130601062e4488899112a05e43f085d90816006c12e8469006a0084236846b1872350c42a948b0ffa12dc31386a100fa5fd42f4837117ea0e8c2c5836506d20dac1a682e9041209141e7818a874717a435080350816135c01084cf0c220e8c104824518760bb41d983cf9b9626ba1d9d48b0317441ca53885f13f2276447f827703150e8e20587e106a62b640c78aa286e317a4a4584d705ea02ec19781a92d6a050c0e6837113f224b442f8b49294e0e8a1b8c9d911fe062c1bc827b049a0bcc39d87f50be1062e564837d0fe905e60bc85d9003601ec12e84d908de11a401084cf006611ac03e84b72032189c089889511220d640d588fb2cd6062c05885bf18720dac44186dd06e61a7c83f81171da9062e0bc81550bb22264019801b00f6008480c811306b206b4313861308d6069c47d81cb060e3c0c8ac989122a105e600d807b08d20084019846b11320ecc08681791026628452b8a47149e281c3e983cf06e24abc071891b117207941fc8a370bfe296a0bcc3b3110a226412e84d9098e11a401084cf00660434c508a1f0fe6225441c8835106e062c364816f013a05e418988f7216e1d8c3b6816b1eb105e67a3910702f23e2a3f9c4690066008408698a1143e0ecc44287f3031720e441b818b1f611fce234803300420434c508a1f0766221444c88950d921dec41c8835106e3d5c8b081791f811b265ae81eb14550ece21d889904ba006c26c846f004211b4267803308d622541d98265274a1d746988c3926821a84364957b0f821f7c421811500f61fcc428864e87670ecc47e836b06ce34c461c884304ba00ccbfa89099b7a16fc31348fd88de11ac34f843b11fa1f7469848fd912a226c00d43b3910a0eca44dc46908d612dc03e86dc876711bc2369341076521864308b00910b135c019846f08da4d04a57487d89ae365221dc7d51a61097600d807d04b90c1e6168b3329862c6a12ec359087620341808c392cd6220c1b9887d0f5a1a84237846b10f61b746f4925104ba4584440832f185a29fc83383071665097621d846b08de21f461c887b0f5a2034180966b11061b746f4837311020cbc12e9048910711bc234974690bb2bac5928abd252e2e7a42dd0871eca260c7ec443b90fa10ea3abc40d2b9910ee3ab8c3906b2203421d830100360084019807b0226396404d884303551d5e1ac887b110230e43d686a1101a0c0400d846f004200cc23587570f821f7c3ee8843022a01ec03e86dd1bd21fcc2ce8851124e28ec523944b1232281a428ca1f1f2a) (q (ReplayFast.packedGroup 6 0x59408785e502e611647398ca682e7135c00584c702ca179407a80af003614b40108bf5013a189c0b98cd703170da421a85be82e7002c057801b01ea14b403e8bf509ae131c0b285e5006601ec010810f006a287c0b982472c8e1af40c58f7c82e702bc005889f003601ec50f84d7098e05942f280f5004201f4019810f0d4207740b992f9170e154c7be41dd898e008400d852d18e62fd20b9c0af0016227c00d807b143e05941db83a50ab60ef455589d716622cbc59089971a9103d6057800b003614b403d88a10c26136426b84c70042133c019872f0e6a197c31b865b0d7a0c8c8e4875d19ae044c0b985e502a2287c07a818b2fbe0fa4911418b815e002c45084d9099e1d7410c8ca7016250147dd874b1632170458541738646197c2008d0682a300cc010811309b2133c3ae8a6b140e295c53b8a4714ce038c3a08fba81eb00cc01081130016135c2638165143e17947d88f8b1f863da43ba8043284d02be00d807b0016135c0b9818b015e228c196807d09b20e2c0a88d31103e0f9c00584d9098e00d401083e906e209045fa80f50e6d054600584d7098e17740b9818b015e0e2c8e488a3065a01f426c84cf00664a6422e8d3106ca0d8c40f815103ba02c4102815d0726316a102c8a3065a135c26385dd08da133c2358cad0c1a163c1ce41dd806a00840178029006611ac5fa8ca704ae1e645378927048e1cfc11f908c82a3135c2348035004211b4267846b0356069c04d815104821834102858f06e60772057c8a3065a135c26385dd004211b401484cf006611ac089810f06020e14b5d845d0c1a0da421896dd0b1e4cdcb5a80af0806026c558915d0d462a841e48a848717002c26381730316228c19684d900420e2c3f28385079e0ff41fd809d0e6e2fd21e7c8a3065a135c26385dd08da00a4267803308d611741b4843508625b743068163015e163c0d3839d88062ac42bc91d28717002c0b9818b114611a42358cb10fd10bc61b293a884af18dc0058bf5194e06ac3918a0714ae29cc5238a3f2886038c1ed8e10831711a4235818b0fee12da0c5c00b113a01f4178818b0722136426b91c908ba0d645fa825706e3131c01083d686b313642638e5d0d9e1cba0c5c00b09b2131c01a8021064602ec39a818a85e3227426c84d70fb634c440f83e705e206ea0b9c173001614bc45184d7098e177403d8301072200d401084b5028e1fec34b8e5d0fae01f405e82472eaa2eb45608ba90d5639c2180c02100664d3a0b9c07b0016135c26385dd0a5e228c1c8817305e206ac0d380bf266e10c422e42f1872200d4010803302261f6c9ef839d060e472422e8329318505ce00588a30722136401a80210066043c0dd8173086a11741948323017e4c1c0c5cf1d04920dccab6870f1c7505ce0198021021e135c0ae818b037605ca0c5ca37140e079c529415788de11ac6f592cb16f5045e071936c801700cc0ab87e10fbe0084235846d022e571c089800b003614b49c3858b02620da44408843108a14bc26b818b034e4eb40b1418b806600840898851146e062c0f38a06822f002c05e811684bb2e640f88b56822f00cc0ab87e10fbe00841088113022e002c00d8843108a1f742978035005206ac6538a5714a629ac5378a5b0e4a281c52386af023e0dd407189710c2e3eca108c07b0035055e0058117003614b429781571cb222aa0abc00b022e006c296852f1872135c237846d099e11ac44093870c0e084434b93a502ae37ac05c80bd01821104201934112a9084600584b5003505e63b78af282af11bc2348db2822f224c1ac800b098e2244267888f0a66045c43d87d509ae4e1c30381790db2055c108910722ba0bc4a438acf04ba0c245e242f1973a2d4c1848abc84bb4744a4385ed06122e3a108c4d7006608440b087d5098e133c29986d9270e181c12e8a7714a6193c5108a5a84bb06140b5902c82af1f5400584c71122133c44785330db230e41838117042200d412e81570715097661c80350042091c3ab82f082f320dc21d4173943e3d3c0b58f94822f0304005cc39003611a423584b7003609740bc800b022e22ac1ac817300fa0c0401080350faa0c1c122809b087620dc85b97f502ca136426b845f099e1b149c3875d0c0e0dc41d1ce931d1e3a0474a8e011d1a021c530437182f2097408b800b11561a840b9801b00fa0c0401080350faa0c1c1228247303e055a183c46f08d21b3c337430182f2097408b800b1156084400d807d06b205cc441839d1f2e0bc2108c8130875002e237846d268205e412e84d7099e0e4c0054155864e0842005c00b003605e4a1a97f504ba4e1c0aa8c5b0805002e00d94352fea20848ae87ad0f1e1e940054155803605e4a1a97f500fa097441084d708d2133c23584b7270e1b2c3c787a50c0e0554201915d001744b48ef91bd23ba3ca4152800a82ab05e426b825d099e4e1c303811702e600d4010815503aa2fd40c7809b256e0914178c373060e41ba08bc1ef112e045a0f7c07d0035045e61c8173080a045c17a817904ba11bc2348bf5004e026c0f782f10fba19dcb3592b9070a063cb5d830109ae133c9c38607106e2ac46378a9285e3135c01a8021099e09149c382cb8c0e25540eec4032115045e0b9840502f2097426c846f006a0084267846b03ba224c61c8bf5004e026c17881ef08ba) (ReplayFast.packedGroup 6 0x135c2ee80bf086e00cc17b8cd702f20584010817308a25f7c428417388d2295c1d99848822f02a400580e509ae131c2ee80bf003600bc0578437022e0bdc66b817302f3100447d41738016135c26385dd02e608145d18a3303da29ca0b9cfb3143e29cc52b8a072746291c36980e307663e2a0abca2b0e12289a08bc0a9017e02bc21b82f70536002c26b84c70bba0c5c8eb8b872afa081404d8e928153002c07284d7098e177405f80af086e136439a82f701520c5c8988b8115c60bec58540a982ae02fc05784370016039426b84c70bba03d426c811705ee1cd400d802f0d42008438782eb0da6083c3e187ed13ae265c05483fd270202743a186da815303d400580e505d61f0c017801b0e1e1b4c26b84c70bba02fc350966b066e076405489ff092a0fac56d41578016039426b84c70bba03d405780bf09b2045c39a801b005e1a8421b84cf220e458422e870f05d60e141c686bd041e59ac19b81d90ec2565c0bc916a822f10dc1db9251271e370a05fc0f501ca00bc35080af0016135c263832906360c8c0b9811b111a177422c8117017e55b4bd38e92822f42dc26c92510016135c26385dd0d42046c00d84cf1b860f7c0b281170c6e1af49c094430ec2219c22f97f501760e8a08bc00b023600d492883df09ae131c2ee82f5004211ac387824525f2045c0d691c123ae02ecc0f861b195e349a08dc20f178d045e0108035048a370c6e0811b16822ce459b8b3d16862abc2dd834b073d03d644380ae81cb222c057402f815e222c057888701ea002c01783290646039438781572201039623486d0805f039407a80af086e002c26b84c7004200bc014803308d6221c9bf845d111a0bdc1b18385071a177439f9205044623ec11f82090316602c52b8a6f140e045c523418b801602bc07a80e5110e10dc22e8385071a135c263888d0bba00840198029005e11ac1b1873f240a4dfc17b822311f60d9426c84cf3036494417492a90ec22a6c0c5820503b908fe26b846f08d211b40198673211a1fa4493927d02c240da111c4692cd619cc21240e581ca084418040e5815e22341db80f5015e002c44588870036039420083eb07fa088c11f83fd0802221c44584d7098e177412b82eb23d6055c03e93aa84af135c26385dd076e095c5958ad70e1a43da12bc46914b2275c48a899715ca20c410486730e1d088e12b931303b22e0c5c08ae316422cdc3868a59100a088a0ecc5bb0aaa2e7c5928a5906ee07645cd4257801608fe5e18bc715f62cbc66e821980fa2b2a072c00b01ca07f61028b8714e616f45d140e5815e03d4443888b0016135c26385dd08d207f45c38a73178e08648068673165e0824072936c8433002c53984c702ae2ed4c0591eb2c8e5d720fec0af01ea221c44584590016135c26385dd03fa29bc53582192746055c8f54219876e131c2348637201a19cca218a470412591c74c8e570ef2274a0fec0f50036002c26b84c70bba11a401981fd0ce6591c228816107d201f41a241fd815e03d422c88871116002c26b84c70bba10dc0108157301647ac04e8cd703f908161598df314ad07760ee91eb22721dcc8f741dd83ba44dc3b5913a83bb1dbc3bc91ec81eb002c0b980f48317135c019815d098e17745c38a73168e2e8c55092a5165d05ce26c84c7065a0c8c39a40f5815e002c26c846908d6006c03e80f51b3a221c21b84d7098e00840178029006611ac4458cd7111a0b0c04d85dd26fe1174928811506c6058439f8ac3206e29cc5238a0714ae297c07185bb1f7d03d600d846908d6385c0578887086e002c26c84d7098e0084019872f0e6a335c44685dd01ea05cc089811527564dfa0b9c6373016353207accd709ae11bc010803308d62b0c34d836308ba4eac1f4811524464b1a057c46908d602bc00d852d01ea12da0a8d80b28863a5c74392331c3103d6057800b003614b403d88a101ea05cc1028bf5004e01f40ee82190c4e08fc04d8a7327461af40c58cd702a108fe03d88a1113e1364267823f0e1e1af4c27421980f6228444f84d909ae131c26785e50342026c10c823f0e1e438ca0241dd815e006c07a852d040a01f40138bf502e601ec45081dd0866095c04d82f706d20c5c0d089aa86d32e045718ab7060a44c217bc0210066044c180938e84af002c26b84c7004200cc08785e5062e295a0eec00b015e227c00d80f50a5a081403e8bf502e61a844508257013628ec5358a7714e6290c1d981dc84af002c057801b01ea14b4102807d004e2fd4350807b098e008404e82570c4e0bdc1db830107fa11cc18bd1691f710bde0c585e909b200d445084cf0ec614b444f846f004211ac10c91610d3e226c22e836506de0e142df82410eca01dc6e08a7f0f822cc44308b2a84af131c010809d1142136426787630a5a1a8403d889f08de11b423586210342065c4aa85870432458434f889b04ae10c48e48dc10cc61f94597811b1635095e0198029026a0eb4ba58a7f1b820bdc1078b3116422094591420581ea02bc005889f003601ec450832906360c8c102823f8d421c3c17586bd041e08fc58a870d15a508fe12b870d15fe2b8c50887ff047e0e9a12bcbc5170228ac5dc87ff261208fe4f9837a841f2b2c5c38b1915f6083c3e38316840b02ec350981f1d25077697187450efd05ce005801b00f6135c26380210066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c6d6402f805e006c03d8071001602d426b84c70bc611a4010803301520fd205ac0af065a006c2978799004e01c4017807d1116135c01a8021099e54e40618155048e03849c38373059502be0058071003600bc26b84c708d2008401980a9015e178c2b6807b021902be26384d9001600bc05787e30e5e01c405480b5114610dc2a58165262a02fc38780df06520c6cbb7916124a2370a06fc0bf01be3a4c070c469004253641f740df804200d4124845d071a0dcc84740bf86461004ae640af801600bc03880a9015e02d445184370a96135c263846f08d211b493e856b0ae251e42f1819f033a059498a8d3110ce39847478e271b8606cc1918bcf150102d6038802f0016136426b84c708d211b43ec8887239215ac2b885e3033e064c9ca8d30815f01c4017800b09b2135c01a8021099e2e8c0578bc70fb20e4444e8bc30036364c53288870ff602a45de8acb270e2f34303875d0d9e2cbc12394170e822ed4109909a815f002c017854b003602bc3b4852f00fa01ec5658a33016a0bbc5da8d170d6627544ee89d71336266448089151b6e1b045de82530c521a1c99485012812002c5658bb50d661f141c0803500422cbc12382130676274cbd2864d00823894a379086816b002c038802f09ae131c2f19539165e2964005802f09ae01c426385e32a722cbc00d80af0a5e01f4565838108d211ac4ee8901096e1b043658bbd176a084c40840af80161fac03888a3086e2f0c01784d9098e11a4010803301522cbc3e48377015e15b417780dd0e5e2ed4c4f86af13ae2aac48a83b706760824109821715962bec194838d23fa4dfca1140af801600bc0388ba30fd6006c45180a9165e02bc28e846d08d616cc05a8b930b0e17a452c89910c3902d6017854b0fd6006c26b80710016131c2f18165262a16cc5d188a301522cbc057851d06ee1f243f889df132618742f485ef154202d410c800b005e01c40548b2f0fd62e8c00d88a3015e2f0c35a84b51d2102be3e48bc30fd611bc234846d08d612dc03d86a1146601f4a548acb13ba24040f38aa1015e2e4c6d680dd0ae21f8c36e8bb51bd2084c6188b18815f11b423586050b0d02a626b84c72a72178ca044071914200bc44f801b0a5a01f403d8613001613642638035004222340388bc117922f1c5648a2f06fe02a405f80af165a109c39782471762084c384908e817f227c0548bc7004211b423587e72812472431085871722047c09d88dd25e64c6c2828b17153a0c6c05581d50186335cb2740a988d211b406e85710ada1f9c2eb8b2d01be29ba038c00b005e006c296807b08d211ac25b86a1111a01f430984d9098e0084236803300e21f0c3f689d513ae277c9798915132e22e405480bf021a02bc2b8856d0fc616cc39780e12746055c06f8b2b0e122ca2070c0350042091c418908f02fa249a05fc00b005e006c296807b08d211ac03e84b70d42223403887c30fda275497989d7122a277c45c80a9132e184c2a584d9099e1f9ca0485b30c4202fc35e875d09fe038441587fd2701038631b84c700421bfc7a68475013a481c5fa8961303e148474040bfa3920e1426c84d71a621ff440f882b07ce1c3c191845c815f002c26c84c708d200d4010846d006611ac08685711f523ebc3f194070e5e091c4af8fb92e823d9a054c4d9098e11a4a9c85d7084e15b4313872f01ba17a4054835507060ddc50c8bde815302a45cd936d076e0dcc19195cc81532cc450a8a1906ba04ea038c00b005e006c234807d159601c4a9c85d7084e2cbc2b68bb5042603749b640718016006c03d888d178601f4565832113aa4bcc5198bcd09ae00cc539807102c22d1c57e880903be17a41d38aa10f722c62038c00b005e227c00d852d00f611a423584b70d4222345e1807d15960c844ee890114660e0c010846d006610c403880a90d7a1f8c5de85710f6a40a408682f507ce1172054cacb17861a84237846b0dba2ed4690869f0f8a2c6412689f080e310c400d846908d614b425b800b09b2131c267875d04ca1d8c35e831b0e5e472a017c0af111a03d401786a1015e002c05481fd00e202fc5c38b8314ae1f0c3f689d7132e039c59b83e724a102fe057802f01ca03d405f800b09ae131c2ee8211086e0bdc05481fd00e23ecc350846f08da155c0708a7314de29ac2e489d70696265c53187e524fa4a641db853081c303845178a2b0b9228cc4eb8997145e11bc23687cd0696289c07387e524fa285a038c0a9015e10dc05f821105ee002c26b84c70bba01c41db8fb310a2295c50f8a0701c6291a038c02f01ca03d405f800b09ae131c2ee82110152045c057843705ee1a847d9915b143e295c5378bf300e2291a08bc6a10016136426380210e6a027424a8e8d0502475a054c00b09ae131c2ee80af086e02fc10882f702f2045c1fe83b7005e03d407280a90036002c26c84c70e6a135c2ee86a1096a5fd403e82ed10ba21ac6374117805e03d400d80bf0016039426c84c709ae1774057843704220bdc0bc873508d611bc0548de908da11741b28385071a162cb3586dd00ee1f0425a90a50316045c57d942d060a2b2a0c5d1d722561dec8dd411780161364263873509ae177408b8b8115c61c341b44117862e20a40ec40a9803601ec23780af08da00bc08b84c709b20394005872f0cb649f400d86d30152) (ReplayFast.packedGroup 6 0x2bc79691a701524702057c0bf00361e942978799004e1e3c26b84cf08d602bc89991192246038477940af803614bc05780bf0f321e3c3d280710d4201f43b48155004e002c26b84c70bba045c1768029004200d4122802f0016167408d85bb021d045e26b84cf08d6475c8ec8f27234246ec070d65d174102fe05785e900e21e9400d852f0f32009c3c786a100fa1da401480350042184c444862101c2055412280bf021f043c89191c12dea470a087cbf5004e00a4234852701ce063c0cd810f289a441c898906105562bba087c95d1196257c4a2846b0386043c91e8f2d306640ca087c46b20fe3b54901909081cf15542348317309254d47b340af8bd201c400587a5003614bc3cc80270f1e1a843b484d7098e11a4010803308d6179403d810f015e184c44480bf01c21554c248fbb1d5e3ebcc1b8fa881c300a4005802f170e2d345bf8b8317121f2c1be87ef13e6575a05fc46b23b244ac79391a106ae46ea057c4d70016131c2f284cf08d607f479391a1237602a69a6895d13c501c600d852f00f6002c01787990f4a01f40148469006a0084236803300e215aca04856d048e50cc5fa815501c202a2038c469003611ac297807b0a96002c01787a50f32009c3c7807d0ed200a42368071114e184c2eb86210b0e13fc18c80af017e15c406e80e72386002c1768ee316322c5c5868a130f9636b2073c52f0ed21e643d280270a961e3cb4180011dca609c00090ab301a43fa072d82701bf53fc7ef40bf8042152c01480350fce159c12390512d0601047ad40af997219248e0407188d214bc005802f0f321e9403e802909ae131c01a802108da22242f180710ae21f9c1238bf502aa0684054c37304fa412a038c19d17e900a605480290d96006a014c0a908d211b401487e30ae201c406f80dd017e002c5e1802f003622b45e0807b0bfa1f0c5158dad171d01c623780290fc611b406f927d08d215c406e80a90d42002c017801b00f61b4c36786bd115a109c2fe80e5015e039c5648ab900e22832057c02f015e2d7a073c30906b50396017800b16c628cc0f58a7281bf02a4005802f017e2292014c0a9005201dc05fc6cf003501de005802f003614b44564029801600bc054846f08da006c36986cf0d7a22b4452807b0bfa00a43f2938124fa1ff44338077016a02fc5af8ac9178228bc5c88b4317760de408f8b3f083a094c92f40bf9e9a1bfc054801b0da61a8401780bf15662abc1df8258817f1f0c7a686ff01521a841de89d7132e12fc41540b5801600bc5b18b8714662b2c5e38b93177a2d1c1be87c72616047c12995ba80ef002c01780a900361b3c45280292702219c237846d0fca49f431b84d900ee02d41a1841502ca510c00584c7005e22b445288570c2600842358627259a536405f40b588de002c01780a900361b3c452846d00521f9493e80b52702219c235886509fe22b403d86130c6e008401991590a42257c4a292a108f201047ca810f0c4e067473040b5805e002c6e28b33168e0f5456d40298016006c01780a90d9e22b4452807b0d7a1b4c237846d073202d493e865b0052045c9284029801600bc054801b0da61af436788ad114a01ec2fe8399016a04ec237846d24fa196c3e0843d0066008408986a100521884301813506da429412680df04fa03940738317170e2e0c55b8ae3060a4a6a072c01b01ca456206fc81901be494209dc43d09b200d401484cf00661d84134928127d5045e21e8819001617f401784d9099e21e43b08117102e02ac0ed841906d60c4c17441178016006c03d802f005200cc09a80df05be10641da819517e9039e1db846f001600bc054801b0d9e229423680b524fa1f0421e8819115a01ec36983990bfa1af43508035005200cc301813506da429496f824d04d22f7406f82eb0fde27744f089012526039c3478dcb1551039e13d844f084229e206fcd97141d02d6019800b003600bc03d8021022618dc06f80b501ce4564208841302ca026c07ad4431c89039e06f800b005e02a400d86cf115a184c35e863709b2133c072841108260a6c0b2809b28862fd415883130ec2393c235987f1c7a39fc6cf923c81cb002c01780a90d9e22b430988a50da618dc8b080e712be251423c80e5008259ac14d8c3b30fe3e6a073c46b17421484a0384f9180a455a072c479247a01047af40b581be00cc005801b005e02a436788ad00f600840898613114a1b4c31b846d08d6396c05a91592592219c43284ff0a42257c4a284790082010c7af40df805e002c6da40b58016136426387350152006c019802f0d9e22b403d80210226229442b861308d60b0c95984131b5e030c05a94fb259a02fe73a8e151d023a3c71384f72f2902d60d28dd70c4d02a6005802f08d211ac0548def003602d481588ac816b02a400d8469286a19ca057c7c3169e36b450d40a980361eb4054800b005e136426b84c7004200cc296852f0bba22b405c807b017a030403e87d7060e1fec1ac8147261a0d8c1b0811305d223ec6538172815311a423580a9096e006a054c46d0fc611a42b8856b08de49642a5800b005e136426b84c7099e11ac312879f2a5a4c342f18d8f115a22a472e8d3d0536026c3fd927d2afa362c1b192891cc237249678dcf0d562ef2017c46908d602bc00d852f196202bc00d852f08d211ac01784b680e3)) (q (ReplayFast.packedGroup 6 0x2c091425b8016096a1c3c00b24710e1600584968707002ca27438180165fda1bfc00b125d0dee005941881ef002c07b43798016203a1b9c00b2a550dc6005947486d3002ca65435f801648b211cc00b04710d7600584e0844b002c1124037801600da1adc6e90eda021401d82ad2a524ce445f88c10b6e5b8a1acc54b0e710d5e435862686a31deca75434b90a60d1627b8345053653b4abe93112aba1da42a586132d490d1638d895f13c6501c3b486130e3d0cee465898c86730ad432f947b281a0cdea8d94ae8653190c15493b686431ddc90843198eea0c1a0dfc9b5037d0bde3bd82f6859713f416543178eee2a7c3209734860f0b64a99430389ee48f4324804313661da4a4943018dce60f2119d5e305a6271c11942fba4a21d7a130c2c10cd60982177c6f505dd0bde31f973502910bbe3c4928a85d7350404d8c788597480ca8195c084b3190413882588567164c30a85c68503151cb0d427d80164d14274851b011a120c24086590ba2173463b427b80161bd427992390f0e311ca0042798b42544a13bd5110aca0674a6892e684eb0a6cc014269a65a15940ce92e72816491a133c76913650986a83854b09e64bf439b81652f5d09760c6919c84b31c6400383d10621095e122824304061f9c3df424d8eb62c4a11fc7e7070e0d42111c40915b1086605b8f0a842f184c3d088470c32085ca7d87e3218a195432e855d12da1efc22d88670ff6228a10bc637108e1e84277917f0cd61954333908b1e4a00ec2ee85e30a961594a8281651f6a5aa4049915d11860cd406580ef91b203ba109c84709de1c7c14d92dd2aba136c53d4211a7924d6a107cbd103d207940f08bd2840b023c2d894b283fb150c2a2943f2b0507be3f188c883db25bcb1792e519321afc93396c683d7165c4f541df833a544404585a701e104be19a80ef2f2d043688880271ded03c600580d1009a51dc0ae94a303b6316c092812f28664c7408640eb81e2001407541dd80be140c9b5800528a90766253926f21c9070ea8198aa815b002c0c985a701a252bca5192ef09e20134a3a85e3015a180462d929503b5062e277938510a63ab20bcc00b04c2099c01b410f89ee043c4f1417399f64a2467e415782d24fdc9c4415582d24bea032c06504d1047e28196372976487c0db96908237129cae440198a16138c251849b00321262073c3d10eb1038620082c4817f02a482e80af854a41aa054c2ab181501de0c082af012d01c664d921e806b1ba453a87128067326c2cf402f8306376a014c05f0043609c00dc1b90e79002e6e381ef00e2002c00d84c709b200a439790ee803708440708071001602a403b87f70d4211a423684cf08d602fc2c3858b026234c43fe886726ce15ac00d82f5039e02ec74680210c8a18e432493e904ee15344924021805200bc5ab8a2703ca2a5a00dc02900e2002c387846d08d602a40178077017e162c1b584d909ae1fdc698858710ce207c26788a90c46006c362875d023611a409893670ad6184c263872f006a00840198bf5013602bcb82815d0ce2091c50f80e716ae32cc5da40e78016131c26c802900e21cbc32493e91ed2039c42d411b86265b92070c0710052002c19c40bf805201c400580a9005e01dc3fb86a101c22d8c56587ab14662ed45c983790c92047c05f827512020d7c237846d0846107484f8bcc817f002c56580770152094c05f8bbc81c300a4038800b015200bc03b87f702ae038456386490e122d745c781550236094c05f8bb882ab11bc2368423083a2f1493e8b408237047c1bf80a90d420d7c480827881c300a4038800b0e161c3c0178b57175a2b045c68309023e03845888313116a395404d830281c300bc054807100522eb45608b5706121a844a340bf8d8a006a03bc0a90d4201c4014800b005e11bc23588a50dba37a403b8b57176a2ec45608b1105fa1f0c12792b080ef11ac2378071001600bc45280a900521b746f486a1017e1f2c03b8ac70c921c245ae8b15191a2f0203bc071015200a436e867b001600bc456861301c2046c08b805f00e201dc26384d90052002c397813bafea3cb208dc071001601dc26384d900521cbc8e0411789ee501c087d4f709190386038800b098e1364014872f08d6469a05fc46b08de01c4005802f114a02a401486dd1bd2006c45685fd00f62d8c5658bc7178628cc5c98b1906f2627c08f841f049e530205ad1b51e7a47c4c4091ce815f01c4014800b27c502a60148071006a00843d68077028e091c03887ad09b2131c00d807b0a5a00a4005872f2eaa00a4017825d144d01c605480710daa006a054c7ad0a5e006a038c46908d6006c29784b7003614bc03e800b09ae131c236846b0f4a1e640138071015202bc444858717ea189c2f2819701361aa43518ab10052002c0178a9715122a8454e83d314f102be3c7801b0a5e02a403887a50f321b0403e8769005e002c45393eb10ae135c26385dd08d613fc013801b08da161c03d80b5015e02fc29191232336470c6ec8f1a817f002c26b84c70bba00a401a802112be251491e80bf1e4e3b540fe88292e2a3c0a05fc965137200bc00588a727d6215c23580bf23521a3488c40bf92ba232c26b8033297606b40b18ab0815f475c79691a723ca470489891dd00be62ea054c7a5003614bc3cc80270ed2135c267846b017e) (q (ReplayFast.packedGroup 6 0xc0e10a84010606414a200c08b070243ba13dc08b0702423a10ac21504f64234a9a841e84f714742009535080609ea228c5170b4213c404583730dfa06742af93e684f709ec77944018802147413d8ed4860f157cb8e4215842a0c1c0a680bb0086147413d8f292d4218dc79686f50f0e500213dc27b004d0ffe28e80271e590c1e045838130363cb210ad08d211e09ec76a4017828a16cc25f90f1091a085400b80bb214d0856228805f060d082e14d94d90151056e0588eae823b3c2c05b910c802f1ba43b6805f010e118c15082d924060ffc0ad92db023a233410a863b0c8e082c95f9227002e562c403853a897f43bc25cc145091a12e425f80bb098e0144c1c84cf286e44bc261915e899f50dc84644c7a0ea0114c1c910d2296130e3ba82d92406242cb2944bfa30a50dc8f144b9891a12e405d82cb214d12e60a290910086017cc2b884709e2477ca7d82d70a96065c23b903530d6250a24cc4f70086524a24bc61923bd125677094371dd512360588ee488a302ec830442381623b321fec1ad2d2d05160a283fd1c8d107609b934287fb0ff48764415a20642ec87d81950b5a145c4358bf7025a18421fed0e921de0ff42289053084613b4afb84b32a2e123420a82b7214d105627695f70966545c2468637017613b430d80a9220e61fc20e8415225a42c4373835e891b152c31b805f013e186c27b82f5306e1decab782a1304e257c95f8ba70e2605940bf86e725fa13b404582c7091a0d7cc3b80f11efd123621d8f84884713b4afb86370176108cc478ffc8847623c02f861b09ee60dc3bd956f0542609c4af895d257e232c389921f0dce0b447fc84231fe511461fe90ef21d211a40a684ed09ee12ccafb80b12a2e1144246854b0c6e186c3bd98292ade0a844af8ba702fe3a9c21d8ede88a312cca8b854b09ee1144246c0bb1db9114630d956f12be4dc4b4a8eba87fb43bc87483fd08a111ce414861b2c92257c9b892bf271511be05d910c88bf3d74a87906487fb414c1fe90c488a3117c22880b107f602ec77843fb8c920fea22fc45f2a6a11b60588ee088d7118c27b861b2ade257c2c9895d12fa2394c14816d244206cc813969c88bf147422f446981623b2a22fd43d0465114628e943d20e90ff61fe805f0c360fec02195ed3122045cc2b895f12ba06d44a288cb129e11dc90f95b513461e9a1fec4f72c9225744659637243e253c02f9827010e186c23183fb0086045cb4195b50c7a095407f922912ee16544d083fd2a01113e02f861b23322f8cc489857311e3f340d691f52a1e411a204c05f0c3641ec5f1989130ae623c0d68408888302c4796443b8ac25bf492244359e2602dc88a43078ef60c1a219c0f125f910c605d90a8884f13dc99a44258a2e13dc291895d0f1e0942211c78f2ff504be01f829d025d10860588f26883f42b40598eea883b20a402884ed2a2e120c2a58637130a5e8a20ac84b292e57f2205cf611faa543c83c44099eda3f84a879098880b20a49b0440381663b92200c0b31da904be0be812e87ff480c16c97ec87fb1bc43424145828a43a405d8e9107fa50dc05d8e6a87fb1e7405b80bb2bda25741fe86f51c02017cc2b82510a2e3a3a1fed5ed12ba253c465895f128a02dc05d84f708c638bc1fd80430c7a11dc7008e95010e017cc2b921f2c6e179cada92290e8e165426143eb82ca152c1f543fbabda010ca4143f581763a3219fc51706f20fb2161c4eb070e16440469437188a0e0cadb88eb26dd05160a2826da18a50dc876423381623b420a2c26d05860514af6896711e62594999895f128a24c430d8be30dea1cec7488e551c6a38543c38043008e11e423b864b0c7a152c2a682331c020234030851b07ea0edc1fd833f1c4d0fee9b8861b0dfe13dc231816d0b2e0f242e38801117a279c41643f58c6e38d472a8e61030a112cb13829d035a5fbc16882c5061657143984145abe657b44af89450e760514846804308f211dc8978233029b02c479541458f0e02c427995ed12be25149b8895d0c362f8c37a873b07ea010c23c84770c6e152c0a2814d00be615c128823307f3145c89643f59daa017cc2b82510a2e422a161c26d05863a3219fc0d1032200dcb82833f24760b940e497ee858702c4793805f30ae0bbc8e9426d89ee09b48748be32bda391c4ae88cb12be25142798acd008a0b0c04e80b1032a32f443198331d5d0fbe84b906305963b5a136d0e917c6186caf6896512ce4ccc47983ef1c6a3a547308e550eea09b21f7d0a720a602c4af6895f128a010c23c847707de0b2c77243ef84663cba1e7c3cf23d10fb628b923506b90fae41094a087af01c478a414d9042022c1f4835f07ae3acc754818502990fa61f485c70b22165c1ae8517029a3b1a1f4c1850cad0f9e410958687bf3b9c177969887af4a4427a838915b108ceaf6895d129e232c02f9857175e487c2f382332b690f4e4ae88cb12be239402297df0162065479b903b00be4f321e7c1ad0362543c81d43c9811253a21dec6ef09850ece0f99260874b1e341d243a780960a2427482b5164e19ac2ae95050e6e20ec12b43a5857220f4a9843a38a2e13dc04a930f117e184cc3e439f857e323c39b422b835a0b442e9400b801608aa142c00b05090e76005871c8727002c2954133801604ca1c6c00b14e10e2e00594c68247) (ReplayFast.packedGroup 6 0x1d9cc1e92512d723fca1f4c08b09a2145c0788ff2879302442448020860713dc24494fd12be23940488021128a4f6c2988533016251040b2895d26e20fa44a7861b01ba118c29d84c70b2e0f2418196950b8e200431b847900020014087848b09c257fa29dd44102ca02c4a7e895f128a239430d80dd098e0c0ca248637000a11e2299c4f729fa257c4a293db0a6211a21f4c61b159a02ec279808b0ee21df42999441058202c40c78efd0dea567441083e88a6702ec211453189ee53f44ae894f01ba017cc4798572c7e14c4a20818f083e0bbc7f9445f88be3f42298c05f30ae416c17790568a5f5cfca6444e18cfa1382296c09109121a84010452b804e3bca1f5c51707d5149e28b86108a3f16ac1ae45198a325eda282c65f194100a63ca920c8043051401080291c8d1406b1197ab0b5a072ca3444ff857e5452212c51d2fe1105622194ce829b145c2d69462805302ec8748029029a1094856805f2fd2186c39d84f70ef660a47fa956f304e257446594bb035a1052212d35f00be5fa4212843111962574af6446b8eb62292218c84b297606b485090ab1fca2f8c2d6950d1ee1109602f97e90c3613dc3bd98292ade2574465894f243e52ec16881ad00be609c148935f0d1256d42f385770cf610c42128be31fd2432485985170b5a0af40ca861102be057440c80d92d825032212cf731e8a3dfcc1084cb084910c603184311fce3fcc15e83430336310c28b95df1a6e132c9df8766829b02ec235935f029911ae874846b005113d60588ef0897f02c476e446b88da06be0588edd17c602c427b9829035e12fc75341af89ee53f44ae894f12be251447293710c36118c0b6859707925a5423585c70dd61bb438284790002001424595ff035e48a225fcedf097e3aea270c1212451136694590f2867702d43bd90a8816b017cc2b84f70a46257446590f3271252ecc348ff0816702dc793402989ee02cc01484d9016a0cec8f040b589b202cc014861b013e1474270919517c602d4c48988f1f9206b4a87904289c313640598029288213cc02f988f30ae3fd41c1818f1f8a2f8c8c744d9a6be02cc014960500be13dca7e8baf311e25740d688cb129e487c2f382d10cf63fdc2188f8317c64332218d50d097e5ae426884db24a21d9a014c029086247aa26bc789195510c602f985705de479a1f5c5ab0dfa0d7219dc6f5288219ac59383eb176502ce0598eeb2c0a3cb2059c33b0c3613dc059935f23c213b437a8387058251045938cab0b2205942a587690a3d02ce19d80b309ee53f44af93710c3610c42798387058251042c881650b8e2084ace4285850a354a218c51d004e460a19dc0b11e6a58147994029ac0a475a010c1452d7a00a419d80211c023a3430d8e95306e583c4af895d26e2232c90f82d11c7e393414480570cca12cc242854b2f4639041589776804337e47248e950c36583c4ae88cb297606b4043895f244e164402f97e91c3e0084bc68e4317c6383a010c61b2c1e257446584f72c6e021c4af92270b2a253c9b8846300be008472181172b6a1a0c72092292f450cee19d843109da135c02f91d50c365fa426c876d2c1e257c9b892bf1fea608426190ba89b313b427b9045304245b4c1480bb2289135e27684f708c63cfc799876d2506186cb248ec912be60849b892bf1e0e130e20285e12f4510c6775808700be43d430d97e9086260dcb07895f12ba489c4658591297606b426180bb22262f8c7c744c3aa1a3fd2218c61b00be465c26b904517c66244c2b8fcb035a26dc8f9433ba6be0cec21884c3218a186cb07895d119652ec0d6808712be489c2c8805f306e5fa45f18c5f2a1a02ec7f244c3867610c48c28be31f0a186cc4881ad00be615cbf484c30176133e803950f2281130e02f97e909ee60a485f84bf1ff110c619d91d9059610c219dcf271dde0a4405d8ee117c63a9c19d8edc897f063c621968f099261c219dc4f708c64a0cc148edf057a066c621972f051e34dc75d84c9027a0804a51836c80530514b5e80291c9e39340a296bd005213dc6c58e8d1c020a4472884bf056a1e74a3d8a3102ea080c34f86dd112653f4197833b12b912fec1b8e3e805300a425f935f22063cacc1b80bb215912fe014935f23a900a628e84bf099e00a426c80b48053118c261844f09c246440148f1289c313dc2318be32bda2574465894f1dda021c02f988f175e615c90f85e7207e06b47e38747291a5432267c4bf017643e4773805f30ae0b2c89a44bf897e133c26c91f71e7a60dc05d914289b3510426b80bb09b23c44c1b911289b302eca208be31dd660dcc478f8f031e400a26bd1971e7e2f8cc478fcb031e4112267c4c3089e460c05d8be30c363bb4c1b9891311e4014c348f90889f113c7a044c38cbe02ec26184cf1dc260dc88644cfa882186c27b846317c657b44af8303098e60dc7f2818f1ee1131ea208ea7031e3aea261c65f09ee130c78a8c9b243e232c4ae94fc8987510430d84f708c62f8caf6895f0606107e20f8f84897f02ec87c8f27059644aa20fc18f2069101641488db0809100627984ed23150c0e9b8944102ca0f242cb86e70b8e20845d94215835a38749778e0c828b391c00bc145002e0854200848c84d3022c1344215842a431418190ec880702dc76a4303896660aa10ac2150606100602f985721d5)))) (q (q (ReplayFast.packedGroup 6 0x620481e452d88be024427b8489002e14b480f985d1fc114b62448091002e102c04584f70a5a02c4760985d1d7114b627b805f246206742968381204261747f1452da03661747ef40ad815a3d2a22fc45f0919133e0588ea52e063aaa22fc4890816024427b805f271206c446688cf119623944a9895d2b6a15dc22f8423176e4f2c0a285910632148430984cf220a4f4c87e44cf8116133c1c090f0899f43ecb0290fe88bf12249c488cb12ba102c27880912aea051404e8f8308be3e041608db888bf0b2c7c24423a712232c4ae9574881743a41e7c0bb214e0f241e7957512ba253c46580b11d76017c9188baf30ae487c2f395b51ff206b47f982d10cf615dc28b983d09b6518a1e7d88f09190e2e882983d21f90df60588eba860355d44ae894f12be4afc3be805f2462548c2f398571fee3fe4168867b1fe60a841808320860f1bac6ea4303a86e3e0214ec2a1053909de7c394371f1d06fe05b8f32827702747a2412180be06fa056cf4330ba3d5204ec0bb214e027409092ef035a13dc056877b0a46257446594bb18d604ec23640ad813a0484635813b015a460a134c6e706e5048609d809d04d2048405882771e15048627b83030ef6148c4b288b72666257c47a8489013a04ec134951105360374048814501623b84973863702423b2a181c269015a110215dd3330c322594b06429d89ee1dec2918965116e4ccc4af88f5257e09641be4277a65a01ec13b419da8b21864465895d2c1904ee056809d30360674278808b0276310c14e85a703be0344977838b295e18042f1429d815a606c7728269813a13c4056808b00be0b2cc2b82690ef6278c4af895d257e232c9c48ff91fe60dcc28b83eb0b421b9c1834269813a3fdc88290fd0362624c228413ba0a60824244809109ee617400b40ad813a0a74056819d009a0aec13490a0815b02c404e813b013a0a7405682691dc102b604e819d28821224048814504e21df414e804d307202b413490b306063fa214ec09d033a51042448091028a013415d84f101160a741e7842300be615ca909065070241a21e7d3db0c86010c90396a112c2501c309884719aa44b214ec09d2e0604ee0ce944120a5027605d809c816b0ddc85b409d816202d404e8f26816b027409d84f7079202d423684ed1886102c14e910729fa257c9b892bf215e0dde30d8376853b02d409d809d079211b4058957512be4afc9b8877d081613b4621861b1e5a130c76f40b5813a12fc05883c90efa13dc05a94fd12ca22dc999895f11ea03748298271079e59340cd829d22c2113e3208120879f04ec04e83c9016a11b497e829b09ee53f44b288b72666257c47a80dd0242190479643778eee130a14ec2a1053a4582090c77d04e2580400386b70f920ddc66740b5813a12fc04e83c908d21df427b94fd12ca4ccc56682712c9a02c4781409d813a04841e7877701690f3e04e83cf21ed0fa6999964c879f02ec1f483cf08175104160866b27f62c9c03e8b7c879f027409084f308162b3402f84f72a42615c291896512ba4ccc46594bb27120f3c227913507063ffa227d055217210f6138964c88171df489543e9813a04ec8634303ac9a242c9c4412187d2027609d83030792027402f952102421ddc54f8c013162548c087895f035a15dc33d9371257e018c20584ed1886186cc2b988f0986457421e818f1fcd10f662189b71fcd102e168805f30ae623c7f496b9031e03445fb92f1027e34ac8c984d109b60db421e87668243017cc2b8baf311e102a04ec3c9060604ec05d805f009a13dc09084ed0c3653f4c2b8baf311e257c9b892bf08161ddc261844f053602740c7819b01523f4a227c05f2a42615c5d7988f09ee53f44ae88cb129e179c33d840b0eee257c9b892bf0c36130c90f82d1035a037422784cf08be138619083012155113e27b94fd12ba253c2f3868112ca22dc999895f11ea017c5d781b7036a0374829837d8eee19041be8316881706b4205818f1fed102e7fb89b721f9048602f952101ba43343bb8a9f180262c4a91810f12be25940d6812108560b4433d868126e24afc47a9333116e186cc2b988f08161904202844f09170a84850444f8c821c6438986e706fa445cc1e911086fb09c418880070d6e0df466244318dea1e3480a82510a2e406a181c05f0792548427b80bb29fa14c4c2b8baf311e25940d693330606133c177912c86770e0c855430380be5484566877d04e259348ae90bf09e60e0c7f3413b8a3a04ec18197f51dce02ec181813b067643da0d7d3db315206ba1f4c52d21e90c0e09d8421012212242798021017604ec02f98572a4206bc1819441031e0fa489a82ef22750fa627b814912ba232c9c48ff08607027c27b83ef20c6424c0a4838312ba61ac7ee41af80be548427b985d27b6190c24c913504ce44ea09dc0bb07920fa428e83032fea11c427b8431089e06bc09d411183360d0c03c811082770fa428e83030275113e28e943c8863617402193211df50fa605d805f0792548418184f70c3653f45d7988f30ae045c4af895d035a19ec95f894511964f6c90f82d120a60fa426484cb2a1a3fccc1e8ff887d311c42188c4300be548428e97f508e213dc1f4844f305242fa1f4c77d188613dc1f4818f1fee60a47f343e9a43e0b44026809d05360fa424586e709b6490ca868ff68917) (q (ReplayFast.packedGroup 6 0x1224010861b153e0f3c4af9371257e059c9199321029e000407f8117099619ec0ad8a9f12ba54844658777013a212ca9182d11f0a60f47bf416788da2a7c4ae894f11961ddc27b809f1096548c2f382d10cf6326c8509829219242ccc1e84cb3041053e3bb861b3052101431f8f86829b053400b83cf091a13dc30d852112ba232c4af937109da608404e805f014606b4877866b164e0b049fd826100fa136c37c940d0486058c3f383af06c20d3a0a6c0910912005c0108a9f12be4dc495f8377079e05340588a9f12be4dc495f837709da6084781414d89da005cc1080910912008454f895d129e232c3bb84f71096017c05198b12c7e45740d68577029a42fa09dc51728c503fec10809d1ee502be05480ae816b164c30a963b2c2d005e00b80b50841014630c960c802f02ec02880b5079203fc02280b109ee53f44af894527b6259499980071de21df413880172c9a3c4c3568efe81ff027427b94fd12be25140588ed127f23a92028c0bb01fe04ec1e480b5088202c4779800700a21ab427b94fd12ca4ccc3be82712c9a3c0a09dc3c9016a001c54f877712be4dc495f861b098603fc00b84bf056e02dc76f40178c82186c54f8965116e4ccc4af92bf0eee005c150827102fe0c5c19083110d6e2e9c41388230dd611342a797170fe103fe23480b58122122401080b5027603fc0a780bb013e0fbc0d7910f246246320a7c0910912008405a813b01fe053c05d805f000e06bc200918b221e0e0c0ce9186829f12240488021016a04ec07f8007212a059c84984f3070503fe05d84f729fa2574465895f128a017ca90809f013a03fc0a793db07ad053e83e8be31edd03fe27b94fd12be251402f952130ae001c0a793db01fe13cc0cac383219103fe07f9114829f13dca7e895f128a017cc2b8007013a1024279838302724fe483c413b817612240488021016a04ec0ca90f7029e017c04e81b72a4244ec3be957504e225941e993332c9a45aa0dbcf8b24623f0a0cac13b016a001cc4084ed21ee0e0c879414f827613b405a809109120084003909502ce424c1c190972462053a0b3c0910912008402f819d029f02ec831413b816a017c00384f7175e53f4c2b81ad12ba253c2f395b50cf602ec24480910042259409d933300be54840a7913300be5484028877d04e2593488286ad217d053e2448091004225944ae88cb243e15dc09d933300be5484276809d029e05fc0b3833b029a44fa0b3c2d100a213b4350877d04e259340b383830d5a45720b3d16121fa0e2c0ca85ad0a2e18b4308807d0eaa30520a7c4ed029e3e441c18f8c829f01443be82712c9a3dcc3568f828277017ca90905b09da41641c1905682733dbc7b683831ed502d604884890042017c04e84f7153e1ddc60098572a42257c4ae95333162043c0db81b5257e235c47a82d10cf61a0405a813b029e109c8c691871f4204e417a8012829f3da49ab9076827702ec02f8777021e19eca9982d1153e257c95f952130ae414c1fd90c9219e04e6c1e86e709160c8205ac0910912008402f8777021e1a04c588577153e257c47a88d7180206d40db81ad2a662574a909857000e027409c80b5029e04ec84b414f85ea004c7be413b829a424a05ac007056e2a7c4af92bf26e202d209cc4ed01221224010805f2a4204e487c80910912008402f8777021e1a0454f895f11ea235c95f8c01036a06dcc58953312ba5484c2b8007013a415409d82a100263e2a09dc3210dce0d7c879413989da2a7c4af92bf26e2017ca909857000e0ddc09c8195220e458c8ae835f2096565c373832082732a7c4af805f0eee043c34088f511ae30040da81b7316254cc4ae952130ae1bfc350809d0a3a4bf414d81390f52416c09d801302fe09c4175807d182904ee00b8f928273186c97e829b153e257c95f805f0eee043c33e86810cf662c4a9982d112ca22dc9998c01036a06dcc2b905309c209c400b8641062e0c4435b817f174e208c22682dd11610416b81919881ff55d44af894520b203b69ed90cc8027232c01f864105b6047c4838139066609cc4ba821f002603fc07640c78c865a82003c0bb000e429a056c9ad1df5001e20580ad020a54ec80580ad06fa117c3bd84f70a46259499982a52e4a102c003895f257e02b4063895d129e022c02f9231033a179c81786a70e261b9cc078ff8820b02b41be845f015a001c06386ff06023f3a063c489012205149af9030802f13dc3bd852312ca22dc999895f11ea0a8422740078816001ca9d8017015a3f9c0588fe908be1dec27b852312ca4ccc4999725049e257c4a280412b12155c2a88ec509ee1dec291895f128a11e4152895d129e4afc16585e724ea1c544ce40ad89ee117c3bd852312ba232c9c4848c802f04ec058845f0ef613dc291895d11964e2404e8ea6800f1224048801709ee117c20580ad26ae3fa427b93570ef6148c4b2933312be23d447292bf0b66031c0b3842304660a84320827106420c5cb2680070622130437687cf088e04140a740ad8912024400b86a109ee117c3bd852312ba232c04e80ad2712133a22fc40b08be14b4298862f206514c622f90330912024429880168a5b117c2968ff70a6302c42988ebb24623fe2298c40b01160e0475d805f033a3fca296c52d08be3fdc0588ebb081614c41658ff88a63022c1c096051d92) (ReplayFast.packedGroup 6 0x3fc009981f018a414a064d4371ed9031687680c904564314009805f0076098427b818328a606b40dc9509117e232c90f82d1043e13dc1ad803b2a1222fc4a790f1018a43aa130c03b04c209a602f84f7012a231c45f88c1286e0a5425993231372232c4a7895f23ae487ca5d884b05a206b48e987a5018a4764aa6960f0eda1ba431b86132bee1b7c99298ce84c707ec09b957884c30ab4127d43721ed08ce003904c8457083400940c9a1da032415690c5043f50dc87740c980260324a1b90c4819300ec04a88bf11960324106821f0f22487c16884e9009612cc8d984810cc2157492293930456145c43887628457212c875421f8076025445f88cb297606b442580c9118e4c8c24484b3236618dc10f84b32366012c27484810aba49143288661052a1e94310883710ce25b4305845b08aa4b84abc421fa3ba55348ef420d816e3b92064c03b012a230c46c88bf1196231c99185b3010a118c8c1821900be515442594bb202e45fc0d692ef12823e7c8c2817b0191078627b930f012a22fc4a795b5119652ec2f788c1305e53ac3b491e30746476a0dbc4f7261e025445f88cb2976253cada85ef29d637448bf83a32309004e00990a6835f5dc4895401381fe004c00381af036e5dc43a941b7802606bc0db84f72622186c84441b789ee0a7c9a59310835f004c0d781b70383211c1a241b789ee00f40109058835f13dc009803d00420a7ca7590850ed20ffc00984f72622067630982128027001c0ce8e55033a004c899819d20c206bc0ce803b09ee06d6b95852112be2304a84912a835f06bc0ce906109d200ec0da82ad215a50dc89841b5812a231c8979323286e57dc1319130835f067488640c9aae25534ac588030c76191c0d780c9041906be29b8558833b03fc829819d053e13dc01d8dd2833b004c8784195af5e1cba0a7c61b030659ca08bc7e70add004e00990a6813b2304a8440138026027486284f7022e0654274829f0076053c0ce86f5070e16942d1949b2b72173cb7d872e833b00848f0414f809612cc274851b011a053a0cac117000e13dca1c88c112be231491f819523aa06748f08ec323b6186c161419d853e04b20cad43721de0a7c3bd815ba4f243a208bc51b011a423408b84e9009612cc0a7d5f7090219843288c62822f13dca1b908924f6423a04ec09d1dc9041613583092c7a020204ed0ed022e03fc862943721de13a4afb809d214e1dec27b82a709d257dc32886370966012c2409053287200ec46388bf19064c8c46586130e2652ec37381ad21d6168428b81050c1221c40f7409da14e18dc02f873b09ee0a9c3bd9053287200ec46388bf19064ccc47c88cb014a52ec16982d504de027208bd0e9022e44bc08b80ff029e4434a1b913100be13dc8309529117e232c4a780a529760b440d6912d018b145c3c7886b139a1d7c062867b277218420a7c11701fe4434a1b9061226254a445f88cb1095045e07f8117029e13dc02f908d287222fc46580a505a2056c8f091db02cf1bd44ad415b89ee423401d8020829f03fc8629437028a43ba0a6d6191ed9051627b927a825b1dec93c4117a1da03fc862943721de185427b8c830076414a082c05f1196253c052822b297503fe0038e46818b13242d492452bed02764a7805f08c617ac2f781c112560c1c2484021854e0d42003c0bb000d005e15290b2800f001c246401389120512003d0a70042005c0038197002651040488489097248c487840218042004c003801709e20e0c02f819d21d500860098017000e065ca20802080270274898809d00260b2c88240138026027406280172a76122400384f1032e169c13c82d7025a52ba062d88121f9027600b8007032e004ca9d85a7013a30040d6815f24a21ddcc58857700be5484c2b90eb0c22145c878409d802e017cc2b84f1000e065c009953b0b4e027406290ab215a4d7c31082d701fe177a062c01700be615c0038197002654ec2d384f70ef60c64a99852305a22574465894f0146179cada81ad0cf615dc0af925121e21d7c293878f21f5004e2448091028a004c062913100be48c40ce8117020a427208bc1172e06433208bc01704f64262062c0132262005c009848901220514003804500be48c40ce91050d42065c61b84f101160b1c87e8373274e1bec24394852599004e00b8489012205140038197008a30dc14d805f09e2027404584f718022a7c3bb95212a46615c21581b512be2574c58810f257e235c47a8681029a031408b9357002641720a6c017091202440a2805f0eee043c3408a9f12be23d446b92bf3162257460081b52a4610acc2b9521000e065c0228c37053613c404e808b018a045c009906920ca0dcc9d386e712b1045e7ae8f931f1a09a419040c5802e001c0cb85a7091202440a28c01035a05740628a9f12ca4ccc4af88d702be1ddc0228c3709e2045c14d82c720a60fdc01f8271259a0c442a581e103ca03a208bc4890122051402f8777021e1a0460081b52a4610ac14e905281ff1f7c9ff94ae804312240488144802f43a405d80ff002e027404884f709120f3c0a1811701620084a7e923312ba232c4a7814d098e3ad20a6c09d109658fc7c1944109e6050c20f83831efd045e1e780ff029a13dca7e895d119611b427b809f1096017c86680a509e6065464d40ff829a005c04e809109ee))) (q (ReplayFast.packedGroup 6 0x6941f889e32bba51f475b81ad2aa1058e00980ff038205940b182ef060206040b4830d06b6453a186c0ff06960d14606901086030bbc0e0816301fe0c040bd8fa6860303fc1a58181062d0bbe0e0816302ca004c14480ff043e0bbc3ce94a506725332177c1c102c603fc177818323190bbe10f816501fe0da4133c0ff303e004c144851d09125b3cbb98266843f03fc0c1817b1f85058e0b18013037f0ad4c0141638f1a004c0b2828901fe14742448183030205ec0df82ef02c6529419c89b082c7017c24480130f1a1bd407f851d02c6607cc2b821f04cf0ad469b82892d9e0d0c13342ef8912147400980ff0f1a060c0bd81bf00be615c1778fbc837f059415a80b7051233fc75894a52d9e0d0c69b81bf04cf19a4aef84b70ff605ca0e0c0b701fe099c180830d03810d6e15a977e838303fc0e08f148603099c07f8301061b22ec8c24301816e03fc78a97711e6d099e00982b5300603fc13388bb0602058e02f985702c60bbc8c3416381fe077402f878d00261bd456a9857175e25740d688cb129e10c4128921f0bce034426882d102c50c0613380ff1176017c3c686f506023e849958833117e50748c343018f1a1bd430d80ff1176017c27b8ad530ae4bac4ae941d1f45099e05b8ee7016e03fcbb88ee081db0c0407690ee82ef5bf49d7968e81db099c87880130cd609ec18680ff01da441c0bb822b831a44aa0bbc0ed22561bd40098b270a9603fc5aa81770ed232ac14d8097117e0fe412841778dea004c07f84f719a20a6c26b40ed861a004ca1b8b270cd60d6c2b0856901da05dc4ae957523aa03fc0c6915e82ef03fc00988cb129e52ec2f381ad0cf608ac8748165031a05dc7f3941b0f7d03b6a1b80ec86b703b4bc480fe81db1bd400980ff09ee1e241778cab0536334404b877d118203b487d430d8dea004c275866b057e0adc65587370ed203fc00989e312be230427b8821164e152c137932b191e3df2133c0130cd603fc186944704f6099c1ad8377220e061c7c9437786b613dc00980ff061a511c335943704f6099c1838fbb0072061ca75877d22d90d6e27b801301fe0c34335827b04ce44cc593866b060e33441a8c769180d0c5e0bd8f9a84cf099c9a2866b17e10c3618b830d22650cce59385690ac25094275866b073d0c3600980ff09ee0c3488386f5164e152c275866b2e5606049758321104209bc77a83331f150c5ea1b80ff09ee0c5c1a8830706b60da60c1818122d50d6e668877d23c50d4618b8013286e19ac0248489057e1a741158013164e03fc1a8818302f605a47e1903b06ab5bf49d7435180260afc424801309d62c9c33580ff0e6e1cc437c8769275e57747c24317802603fc27b830d0dea2c9c2a584eb286e19ac18b8cff064220841378f331e0a1df417543178dea13ac593866b00920e1c29f831706661bd4190833b83066322199cb2700c2146c04686f509d619ac0248379275e1e244e782032ea232ac1b480fd048d0c8639787370ed20a6c668431789d65e242b793d50fbe0a6c397876919a10c3637a801301fe13dc15f8cab0ed2278c4af88c106190c46aee8ea6861b1bd4275866b057e1cdc4108b2700924f542a5826f2656323c758856f0a7e0e1a180d0c521de0b8c18090c486130a8c8594307854642fa0d7c1af01fd0c0607f977121d10bee15190b885d70a8c0c08cd085c7070407f42dd81fe5dc401e801309ee4714afd946f02ca05ec0c086370a963df461e90b885b7159ca4042d58b4e13a402b82b103325dec936815f0cb200c406c83ab1a510b4e9bb819f0686007a165c3872c1609ea161cbb71c3d0ade15f89d0853b1bd43c4875c84c30afc130427b89de1e247f642798c2a5d7a139c5972e75099e2ae8b2684ab0074ade42338df2147a115c6f72e25085e28d8c9f061a0b441fe92088427145c30884db0ecd004e00980fe82c719ecbc682fb02c504ee4a795b50aee232ca5d81ad0275047e14d8c2681db13dc466895112be629a009d053002613dc056c03b2a3d004e87480ad01da004c27b811f042e084a10fd8a522b9085e37a878d2d5213ac238803b216e0aa498782171fd9084e106867f21e106de3b89132823f004c27b821f214d03b600984bd21dd02b601d801309ee02b407687690ee2047c10981b727b62534903937512c20254290827504565a64171825484571bd4c5484d8836f45f401d8275036d084e3b884f7219e4f6c90389610a42184c87c876909ee084a08fc013015a13dc10f910d27b625349ba8ca5220e0d2c11540ed802613dc10f89e312be25149ed80ed04661cec05b811f1dc108ce4f1895f128a4f6c86789e312be25149ed867f043103b600989e312be25149ed84f7043e4282056c013015a55b401d8013097a03b41198094815b13dc10f84bd0a3a4454056961127b6190cc5482730932099c89f41b7836e0862139d1472ada4662076c8c3240e03b209cc1391e8509be0c194a084d718dc95042618f12579a12ac4f70076547c10f84bd04aa3c3479b93db240e25841ef852084ab55b421a422b802608ac27b803b000e547c3a9422b89ee087c01d8095261e230c90393db0c36443a10fc03b0efa31d208fc05f30ae12f404284f708c6278ca9198b1021e257412a867d1196047cb1b835505b6241c48289750af61ebc29c86f3124103162a683bc8027) (q (ReplayFast.packedGroup 6 0xa408780ff02f63eda014c13b021e03fc0bd80288277008408780ff016e05ec753410f83c2043c09d80ff00e213dc0ee8097117e2304465895f2976212c0d682190eda334210cd4fd23c6476c4a091d483bb043c09d80710dfe56b407f413b80e203fc27b87772eb63342087c1e1021e06bc01080130512122415896cf26ee070432c8633027603fc00990f503ba05dc7fa413b8026008414496cf0cb219b402f80710eee2a7c600867f3162609c4ae81b10aee086409d81771ff108660bb8ff2841b542c03b41e1841a00820e0c5650381043e10c810f043e01c437f80ff2b5a03fc7db803903c203fa10fc07101fe13dc3bb95dd19a20abc7b9410f835e0864087801300420ac402f828901fe13dc7c080392656514ca2a88bf118206b47fa88cb12be0b5490f90f505a259243b4976e821f01c407f87772bba00a6038805f0eee043c33d952305a2609c33f80211f0a00a47bf421980420bd46998021016e01c407f87770621084e92c801e835f051407f80710042073c0038219035e03fc0388021039e004c14486ff05625b3c9bb90cb0406300492c81b12d1e3fa20d7c21301fe01c401081cf035d0866c5180771182257c54f90ca842703fc0388021039e432c07f80710042073c3bb95dd1ee9051607f80710042073c10c40218042429a076d113004e3be2010c013004213dc07f8071054e1dec93c822b144a43a2010c0ff00e21dec15394ed0042004c0a280ed02ca084c86590f5268a13a497385650c6e19644f1895f257e2b12109c07101fe00840768165054e1dec0098a9f12be4afc1158213043d08ae07f80710ef60a9ca7690c4843f05148744213a68a13a45a2420f81a25d440bb414581fe051403840218042429a103d0d101fd008607f807109ee3dec01c802081db03fc03884f701d906be0bd8f9e823b147429540ed8ef60a9c66840c58cca0eca038d0ef00e203140d782070026516ca2382b5016e0bd407680ff023a05940c08169041e607c8a6420f8026511c07f95250cfe257c77f8ffb181a1c6a08ec071018a06bc009945b288e03b407f811d303e084a103c35b002506be00980c5056a02dc144807101da1cec07f8007091206bc35094370cbe1e74a3d94a512e6607c51881752a36080c34f86df0dba01ec4488893065e0bcc21f843910de5ad4b4c98d5041e2fea0d7c013018a02dc144807101da03fc0d7946d0cd62c9c27583430692152c2b0820719fe06040c1867f22cd081e07f84f7023a43d4137942510420c820d7c0c500e203b40d78206842709140764207816e03fc865867f023a060c78641af816e03fcc0f867f023a05941338cfe818b06bc0098071018a511c17190a0835f004c03880c501da06bc10382910cbe13fc3ba8013288e03fcbeb80ff09ee00f4a76946f0546152c0c59688840f13dc07f80ed002601c40629447040e0b8c86590b32a420a8c0008dd2840f004c03880c5288e03fc1a590c4835f004c03880c5288e03b407f84f705c606bc148865f09fe084a0d7c0ed018a0b8c08e801300e2511c86540c5818a06bc07f801300e20ccc19d41af80e20314009943701da03fc27b811d225e50dc3ba8cd105460ccc85d40c580e203b410380ff035e087c009865f052213fc35080ff018a08ac88340c581fe00f40428013041213dc23187752b82374ca3795fb12be0bec2a985b9018906be009865f052213fc07f84f7035e4284109c775061233420d7c0ff238a1dd40d74207840e084c07f821f8306431a109c0ff0426087c0c19136843f03b43b882dc842703b43ba82dc840f03b408e90cb023a03fc8e292530eea230489b895f2bd901c6076801300e2087c10383a701fe05ec10942078912004c076873b043e081c05b807104ee0e9c755867f1f4909de05b80ff303e19fc75342138e760474109421f80e203fc10f827702f6004c593866b01fe0d44aee42778026087c593866b08e201c407680ff09ee0b4c13b87712a4254140008c3f28250b4e009821f164e19ac03880ed01fe13dc18195210002374c14d95052825087e03880ed043e0b4c86280ff030e00e427b834b220e24dc6e942d380e203b47cf8f7101fe0d2c01e84f71ba60a8c7b9421f80e2087c171910d01fe03b401c80931182257cae14245823a460210fc07105c63dd2038c0712ec603fa038c0ed0e7603fc0098489023a01c405b82071f6e00e4aee8093117e374479542138912004c10380ff000e388c45d90ca840f0ad414480490cbe1e74bfc824502ea080c34f86dd2a9606ea038c071286e03b408e80ff060657743ba912e80e301c4076411d81fe5484a92800129e901c639d80ff040e4cac45f88c11196257c109811d013e01c208ec0ff040e4cac460895f0426431c07f932b1182257c30d98230239084e07f84f7262a5704c2442079eea03fc8e297710eea3e2a0e0c2b105a5058e00f937681db03b40b190ee8277232ca5d81ad243e0b4410982070275058e0098163074e0704009828902c64054a3680ff043e0d0c1b4421f8382004c0b19015043d07060098163074e004c144816328da50dc0a38049202a122415a869d164e1f9c2a5866b09d603fc27b81c10ac2042c1e391ed24ee09ba0e0c013056a0a240b198050406012480a8489286e1a74a368b270fce19aca0680b7028e03fc00384f723c60c941e387690356) (ReplayFast.packedGroup 6 0x1bfc39d861b2466052c8ae81392c4e063c19281ad145a48ac928829c8297186c4be88cb012613cc13d86f501162f842898284815b02b489a80c720c502b656a895f128a4f6c830405184f6024c02880ad1e15014613d86f5012613cc0458be1008a02ec14980511b5260e41c084dd0296444c80e914d231e34540b5861923f223b4b70414b8dea13cc0458be109ba0e0402298391b5213f42c8817303a206c415d895f12ba239446594ff001a052c0b590b285771df4bcd41d1a0360aec0e841738dea13cc0458be109ba11ba028c4fd012602ec13d8293015a01448c491130c3605cc80e81b12be660d48a641738c360a4c05d911309e6144c37a814305ba0e0c190914d037206149c888f112c62b52028c0932be609ec04980ad0176014480b917d02e644320e8c77d1faa10f480441738c360bba028c09309e60e0c13d80ad017601444b388f303a241dc83c906b02e641720e8c093017609ec05684f30dea022c5f0851303a10b5627e81b90c3217da028cad5230e014488741d189e60e0cb4c81d112ca257499988cb12fa0a148ae82d522210a1627e85910372563c2fc82d110ae1e24a6741d1850a583488740ad8116011405680ef894e352a056c6f509e6022c5f080bb0526019c58784a70a7e09dc457409384f60a4c0568da901260744077830113da3cac19a8ebd1d710c061498da91e560cd475c83291d7d07460498495015a074404983011e150746077809304f602b46d4830313da0c447788ed11d823c3c3be803b03a10c0e077809306063b447878eff007613e430c82a9261d03be7008093815a024c7238b851c8e024c13d80ad1b520c7418b80ee865b00f42778c350ed253aca49829b308d03be1498da91c5603ba18ec4ef0dea0cb418e8331066b05a4077433189fa3f4c7ef81810372554457a432d8f1230d218ec4fd0c86600c4239862812702b404990c5060309ec28984ef161e4ba42b1855d0caa0c043df4093815a024c18bc9ed01850c4e14f8c88812709ec0568e471b520c0c18980931faa05a4bcc8096862722fc189816923f245fa189cda9202d024e01d8ca52fb2024a181c27b015a36a40ea94910622137474581a32fca2ac451a4301818620ec438878d18ce0c4ca6740ad84f60a4c0568301062e3b9c01e950911863b54795920727ad031e02180c6860302b413d8303063a3c341888300863b02b418e83111e150c7630d827b060602b418e8f0a862f02b47004303815a3b8413d8311060502b613d8293015a43a4bc58316865306041944325808e043a18bcad512be2514bc88e34815b0c5c188917d09fa39ac0569074862f09ec18b832522fa0c0637a84eb0096129c87289130602352a192c27b062e186c18e90c4861b011c186431d80ce1bd4275804b161e4ba425390e50caa22bc48981a903de352c52e80c312d220d41898c66862f0c5c13d917d06070c2448e8302862f09ec18e831703060c0c83a431d863a0c5a190d18f05e640f218ec4fd01590c5e30d827b0c4e39ac747830903724da4548431184f6019c2758b0f25d2129c32a88af03de0e94061430da456043a185c29300ce13ac58792e9094e1954457806d0a7a07bc1d2826e8613144c03386f509d6012c58792e9094e505433388af0a7e52742b7931f23f616240d4836528450c0e28980670096129c99f88af24560e14180c4a70a261bd417981a914a10bce27580ff25d10416082830a82e7186c0b942ef8efa328a171c0432b524f5a16ec0450d590b563be843c85a71f5c3fd42cba6320db2142cec322fd09ee0a290d284ef01b4137d26704d35b1c14c83650b11099e30a8593276a585a122c77d2c2e468a077c27b300618dc14d93b681970cd46d580cb01de230a115c3ab0821087e398951b29f1086627785a7070d081e28b85ad299e49445744121824247e400293f283c3219445141dd8c6e09ea0e0c4ef059506be9cb8379275d069e264872e82ef0fac1f641758dea1e2439941738372589a0a2c00721b904ee87090df21864b047bc410f811e034401b40ff811e52741ae40eb80a6044cbe1852e81b7305460886af182d031601b854701b501c6142838680530d9c94492c2804313cc37a94410f12567441a95f30e66586c2d781a6803f0abc85c4013811e034402b82b1068605dcba886592a8d001e00380eb0026008400f97bb144a01c407f84f7216e0834874401f800e004c010828900e203fc27b801f005203ac51280c50536043c01c90b7041a09a2087ca25216e08347d940eb81fe01c401081cf218900a60098021003e001c0a28a25016e01c407f84f71e4e02dc1068f02803f001c00980ff003e00a4512817b040d007e00980210562001c144804901fe122400f8029144a12cc33295f72c2659440f983a1281a05d452a84c50992152cba89343066204dc970810f265650ec075410f9efa5a9c7bf9777063a247c36f8de90c2100a600f801300420ac400380ff00e2073c1448f75265622fc4659781243d007e00980210562001c05b828901fe051451284b30cca584c0f983a10a964d0c19881371d4e106c773400781fe001c64b810e800f00a408781af0042004c14480072d9e070432c801f02ee23aa00fc10f091200a40098021051205941588de726ee06bcb678343003e11f42b0866d249e577c0b9832d0832103c409937a8053))))) (q (q (q (ReplayFast.packedGroup 6 0x2354ac78ee08367033cb3f41af80a628a408c413180a20ad414481b282330db49cc8062803b04642d683830a261e340288131035606bc33487271ada21c40e3801d03764a6445241c780a2144c09881ab035e023c0e3806706fd071e0288119039a144c37a878d026206ac2d681af1ada21c43b183830c6a1eec23f8727056a405418d86370356329c85b8249251a01ec0e38e8d1cd638542aa8bd907aa321a0e3d443218906be15a878d03b609e400e413180a204640e6808f0f1a014c0688a29040e06bc02885130dea1e340478119039a03440298a29040e04c431a9015056a0e0c39386690482091492a80e528fa071c4d290b7042f085c6978ad11aee0f046c3420781a20ad47a4821e839b1e3417081cd040d087eb4d821e849331f461283d518d104c6143945f0471036606c81311af60f346d2413187b60f546b840d99a5a35441e88d38803b1e3415a801d0062035406c82410492586c143827f05be362208cc0b70f1a014480a86350262329c0d5811904f219a4b46834f1ada0d9462d87bb02be1624928862717f20a1213cc2b50e62076c95b82872819076e19b8730823304c40d58ca7016e144c02882b50c6a082402482892bbe09040d98243006219a4b46815d18b605cc0ed804f02320494b4c86270ff60b3c63f8bd318a6038c46f4131a16e023c05b85130dea1e3402882b5202a18d402980d11452019c1449699036609e41a4834102920dfcb46836d02ca042c398821f104206b4098940f0f7e20343b182d1050a13e4290895f12ba4dc446582b32b1e02ca142ce8f23a63ca4bc5917e84f3144c02882b5051206cc0338325011e014c0688a2904f209120d9c78d05c206ca13cc051202a0a2431a85130dea1e3415a82430cd25a340e88165011e0e7431b80d104310916ae895e126f90866b4c854b24aa0394a3e81ad042e07760ee84f90a42259c47981f683bb07740fb4217888a61cc69741dd91de23cc4a2932f08ea461a0e8c0d100a661c408a41b3a99e10dc19741afae120dfa0b9c5130f1a05cc170841482e7587ca2f88ae82930344047834906825a34a5194af28be0dfc3984145903a0eba0a1c04330b103969288a01075d031e37a8789139e4e82026c04d031e2a0a056d68d287d024e27581af0e5d014686e80510162024c028808d0dea031c0a28293211a1df405680e504320e040a18149066a3f7a0a4c03d09f21864b3982eb065a378a0a1c08d2fca168c1c08219052642343be80610a36387471b84f92c2a06cc30c88e712ba050c706897d1c625b2c2bb95c92b320dec2b3834700f656ba072c093028a0a4c8468051018e02b43be8e3502724222056c293211a1df404680ad04325f941c084dd1c663f5483c84f902d2585430c81d0815b146c04680ad01ca41da056c08d02920a4c846877d0a3605cc056907482e705cc0c1861b01ca3f54b21907883a359cc4af800511ca5d320b9ce331c3a13ac58780ad02da152c1338e368293146c37a82f320e905160a2809320fd04e660d955881df00e47b140c7816e4182049c05101620144049827b1c8e03bc14980b7011a04e401d80c7287104e601d81390c8644ba09cd4432d4205540b48381200103be723805104f60a4c28d808d01ca03bc8c094391182257cab1877d05a258540b3917e81cb02b407240ef816e146c04680ef015a4432077d10d01cb1bd4a0a84dd06160c22056c04b01dd024e02880b7028a0864049804321a60a4c05680e50ea6569c461920727ae4752072c0432a12031e461920727ae43b2056c2191c92186c72a985b1d21024e02880b7028a1bd4049835f039613acbf782d1015a0a4c865910d2ac6390a056c6f506be13ac860409380a2018405b851b0dea024c14982f3219642843be80ad287223044af979a815b086485082710efa1bd47368e6f0c3613e42c9961712ca2574999897d0f12085a049c219016e146c0a286f5012602b4a1b916e815b447c73d91ad236245cc14f861b0306164c275804b01fe0d64ab240938432024c3be80ad287223044af9615048a46aa056c0930efa086428d808d0dea399c73c8e7709d6012ca0a80ff2c2e1ce44af854b26e20f9c13c4093816e4462028d0dd04f60a4c049808b0176011402880ad027236a4c1c83811dd6031c0a48ed91d723b3c27c861901c905263be80430c864f5c13896a112960fa48ae4139815a09ec1498f2b0126014405680bb1de604e4c2d8ed48273186c79340e58366050a063cecd018e3bda056c05104f6024c14980ad01ca423409c8148829723bc47688e51196559a0a4c08b07020a4c8ed41439ade5b8209cc04303ba5a82072c27b015a36a4049808b07020114c1c84fd00a21bd42798be10b2202ec09c877d30ba05244ae88cb01ca00040ee9492827313f48838139200241940d8816b27b6250c465921b2acd04e657a895f12ba25149ed8fd102d647e2056c27b052602b409c91d5311e40c209cc27b052602b487a827b012613cc05682930706476c56a814b12b902b627e8051012602ec056813930ba422427e985d311e3f6a09cc4fd02725cac17190628273623c56a97011fa102b627e805104f61bd404984f301162f8405d8513070602b4c2e814912ba232c4be813921261864142413980a213f404980bb04f613cc16e8383015a05244b388f312ba61740a1851300ce) (q (ReplayFast.packedGroup 6 0x14433580712bbe34dc02881350dea0db406a80c280e3144c02880490cd219ac116872b1b1a01ec061962d2b920234038838480f322b41ab88a480d3023403480c5070d01ae04780ac801701ac005801d00a218d428986f50f1205240558841106a4c5c024806700f201ec12382432c5a22bc3df802d0e5a07f2055c5130f12019c03d962d00da22bc09480ab018d04663c4811900a105269bf89cf0185031e45488ad10da4e6a055c1290f126074405846b12d101ae00581ab0f1201ac063801d00a218d428986f5108220d4033807d2c5a22bc061828d01aa1efc2c1920a812745640a481af012501ae3c4800b00a24ff4063811902de02ac0dd806a8157014428986f5018e210431a88350f7e012400e811924d6002c0b793fd0486091c396802d04022f840bb854302be21ec44988910ff61d8c1b082e901562be45fc95d92d3246f20afc16f00d701ac0a9d0311f6e47548af81712301046631a80f98a261bd442088352d1a0394bc240c78f12031a073d801006d0356289815d2dbd031e00581ab01ce0144398829b0092019c37a872f0992144c9fe800b003a18d465380c305e2273c22e96ff19ae0e4404080d500d6036c08580c710d603e4b4c91be81f332546298c5d078a03e2073c00b003a039a085d25114020eb207cd15922ba13e4290895f1182025c1a68e5e81cf1bd439784c90e62019c0288049194e030c07381bb046222b406d808081cf1bd44e780510e621cbc26484cd0a2618d410486ff01aa0eb407c91590216036c063886b2d3232546368c5318ba2014073410b80ce519cae498010449036e37a862712d221ac055816681ab042c92880e50ec61d743d980ab01b6095406a97568217057c0b081c52dfe095207ccc23189a31541df8c4e80cb16acb90400b8f12144c37a817300ce014403286f5003a18d408c8349068203e4085810100164e0c02981a9256a030cbc1947c8293441c8ae8b5502910466028805300ce4ff40328165003a06a404780d1064a28a4122854b034e1d940a981b3287e1f641ca87fb04860e4406180ab05361cb40e58969023206bc0e39699224607240e681db0772357c67c82ff1b4d076e6bb8ce905fa35620e6cd9b1e3e35720e4c1c9078a0efc6b98ce10d6235d20e4c1c907a2360c67586b11b0907266b48cdf05fa35520e3c1c71bc236420e3c1c707a20f146c041c79ad60efc6b841a7835203449fe85130dea18d492a80e5034d06ce03281a9011e054ca1f805100a61d940d680d11452019c19282450206152c9fe8165003a030c05581c52f560724b7f8399048625a4222829b0e5a04640d781b32246071c6be81cd0d66348c67283c519e107366bf8df1078a36620e3c1c705fe07343578cef1a320f1467141cd9a4a33cc1e28ce6838f071c35786b519b1071e6ab8d5b078a35920d9d69903ba343435886af1a1d06be8ac910722ba13e43be826719a2398a0d3d47d2d6a1f7c0d3400b8e5e1cc4266800a82930bec731413f85d21d8a032c5130dea05cc032411981263a1c98a917a8127024c98a918f16aa4622049ce9b16aa3a5a032c01d0186014408c8341012600c4067836d05ca5bfc34a80648127023402881190682007422e809328be014c31a8037001628a40d782270e620524055943128fe244c4b48c6f004b30a40128c0f19220c1488340938a261bd431a84eb164e024c3978561027e0be43b1413580ce014c09a41198dea144c08c817382ba007403382e701850576221843f0ec504fe3ef92848233046427592e882330144029811900ce5bfc09ac0cf273204f4095813482330144029824700620804029815d027e04620aec12b027e0db200ec01d21b903d607a917481c7038c098d44308ea3a0ca558e8481c739a48bb8f092d4e45e206dd68d02b901be1ec8c3303c63082035c0db00d61ad4ba7406b99521ac464e402598ba30a41dd8c6c803b007405b8051056a40543c686350a261bd448981a902620eb4012806b0cd201bc0248067051215b4092941f04822a8cbb2929928c20cbc071817706fe1324c00971902cd049637a8031005a05dc26487272e4251ca037c05100d619a4012801d0a2602dc09883ad0352244c3c682b5202a0494144806e824b4a64b4c862718da31745058c2881c7281451a81e5149901be0ea83ad0352244c071807b2d32189c927806f1852604c5fd8d151e0d038e10496990ada189c63f8bd318a62fec07187d32e3d01ae01280b7003a014403581250512014415a878d2a361cc437a81f304861f8498b946110d6059e289875d09261842092c78d00a20ad43988aa3256e0a24121406b83aa06a448996990c4e2ac45fd4025803a014428980b702620eb40d48913056a40540298167004a06cc0928067051234dc03581af02320b7c0169358824b014415a85130f1a04c40128053202a2a8c6de945f06d61284092812b02e611ec11b837f1b2629b45348a390d6a362c0799180836707540d9402580a6009401880cf04fe09041a0836d05be4d620d9cd37035e5a643138a5c82cf01440298513016e04c400e81a912261e3415a901527c23d24398951b099a20840d98a29035e0db40d681d52c3e049423d854b02ce4f4c1688613038e3a3499781cd11aa563c6fe41cda65e170c46a88e908ee563c00295ff1bed071e98a81c712ce4cbcad98f0c838f) (ReplayFast.packedGroup 6 0x5440b984e901d6610a0b9c4a72ffa43ac86e8125054e061c033818d118250e404b817302d20c347ee418d8ef6257cb0a4125a1ba43ac09280c30ef658544af88c100ee0a9c47284f90c32320c002974d007249e4003804b011a01840c7877b2c2a257c460807711ca13e430c8c83000a5d3401c8007031a3dda0c7cfab204a083c8a9418da0460fcc8a8412581864374875818730be129c025812504fa43a20c3c2a70ef613e493c4179800e39d20a9c4a700ce012c0a94175ab925d0c93f4173a872539c7b44171915a0934455416f831e5a34219416780ce150429e92ad006d05862628b0e822b4c7cb99811482bf06340af4153b086131424d933f263e05e40b0853d02a6584a0b0d1fb04d1057e920825c82a71edcc2a415185922bc20a4c5930306185cab240cb830e032a09dc4b302765b1c0a2926718ca127c26286bb2bed05160258b0f090a13149b9933e8277019c25992630d8e32fcafb4135824e08fc040413390d222aa098d37b00ce1f8c457820500ce499cc0082392d8d049606184a70096023408d851501ca5ff208cc2a704e2485208bd2672c25044e33c81ee82171dec1508649006903f616c859e81f30a4c8a040f5800e468a075c4e90966012cafb8651144a4d5202dc2a70ede1ba416c8509135225ac917868d240652c4b2a874f04a6575402d842f27c90396b18838480cb52c446a806481c700f415397112be9036e00591e281af13bc01e95a724a60a6c0b287312d660f9206ac0bb1d29034e00590ce819f214c85b40cd801644ca063c00b21e103160058f2e815f00ec18940ad828a0eb4047835c81570bd4057409382d262ba03fc4fb1ba501ee3bb985080c714440314079810e31ea03ac5b300fd01be0cf807480d71bfc066406986ea0ec2032c08707c501464e2962e809f129c937403183520f0a010c25501fa045a005c27b0526008400580510382600c16080c2804301440df800b80a2002c13080510042002c15f982480430144334851300161bd426684c90e421c9c010803112d221ac132804f0ff601e438084591a3a01c40b3947f25a1013e010803100a2002c26684c90e421c9c43582bf0dea0d941b0833d08ae01e41cb807102ce036c027403180421c9c39080510cd200c43fd933080c71614aed403180a2002c010872709e619a49fe82bf0c6a0d8c1b09657067a115c2088419006209140c8974480631064208856d1ea20694c6795ef24f9008631380510cd201943fd86f50a261c840348701088a012439384f30992133431b93fd114600844328031040208bcb0d836d0b0615242a5856d026a018c0b281ad18de0774098917722f226049ee406580ca01a631380510cd201a43fd87270e4222b2034c62700a201bc0058727057e0cf4208828d06c20d8c1b2872109e64ff445480c710320ed4b0e933d00d6030c93f875b02765a64034807a80df189c00580510e4202dc62d828d057e0cbc17a8727067a10640b2841106de0d841b1836509e618dc9fe83b704121bfc39d88a9018e20643ad83b5267a01ac037807b2d32038c04981f117da2f6c3e785bb1a25024e5f281e7198101ee6d18ccd03ca2faa037c0692d321e0407189bf132e344403781e903e22f52037cbe703ce330a035c63702a24602034c06900d61aac65a81e517ad01ae5f481e5199501a667b86ab1b41019622b800a809f58740e940258aee52d2010c86510da586ca2f803701ae1514165401d8c325c1a005c00b00a213cc045943f0582008402884f301160b04012959d0a26019ca1f8379003a586c11780ab0a8601ec4574025858213cc0ba400b8f12002a00ec067009200dc140943e8017009400e86f50a261c049bf806500a2002c334929900ce012433586370c6a329c0d582f108ba030c035828d07220904040804f00d20eb4092862703ae49fc03788810eba124c5fc8153237a474c747917f225a1df409c406f8356329c03788a30eb64c140a8914c80d3014406186690c6a0464b468d6d01b60782012c78900a20074032800b004a0124334834f06ca08bc0dd80c3035601e4393811900d100963c4851300ce0144024800b0cd2007437a80c3011a0354012962d115e01c492780510c6a01e4393883503fa586a012c07d00a20074061808d00ca06ac653800b0cd218d437a80930e521c9c07c926b067e0f0c31391592d320092049c0650016013c03e86f5003a030c06a80510356329c02486690c6a01e43fd836500d65acc12080db275a009410b81252d324562035c0490cd218d4116872b00d601a2038c06700920204457822902665bfa032c06500a2007403887890a260d0437a870108b901c63c480650a26019c028800b0cd219ac31b801d0c6a1bd4380937f00e2059422e81a901860d8c9a88391064a0344035968d01b603ac11687271146152c4358093043203d2038c0491b1901963c480510016019c03886f50a260124117810f0216019441a961b01a6020c01b4065868208f437a95312d6613341bf80d3019e586c032881f263e21cc16540718f1201c2055c067009219a433580d3022614fcb58839d093600b403e824080e3014405595df00e205942898067001619a4335801d0c6a1bd40d480c3064a01ac06a82450e4e152cb5892550a02039410b8092815701c403380510092002c116810f035101c63c4800b003a))) (q (ReplayFast.packedGroup 6 0x4cfc9158021053619ec374876d09f60a3c9a3960f12ca26e43a782d112be4afc9b882c9094e019c24d85810b0a1bfc025808f064a00dc07d96130c6e1afc315840526862a641c69777303103ee14d86ff0a9657ac09a82351532116407d402189f61ba43b68511267e19ec14793472c1e25944dc874d12be4afcac584a730fe18dcb09854b26b61334414882110ae4dc416480670936161402596950042390491580371c3e0c94a4f813508b227bc19380fb882203ec20c4021894e4d6c266961300ce144424d8581267e0a3c0258289004200dc92e81f31c810b2614797f302ab1bfc28e80b702aa045e08b800482ab04b40aa84fb0591055605b812d05be42a43b686e9094e5ff433d80b70162019c30d960f12ca25744dc874f05a259a428c81ad05c205543a88fe485c35b4c71042df825a0b2605b9132825b04b417a851d01860b2417a86ff0a3a0b760028209894e545c2ba80670a3a1ea410486b92686499c24f4117894e5ff408d80670a3a1ea4ba48116859f499c9a141178d72045c9a1412d81620b243bd812d1d3e5abc165c2a702eb186c165412d894e02c41648175054e129c16480b10a3a0bd40ba877b0dfe04b48798619190a001482a985f0f5105d672497fd0cf61dec30d956f12ca25744dc897d1ca21ba43a781751c950b269a982c8859742f4b2c42c9851e144499f867b0ef6019c16482a71c923944b2486e912ca26e407e874f1bf20b44b348519035a5b4c70f42c9851e1dec17a851d02b60b24061415b82b64d1a164c5e90ef655bc4af896511824dc44dc82c929ce025c0968f7d22ca556cb118ff085930a3c288933f0cf6019c2538e491ca21ba4c3f874f0c6e0b44b0985190567152cb4a8e1e851f129c03385110936160499f808b0aea545c3f186bf0ade4d0c08180f7296e4bf2109c0550206120203cc96512ba26e4465807884070a94159419b857a0a3c0cd83430406084c12142bbaffa039c9268518856760a40c288e2853b053c874428d8b5a0d720bac2d102e90a2ea88964f3001017616c807b010e1dd400384fb08c2570c18c96d52eda2594000805d1372524ca37868d0c8a18e4343853727790796ae581b103c9014e2d3808f0326034402994a31452590492d96d906d90a1e01e95c318e201fa0f1c03d03c50a1670a85551d190a0600591a8818f14740634207840e03ca13fc4fd221109e6a789242846b186c11a426f85565da20e1c1c301e5033628e80cc84d348cc7c4426589f613e48a04261a1ee002c87c425f8ee2475212ec3dd044109663b8910084ab13b40cb82d684a73d043b88f3c849b42743b8908c849338143b88e08848f18648ee4245a6f6580a11fc51d0ed2001211bc8cb046d08963818224846f06e411b822483d706c40f54085810a1db427d97e7001259ca11eca6d147a291452483230b1a293211bc7492b1d08be96b822e815b0ebc40d80ac846b583c9d997a284633e040098ff4845f13e430a93ce83e70f2c26586530cca0a2c252860f098a0ac4bdd83a103e619e424d87e7119108b628e8229801643ba113c6e90b2e13ecb0797e712be2574233846526e24d942e39271104e208c3d842258b26619210fc6e90eda4cea087d631021d07461a182bf2d1e06440e88d011a365a341d4884f082d058e1a1819b0222058a0e8c34303a104ae1a18d372f1a528caef812b06d90866bae86730432026c5fe42198ce65d7465d42178f1e0012107c511095a58b4033830c820f129c033933f093e041c0b042098d861b3499f84c525d106be99d84c102bd016e02d81ae838b13e40e2420797965492102c0fd23090806153825e83fb042c83f41f1800e45c20f3c2a700b602520f2d21d2961078e151807e80b7231c02d88be83c30a8c6ff8096823f047c46641b7836e44ba0eec0071e2d076e3ba877d1e7d075e07e90f081cf126cb1880e6839b01240d340e38ef218fc07141cb800e46820e4c4eb009650dc2538b0f25d2019c333856f0a7a059c26a849a838f0dac13741c589fa3cea06bc8c1128a035a0e1d55f2a490706a6a809682df022c0b740b58a0e185c2c995fd016a25fc3749864816b06e42c995fd030a25fc4c388cb12fa619447994592c6e029c2fc86ed03ee0174aa4842d0891000e0c1861909f249e4b3980b50e0e000a002c005214d06fe149913283771354315933e8367001c88c417389f205ca0c3d137052644ea02dd3331372232c02d4005830e00120d7c2a729cd061e0c390ee831b18640c64187830e009c77241abaa6a3b4a0c3d0eb004e43743bd800709f25854c13895d0002232c99090ed21a60a4c0c3419f85263cba0b5c5070b3605ac0cf41a78522304a0cfc14b2dc1063e374823482631de4098418d8386608a002c005218905cec4a9320824b22b421b88a280f3049403c4005800a43ba0a6c14d2129001686e800502a1054e22581f882630a9412c4005800a43ac86e80b102e604c414984f90c3255bc4ae88cb030d04c62768b0f0aba524404580b102a613e430c956f12ba232c09881879dca62ac8784131961e4ba4253813082e7129c86e877b21d618643138db082a3001c869400380060024b3a41258d1a17cca5840059c8e43743bd90eb09f20a9c003812502a21864b0a9279190a320c4af9081000a00e4472974d1ec6523c7eb4151818643743bd82a7024a) (q (ReplayFast.packedGroup 6 0xc28e802501660984a1b90f30372006c12f9614803755440bd818102d23df485c801b1fe10096008800321ed00561fa80118042000c0088015016e0094c44854b1dde5a9c87f40258306019c2538f4123ea5a9c2a58b0f098a009424d401badfa262200ac011016e00840e28015286e013cc4484eb27fa152c00d80310ee2423479c92b302920aa478340318306053c133803b1db1006ec44854b286e5a9c00d877121f5006ec44854b2d4e4ff40a7803b20ad005600880b70042000c00a8eed0306186c05b81c50176019c253851d0036518409b80310ee247c411b81b92fa500c6b24895d046e43f200dc01b0ee209348f8803b013a262a00ac021094e019c14a934301f6617c025851d002a0a5c09e86270276041c348836d0d72198432889a5024a05c4099832f04464ebc9228855081a5efa00dd649029e257401d82372131005600180b700420714008985f002a1da42538067052a4d0c025851d0c4e04ec3718691012600c426a801a812703ec33091fb0ade0584632403180ce126c2c189a527de050200dc7692456048cbe2838c802b186c0a7803b0299004605d8e95004202ec30d80b7038a000c2538011286e6224275854b26b6195400a8e030492099c0bf816d030a37d46fb83551bf5005625384eb26b61954c44854b286e07249d780152a32257411b8e8e802b3a6c2c9898b26e24c0c0c288eb2dfa3992008c0b7094e019c74e8e07046e06e4476895d2c2e546400d8ea10022005414a8aed26d64d0c2bb8e2d026e03ec63281f511a213140c28e1b161e10ec8b04021a1e200841fa84a700ce144424d85810b0a4cfc05b8003049e43dc02784eb0392263c179935b04661afc925934306ce084c0e98f272ce23fc2010c02100064ff48774021804213ec25380670a22126c2c08585267e02dc17a80030306186c04987690ee2032435f9343026e00c4b18908d2496493401d836306ce54240a088bf118a037419288cb243623c40fd8445065e0a6c06a988909d601cc15c812702065984056823c81ab094c88490428063129c0338511267e13ec01080930ee2032435f93430936160432e8661248a1aec288933f0d221da425380670936161405d80b7000600c2064c0930ed2000c253935b09d64784253935b099a584c033851109364cfc14a86e52686527c91580f68127186c0c184a700ce144424d8585267e02dc00185252f6249e40a7895f12ce0a6c01d937111e6024c35f9343026e07ec22280c92c62492c9268363065e050419287a101a9032632e80c9041e035676d8dbf1fc1024e28884a700ce012c9ad961309d6152c7b696951fc2083c087408586c60e32010c0bb268e144400180210ee2393425380670a224cfc00180850d7e4d0c3b4849b0b02161405d80b70cba198434892450d7600c64d28867021222940a088391a86083c8b082cd15b200c2042c7710ed2144499f922b094e019c24d80bb016e4d6cb0984cd09d63a8414a8109268603dc504402189f614944af93711c9e013cc4482f30565000e0aa80210dfe1474001801f85ba030a001c00321f2000c05d802102aa129c033851d010a518409b80fb0c6e39243b686e921e61864b0a95f912be007c4608ee72656024c7be80131fe1021604280030042035482a8995055a479c30c80e481ab129c0338295268603ec31b97db20a902161fa800382aa0084042812d01aa617c87f8003220504b606a812d028a0ab484d908d00071ddc0014145830659640ba88bf118a1ddc91f91f3044a3cfa096c4a700ce0a549a181370c36060cbb59659118a23c40fa90ff03723bba042c155004207140a2812d043e1db40c180030c365ec4042915d0b2e3fcc0098f7e828b0084096876d000605d41569056825b055401081c50eda59244ae80bb1c9608dc6fc40e580ce129c025987f0c6e4d6c26284cd267e039424d40fb80ce129c9e24021804247640a2828f02aa1474061815501f60a6c096802105620da404b88c5247e05d43bb81f31e7e45b4113c4fd041907ce30d8155094e183c2a597a3044d051614781550a3a030c09680212ed60a3c0aa9659117e232c90d81750eee08d40a2904504fe3cfa0a2c155004204b4bb5965902ea1da446288f10c36060c288933f2456129c033849b0b02161437f8295268604dc0fd844503e6536c11d8145091e03da11dc6e50c6e491438b8875104222920f9c4a700ce0a549a185110936161414781f2846b1ddc3b486ff23c6144499f922b00ce0c94253849b0b0a0a549a181f382120502096c28f00423a52084c2950a224cfc3458691094e019c24d85810b0a0d8447087f904761b9416692452682219c4f7402183e600840aa812d2152042414d82ad01f64152084c12d02aa00840f990a9051e0424b07895f118254a404b90550302089e07d82b1216d07ce010828f1c9104263b684fb02b500863b68021059213ec0338511267e05540c1861b2f62053c93c808500760a6c2cb80fb00eb48ac7e783251eb500860aa82c900420a6c03a80fb894e019c288849b0b0a4cfc147804b0a3a0a24a3080890c561994b18869904820d8c0a0810904b613345874089894e019c288849b0b02012cb0982570486042433c407589f61ba43b68511267e19ec14793472c1e25944dc874d0e9e10b407d960f12be4dc403a8e1f011209cc11340fb8a22) (ReplayFast.packedGroup 6 0x597c03840118006144c99f86930526129c28e80050016012c10884ed01850016001822d000a004405b800300260a4c7754013816e0774002c15100ce129c00188af005a0a24b6381290aee144c14980050562004c008803f0096060c30d8015296a08c47fa90fb01ba16040a08245067a0e3c41c822a805b0044001802d00630a4c876402d802600fc28e80030016001c86d96591182257c56a401380220014001801305120ac401882932d8e00b487a40318026001c00890d9144a4352009c00700221474001800b02a20a4c87a802121b1004605b8ee5007e0044002803109fa1ddc6df97b11ef6004c7f74031816e0544033803f0122129c28e80030022518400282b121d200b603384a7115e04a4289933f0d2613a4a489345161e0504631802d2cad004600884fd0eee00fc93c801109fa000c0a880670a264cfc3bb803f055a36fcbd8807480230544001851d00161a84010803f0eee13f4048905500760ab40ad8c88800b00fc05b851d0006002c00282930022013cad6803500623c1a027c011007e02dc3bb80352eb205d201ac011007e13f410690b68023001403384a7000602dc28e803f01220044a3090e900ce129c45781290a264cfc34984e9292213748d99345161e05040f78c6324ce0d8497b86fd10e202b430685d5103d004600182930a3a002c01090e8800b00fc05b8005000e004478097590063186c10684bb02bd00460038005216a089c01f40058396001c05b8f17007e001c0028a25234a0044460895f2ec10046003807722a10016274803f000e024428e80030016012c8cf82cd009e01ac8d9932d090218dc01a80310a96158c2ae809500c6231414a865111e21efc91b800522a220dc0c0801080d7001c25991a4809f13f43bb804e80c700c48aa908d01963eb2027c0072d4633440c0906c802b13f42cb816d2fd206c40a58014807f02ec7234003a1e2001c0014035a8420d4c2b195b8800b18648d14003800a000c8694031807603ba001d437000613a4025851d094e019ca488b0f25d24ff401a95050aba1954c08883b0062030c01f801f2d8e1afc24f81c7020d00c69748655161e50dc00f96c706560c7c39a401f894e012c018801f141204a41b18699020d007e033849f0936492c26a8084800b007c00290d2804b082c82f82a520d9001628e800309d2012c253806729222c3c974855d004a28949bd87a9006a030c002803f811613a4288837904aa039a01ac08d0a2a0aecb6d4025800613a4587851d004200d40618025094e019ca48804b026a013c8b082c7186e176c2eb803f047e091c1048d4f1af20f6c6ef404f800613a458792e90a3a008401a80c30aba194441f82dd007f022c26e949100ce129c274804b0a224cfc24d835d2456137c12a9800806b13a497484dd2922019c253804b011a145408d97fd01d60d742c2922b0d7e1a4426f96c7300205047098518804b000c27492e90c6e0084012803f01623b943b690a72b2e00d201fc7d103420a6c6048c80804b13a49748b0f0aba129c033851d248a18dc26e94910096030c046851502365ff4075835d245601ac40a84df30fe60043098d34803f434c00184e9161e4ba431b855d0ac6129c03380bb2922147405b84fb0096007c010828928c219649bd8031004a5d94120829b064e0c8c02780631f32025c460895f04b2149401f824680c7485c0bd81811f29013e027987f1d25013ebe7803f906e25b2012c2b1004900c6b1894dd2559009601284d50a22499c956965707190096033849b2c62595c504402189d24ba4c2181bb278d007e00f876d21dd004600880d90bae307a00fc003144a007c87784e925d218dcbed9052803f0a54b638003144a02ec26e9491016e3a4c00f86132f9e018c0a087a50211007e14a96c7026e13a458794910096129c0338a25026a4ba42ae92450c6e152c374987f2c1e257c95f88d70e22208414d8021003e2a641558e2e8043383c7178e1f007e2eaa00fc1990756105a00dc77b0595000e0018150802b07d402c841c8023111422a845b04c5000e02584a7002a007ca1b96db0a3a006c0018261002a006c00890f3031a3b9a008c0112256006e00a84a70096007ca1b96db094e13ac9ad86670caa62242a593fd286e004400a804b0a3a030c00d8025006205b4010403180622d548a04031838a076c3be85c523e500960e294370c36012c292895f12ca4dc499996950042099c8a0909b23e6410413886ad2c9a4572010c16502fe0614bef901102de3e6a00dd4370022006c3ba87712159006e30d98890a9600540e280110a4a257c9b89695094e13ac9ad804b0a3a030c00d80210c6e4ff4012872325fa05941338031009a3fca018d0ab1fe61ab47bf895f11ea235c8ae812f20ad00961768d63004a05940c297df220e0b6476f40258b963244410809b2979008600a97e2803f0054008851d022e0054008851d003d006e25395170aea019c99f849b0d7e0b3a00ac0030036475c001801b23ca000c008828f0036005427d84a70a224cfc0109631004a5ec493c829b037a34ec7c198150d7e4dda012c77128a1008627d804b004a199414881a701120a6c010402589f606f4010d2790eea44c200ac0150037129c03385110936160414780110a3a13ac0e4898f018602341194015851e000c7274011802a004405b8021038a)))) (q (q (ReplayFast.packedGroup 6 0x23ccac78031006a006c02780638c925afc110821d297e130417e82d500d207e2027d0732dc25bbc7f181df1edd00d683491070c9202a4110871907ba0f440fb4031802a00fc11f84fd005a1864292895f257e004472380130dd20634883826f2091009600a8011007e08fc01684fd0a3a18642928007004a00c410b91af22ae009c890403192ba001c27e8079046e446a012c51d007e00b40dc8015047e13f430c852512ce23cc4af88f5257e609c000800f000e00447238013008a009401882172106455c89086492722097438c4031800e186427e807930fe192482f4013800602fc00984fd0c32149404f8003052606e44ae88cb1936563a00bc5a700e1004e27e809f008a022c00186190372004c2928007002e259c885804f11e65bc4b77939120263e740b285a701e2593a016c015007e004401a8031052600b2018c01501e900b68ef912d0216422a010c1910255004600a802b1c8e02ec11f80210a3a5fd400890ed0c7e05ccb0a895f128a567c23a80410a9600b40188edf1d4e0af40b14031ac2a257c9b881732bfa3b9a016c1732a7600b476f863f2c2a257c278894508ea152c4b388f302e6186427c82a52de20bdc41096d11d7500b60b98ef2804343ec28e97f50176004411f8ee90c7e13f4bbe9357005a00044af895d128a232c23a94ff0a960084018915d057a058c7bf403189fa00b44af92bf26e218fc018982921e500c689a801d0809008631f802d12be251423a854b26ae13c4a9d915d00420a9417b88212da23fca010cf8d03be4002008c51d2fea018c7758063211a02ec11f80212c2a257c4a294bf12ba25f4465861909f2001c2308087037258dcac780310b2608dcb3a80110a9a17e4376857d12f227f4aa4403180c643d4031908d0a3a02ecbfa823f004258544af8945297e152c95f975d008a16cc278820b0e322084b6881d51e5658544af8945297e5d7495f87190f9a57e4260861930fe25744be88cb11ea010c27c81b9304e00c4ac785f9001e10b411083dd2b25018e01084f9017608fc28e97f50c3205cc9628eca804343ecbae80bb047e1474bfa800300c60084035810d2a6a3b62035c61b09fa4b1482b40638a3a5fd477484fd2efa4d5c016800100863dac4ae81df1196037a018c00303720862010cf310042424a002c031000900d6001917e8063000c23740278c361dec10140178c3606144718472802b00fc28e8015002e00c4013803300d605440338511052612b424e867b1dca1dec27e964912ca26e40eb4033807e429a018c03100c6186c01997f3006a019c2888293095a127433d807700f7000c2364077800613f4ab7896513720812019c61b0006001c88580670a220a4c256849d222e19ecb078965137200ca00bc03f0056005c0358e470a3a009c03d90ed0c361dec993895f26e24afcb9189450c7e567c23a80011dca152c9198003311e2ebc0d68f7b2a1e01dc805407ba25e186c00187770c7e4c9c4af9371257e25142028475220e09a42a580778222066a035c01521d1018e0588004802f00fc01580150a3a000c031806b211a54d407684fd002d01ae3bb861b0286414a031c063211a54d489b40638eee5c9cb95814320c5013e00181f08063000c8be4017adda53f200ac51d002e0054723802b004e018c3e8953b053600c408e804f052601ac795404f800e06aa018c4f101160dcc3e8829b0dce13f4027803102a1018e28e802b004e018c772406b8ef6022c27883730dce490c55f932300822594b06861308a23aba031c02b011613c41b986e709fa018c0a882930bea013c876406389fa00ac04584f106e61b9c0d98293225e013c9ab829b2a223dc202ec0031e15005605d8014809f1ddc13c402d8eee148a015c0032189005605b8e01002e05e41498e9109fa005400281790eee18fc99093570a4600044af895d128a232c23a94ff0a96383c0298e1e802b005c0028179052638e400a87771d21005605b8e0109fa524c29180010082010c00a895c8043010ca564017807e008400b90f080370a841529072802f147400b8027214e01747724017800602c4785801b006a013c288800305b201dca9d801680371db4278808b0b4200ac3e881a1053602c401690a700d6019c288835d003658b424d867b0c621604031883f0bca152c0c78ed4803712b400d406b816201aa016c0070006326c027802d0a223c2c03bc76d09f6000c031867b2c5a12b49d88ddd0d4e432a015c51d0056009c0358511214e3b9416c807b04961db43748045211a12b4b16867b00c6525414d82a52c9e3f4a038c1970bc501ae003806b00e2092c7694071800e07f2035c0070496417a015c003005600d428880b1095a58b433d804f01563c2c031c76d09f60b6407e89bb1372243c46a8965061e52c40f4956e809f000c8864035800e00b6001916e805700ac058800301563c2c16c876d09f6000c5d093b11bba5db44b286a7266624cc8a6402b8006441c82e97b92225008601f802b0009006ebae93b0802b232c05194ff0429004e0018007229100167358003800a14741148002802308bcb0b4005802a004400d8005214d00460a880030a3a0044005801321d10056b5e80108027129c149804b04fa0082008c1510022147400280030186144c99f869300ce129c45782930096022c27685752a2e07bc0b383eb24ce) (q (ReplayFast.packedGroup 6 0x429a001c15121d600140128515000212b4bfe868b011a57242c0837b0b0a1a4405b802d0122000c0008291000a1e643fb98168007001427780010f32211c310821b2fa2038416b40018006006c00180130002001c007851d000a002c05b91330efa04e487c400f8002003c001851d000a002c00980b7000e00f400a8049002e0074b6d807d00221df4b068a03284e5a0c4af86370a96230492995a702ca0c1c29a8f84802f00140098b85000d005605b803d0a3a00140058015003a005c321942f04ca56aa00acb850009004e00180010a3a001400580b11d29003e0018014800314740018001018a0012003c013000713ec0028003001e0bd43ba802b005a00f4003814f2b8601fc4af88c12b964cac37082fb1efa07447f8400789f6003c3ba802b005a001c01e8091000a078c14395c328de214c4af854b11824544ae5932b18063f9c0298f72805b5af4012c0011dc9003e27d800f004a00cc016803d036900b601680b1006100ce012800f09f6000428e8005001600cc018803d1a6606dca9294eb12be0a6cbd989368067003c00084be8063003c72a402d801e0004779402580064434007c001000602dc05d8025001e388c3b8803f02723b9a012c005017602dc000800f004a0ad470082070386214c0c08f02804b02ec00080031c465844201400f816e0174000c51d000a002c878800f00020a44002865f009200b4a2082c1048605440d38389020253140a0962902523192000c02b000200b4876952512ba232c01894b10362001400782c1004a01347f74025a1d20a0c7bd4001a1da00ac0128007001e012427e809f0a3a001400587712a4a25944ae89b9119600b404582c12a22593c176803105b20c64a588059000206c49f88feb0c6e504c26986e701ce1d3c03e86a50d4e090c0a38cda80630094853402d884a009601f802b013e00940794027ac620c92012c025007e00ac01e800f0512027c9f8978b038618dc0bd81812ef23df2012c02b007e001400782b5013e070c1038181019d006e28e80db0009003e00d8025001e1dd48534025804a003c3b8809f01e600aa012c00f0eea00ca00ec51d000a002c24b400f801e006a00ac0070a3a0a040024011819a0012007c01509fa0074012800f007a053c01380112255009e01284fd001e00f40a7801d2111003e012801d002a13f4001800f007600440a7910e804b007400a84fd000a414c85382d91c8e01148748dbf2c92259499996531fde1ab485b401d802a007482990a7002302bca1c829f118e22fc99988cb0021007600e8025031a43aa012c015214d0076829802b000a13bc2d0801d1c8e022c022815100ce14442568c6506ba12742c094252456213401b828b01360b5a00ed61121d9006e0638004802f1474002800b2121005601584fd002a005c021829d007d005e00a979309fa00ac01e814f21110056015803f09fa00143d08847002a149406b895e802b00143d0819c8027000c28e80d3000b43bc015851d2fea0014772401185b252c40f4830e800b001404f80910a3a030c00281cf0055003e0019074800b391c2468011001e00fc00a823f1c8e0014009801702a20a4c8784017831a03d42568067031a13f487980271b7e59248ae8ff312ca60844dc84c529c203f2009c005001e005401f823f1c8e0114008953b0026005c30c81b92c2a259c479801b0526069c85f813702a5006e30c81b9000e027c85a96ef02d63ddc0ef8fea802f001c86b829321fd004e723800f2a76001427e8015007e08fc16c818d22ba0a9422589332cb6243499981b1257e2594ac5956f1042184c7f984f1002d001627e800f002a00fc11f8e4700221a840038005004a0074292895f12ba4dc400d802d00260a4c2568187167602d4b6284c5220e310c7c9401b89fa0074292895d003642aa012c007007e004401281bf007e428a016c0f92239009601f8e47001e54ec883800508c2021c04f8015047e0114008912d0c3206e4b0a97e712ce166c4798013034e04dc7f281f503be05f47b84013807e06ca007c015007e08fc28e8e470022003c009807b2fea0094b0a895f257e00b40cf80150022391c01f823f001e004c03d851d000e5fd4012961512be4afc01682171e3100b628e97f50059004e007803f0a3a391c2958012805b4b4c76a40258a3a0054723800f00f65fd47744013800613d2007c015007e08fc008802d002618640dc98272c2a001c007800112be25744b392bf11ea2514465897d11e6563c018818d004a00d41508062806b001c01a4025805a004401f8015047e06e4b0a895d1196563c003809f004900c6b0a895d000e00c400dc2372151004e009802d013e005401f823f1c8e00443e8829b000e18640dc98272c2a003c000895f12ba259c95f88f5128a232c4be88f32b1e006c012803100c600d682d8293209d00c68588293214500960018c9b0526430200dc1b92b1e186404f80030e760634c3f970b1935004e01684fd002a00fc11f8e470022004c0128489052600c430c81b9304e1494007800112be25744b392bf11ea2514465897d11e6563c02780350036018c84b802720e5013e27e86190a4a257c95f895d0dd2063411b910704de418a018c011004a0a4c24480151c8e00fc11f802d002613f404f86190372609c292800f0002257c4ae8967257e23d44a288cb12fa) (ReplayFast.packedGroup 6 0x3fbcc4190ea8017030404540018002005c00590d2803f51547f7400bacf601aa000c00b005a43bc86980170006002c862800d00a616b4068803d005e00041538c9300ae231c0d689352c662fdc1cd816521d2024c85b4001801a16b401e802f00be140c01690b703020abc00f9453118e22fc0d689351196253cb1980a50736025441483e103d2322c0d780010bcd00be02f85032f1a06b44ed94528017010400b8003013e002c558807329762334460802f2d16494c019402f813e2ac4a5d88cd11820034017918322fe405c0b48275024100beae592532b4e40cc0c0829b005601bc805400b8082005c001850f001a014c005916f234e468c8d0802b0069002e0018033007a00bc015800a8067460c8bf917d0076139c019402f80be140c8ee802f23ad010604f80411562005c0358073812e45ba035d4bb119a230486295cb1fdd0106006800300a6005c02082a700d6015c0dc90ea80d7000c287916f234646843c9803480af0704a5d8183119a16d48be4041801a000c02980170a1e43a4020916f234644643cb80348083140c02f90c521d600f4017403588c200d201dc02b230500ce30b803a8017002c28786f5006500ee0c1805f0a06118c04381b90b26516408f81c0806b5f544be88cb183a1b9c02b400da18a0034020803480672a9c128829b128609ac0194035806a003401d80731f6a3ecc30b81b90b2601acaac4073807600f401a800d0016139c28786f500fe3d3ca2a8098807700d4006803b1c2900d60068035008300b404f8012806b00340208073001600ac28780890122139c37a932b02f622fc462923f006a474c8d1855526ba114c31b8613032900d64be88cb0016139c287802b0dea00d402b84532341022605e8e8f1d1a39d4255808880e701040398099801a002c273850f0dea01fc03d8097a346620c8114073801a00ec03d8e7480830034020807300be20cca0191d280e7017c00580bd1d1e0a14a4c8e8c8083017c28180410016139c28786f5013e01fc55880732d0a514a039c09f0016139c28786f500fe2ac4a5d88cd11ca00ec1618e8e806b232c309800b09ce143c37a81b929be01cc1688591006a0d7404792ab150d0256ab6912a801b43140068f7a80af141c0dc86170b263064a6f400d801a434c00b809521de05eca22809721da017c99588bf119612d402b409780be20cc8754095801a09ea049c44b10520f8202ac64326b9003686290ef1ef60a4c006975d002e000c0608079012e015464982a704024d7446385570aa24754991933311f2046407192d9026207fc3768e5280ab42249ae8f66801b4314877851300ce024c4b784ab0526005c04280950b66025c04c85851ef6324c46188d9117e232c01e80490aaa06243c9862313920154034800d2dfe52240744099a1d602247bd40979f1244bcc24817b0c7e4f6204ac4ab273a43a2049c017010a023604897f0811702f472a408996764f0a042c0c10005015602a9860809712c462b804b16b6326427181c90ac2272403e407f811e169c1ae406b80e622fa030c6f50016143c0158d6110e2263a00dc00b0a1e139c01586f50bf6180c1ae9287003500a600584e700561bd44b7962f0d262124983872f080e0afcb4995e12d3e19d2011c0470016139c01586f512de58bc255931f022a01849328693068e0d0c42487a30e5d0076005850f09ce00ac37a81c900e2030402592e50962315c64c87bb1ac200a4018853f111a21fc1ae801d058a0ed401181350825004e005850f0c46004c00595d30c4621ac03f884910821bd401584e710d6188c28784530182622c03587bd11561fec1b28aa3133d01fe005850f0dea00ac3ae84e70e5e22a445186bd07220b4a03ecc990962030413b896e80f7002c03cc4ab273901de27581d880eb169c047835d05b6062a01fc03f245501ce283802b119625f405385f905a2215c00d4071a5ca3264333856e804b1bd4005850f004a4b92035c50f05e232b43c9886b0c462724305860d0a8662dc9e0406990ee132c26484cd0a1e0e4c294815d319d018e0dc8b3b11da589a030c047027a5c14a1996b080bb61bc64c405989624e7202bc9c900ab132c3c9862310d6272c05086d680a7139428785a703260344a3c94a306e20eac31285a7011e157cc22404f85260142013c50b0956019c0134013896a54ba003c051000e004a008c04b12de0044002404d8306112c15181e12cb2231c462933311e20412022cc990ac212c4972805516b6142cb1781ed249a2c1c03940198a1a0a32002c4a309c657c4002848280272e5c00c801280871ba49fa403f8666074201dc0bd0015006e00d94ce803b0074a984037803a50fa01acb51001500ce5b8800a80634a74005402d803a0e0a015c78b0015009627580fe80332e5c02b84a3003257c471485810cda15ba00fc2af01310076273800a8037143c00540179c8e005605e80028027142c2518e2900ae0064af886590a7a16241b586992431004625784e525ca07b4b17861f0d726182000c0010f05003e00090e6800f58bc2729379161e4ba435f862b003e5b1a002d8530225000e86e80018a3a001400590f1005a00ac01e84fb000e1dd40a790e9005a00ac01e80032f5a1864012806109f600040028151095a5ff400387752c2a59cc642895f02f62304ad3829b0a0a01d2003c025016e))) (q (ReplayFast.packedGroup 5 0x74046402380461dcc13640299ece41d49bc908880470b640dc808d0a0e539400ec29f20a6004662b90c4800f3dec002c01d000603744b784ab000a001c005829300a262240e480310a7a187c03e40078006007428584ab000e484c0028003018243c482990a7249243b2003c01d0006037400389f500224312003d0f1000a001c01190ed00aa414a011c005000642248ea9249018244aa003c0dd00060074003802322f9001e0e480068047000c00e90f1000a25bc2bb850b095603740f59887005a008c8c091db005240c2016d0751fb6422c014c077000d008e002801d000603744ca9249004601448c1402381820724886400580920074001896f01ba008c00580590009008e878801d00060374014809102f6008c27380c12c5e12ac4b7850b0b0a00b40e682910f36202cc0b402d813e1cec176804900ce00b487280e70106429c16c8a41034a068c15f82b72bbe492a016c6f72f96480445980808053000c06090a700b643ba011d32b117e232c00180c1003f429cc5590ea803b000c0608023001a43bc005801f01ba0244a1b8029034a007400540298006002c28786f509c60374047835d0b5e01c200fc0030046143c27280290dea01fc8698039003d00a6011800d21dd008e87890a7265622fc465920321a5003e007800d0451006600690f0802f5fac901400d802e00348298085214e50e445f88cb0016000c27180910dfe06f402784b121a6017c0ab94591fde43ac0478019254e18b2006c00d0006002c64c854b0962138c00b90e92d4e27248754013a2565a9c896400d8016000c64c855d25ca18dc9bc9345010a2e5c271850f002e43b48538f7b27260a9c3bc817b00fe27a47f784c113c9002e8628001813e0004009802c8003002c048802f04520004006809f008e12ac149896f2c5e1a4c01482f50066139c01a802300760754558968b035228d49cc978f006d00ee01586f5263e01b40338293011e00dc2d7968d0b1247ec420836501021cbc11c8298806b00bc1148079000100ce000802f045225bc2bb84ab0016144c00691dd3106621c819805323ad00a6000802f045225bc2bb84ab0016144c01480c1225a620cc438ffd1b5244aa014c229018244c2005c02f0052002a016c02f21dd00a6114809f017a3a4c009c02d0025002e019802f001608a40008513001a12ac05e8e931d1e00c430980351d1a018c73080238052008a01ac07b0001002e017800b045100ce1498000805f000400184ab00da027c01982f5005e144c3c989c910d6132c034813e805f005c01e80332bea22fc00180010a260034875802f0956014c59d90e88067429c0e78016805f) (q (ReplayFast.packedGroup 4 0x43b4107801e801300140f282d9000e011c00484e708e200040058067095658bc2858fef004e0c9403a84a9007e43a4309804d216d002e00281e51fde434c00b842903060a6c49b90e90b4e0082004c005001211c400090f08013001485390ef007a079a002c00d001e0014004800d0016024425892e51932138c3f180110caa004c7dd8fb500561bd4018802502ee006c18a8f4f034a59c2009d2e5286e326425893790ac243c4009804b00c1004e287802b0dea4b9432a8c57286e01f4a4d886531150046008800b80164612008c01909c612c48f289c923b900368538091013e030c00690c5000a3dec16c873b008a315ca1b90532872492445f81592349003686292e50c6e26a48774009800a17a40468009221a3e2464c93790a96004a004c08d0bd2001404f8009003a0034005850f002212c49728c99286e315c01586f5006219542a596a7004a07540118fb31e9e17342eb9670804732649728561275e01f44328d66803b00148c28fbb19324de42a596a723b10046002918300ba0072004c08d002259b4c5588d313724ccc46692bf11820b640dc8507000a596400e876f135257d4ab589330d1a010c00487cb10b218a42cc8064803b3ee48c1937923ad0046002808d31562334460801d2cb2008c0168011005100b6138826c803b) (ReplayFast.packedGroup 1 0x301723b9400a8e470006030400190a7000a11c400090f1000e00140f2800920a60a7ca1c9249085222fc4658fef21a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40086 : (runProg 6 (evenMask 217) (s40086,get4 s40086 0) p40086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h68 h72 h80 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have good : Claims4 f s40086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z3110 57),Z7338,(R u1 Z3 1)⟩,⟨(R u65 Z859 65),Z3903,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1540,Z5070,Z1540,Z1540⟩,⟨Z2417,(R (R Z6894 u44 44) u108 108),Z2417,Z2417⟩⟩,⟨⟨(R u68 Z191 68),(R u128 Z3294 128),Z7533,(R u68 Z191 68)⟩,⟨(R u68 Z1018 68),Z4204,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1760,Z5159,Z1760,Z1760⟩,⟨Z2604,(R (R Z7009 u44 44) u108 108),Z2604,Z2604⟩⟩,⟨⟨Z497,Z3512,(R (R Z7627 u21 21) u85 85),Z497⟩,⟨Z1210,Z4372,Z1210,Z1210⟩,⟨(R u37 Z1970 37),(R Z5379 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2754,Z7119,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z685 16),Z3743,(R (R Z7750 u44 44) u108 108),(R u16 Z685 16)⟩,⟨(R u27 Z1403 27),Z4608,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2207,Z5656,Z2207,Z2207⟩,⟨(R Z2883 u64 64),(R (R Z7223 u21 21) u85 85),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3158,Z7360,(R u65 Z23 65)⟩,⟨Z908,Z4094,Z908,Z908⟩,⟨(R u27 Z1559 27),Z5090,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u128 Z2464 128),Z6920,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R Z321 u8 8),(R u128 Z3310 128),(R (R Z7568 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1108,Z4248,Z1108,Z1108⟩,⟨Z1817,Z5182,Z1817,Z1817⟩,⟨Z2647,Z7031,Z2647,Z2647⟩⟩,⟨⟨(R u27 Z531 27),Z3574,Z7658,(R u27 Z531 27)⟩,⟨Z1240,Z4436,Z1240,Z1240⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5412,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2791,Z7148,Z2791,Z2791⟩⟩,⟨⟨Z717,Z3789,(R (R Z7776 u44 44) u108 108),Z717⟩,⟨(R (R Z1469 u21 21) u25 25),Z4666,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u101 Z2304 101),Z5733,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u128 Z2900 128),Z7251,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3195 128),Z7390,(R u1 Z44 1)⟩,⟨Z930,Z4134,Z930,Z930⟩,⟨(R u91 Z1597 91),Z5109,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2554,(R (R Z6960 u21 21) u85 85),Z2554,Z2554⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3373,(R (R Z7588 u21 21) u85 85),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1140,Z4292,Z1140,Z1140⟩,⟨(R u37 Z1885 37),Z5264,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2679,Z7058,Z2679,Z2679⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3620,Z7680,(R (R Z614 u80 80) u108 108)⟩,⟨Z1347,Z4500,Z1347,Z1347⟩,⟨(R u121 Z2100 121),(R Z5469 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2811,Z7170,Z2811,Z2811⟩⟩,⟨⟨Z742,Z3828,(R (R Z7800 u44 44) u108 108),Z742⟩,⟨Z1505,Z4712,Z1505,Z1505⟩,⟨Z2348,(R Z5783 u36 36),Z2348,Z2348⟩,⟨Z2946,Z7280,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3236 u59 59) u64 64),(R (R Z7505 u44 44) u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z977 91),Z4166,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5134,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2581,(R (R Z6985 u44 44) u108 108),Z2581,Z2581⟩⟩,⟨⟨Z472,Z3437,(R (R Z7607 u21 21) u85 85),Z472⟩,⟨Z1183,(R Z4332 u36 36),Z1183,Z1183⟩,⟨(R u101 Z1904 101),Z5341,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2697,(R (R Z7097 u21 21) u85 85),Z2697,Z2697⟩⟩,⟨⟨Z669,Z3691,(R (R Z7715 u44 44) u108 108),Z669⟩,⟨(R u91 Z1379 91),Z4546,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2152,Z5556,Z2152,Z2152⟩,⟨Z2855,Z7205,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z780 16),Z3864,(R (R Z7827 u44 44) u108 108),(R u16 Z780 16)⟩,⟨Z1524,Z5003,Z1524,Z1524⟩,⟨Z2378,Z5853,Z2378,Z2378⟩,⟨(R u121 Z2979 121),Z7317,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3118 57),Z7343,(R u1 Z7 1)⟩,⟨Z883,Z4054,Z883,Z883⟩,⟨Z1544,Z5076,Z1544,Z1544⟩,⟨Z2430,Z6899,Z2430,Z2430⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u128 Z3298 128),(R (R Z7546 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1027 68),Z4212,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1765,Z5164,Z1765,Z1765⟩,⟨Z2621,Z7013,Z2621,Z2621⟩⟩,⟨⟨Z501,Z3540,Z7640,Z501⟩,⟨Z1219,(R Z4384 u36 36),Z1219,Z1219⟩,⟨(R u37 Z1974 37),Z5388,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2764,Z7129,Z2764,Z2764⟩⟩,⟨⟨Z689,Z3750,Z7755,Z689⟩,⟨(R u91 Z1423 91),Z4620,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5673,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u128 Z2887 128),(R (R Z7231 u44 44) u108 108),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3178,Z7371,(R u65 Z27 65)⟩,⟨Z913,Z4106,Z913,Z913⟩,⟨(R u27 Z1566 27),Z5095,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z6926,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z331 72),(R u128 Z3314 128),(R (R Z7572 u21 21) u85 85),(R u72 Z331 72)⟩,⟨Z1112,Z4256,Z1112,Z1112⟩,⟨Z1850,Z5187,Z1850,Z1850⟩,⟨Z2652,Z7042,Z2652,Z2652⟩⟩,⟨⟨(R u91 Z548 91),Z3589,Z7665,(R u91 Z548 91)⟩,⟨(R u72 Z1244 72),Z4448,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u72 Z2052 72),Z5431,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2797,(R (R Z7153 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R Z721 u80 80),Z3810,(R (R Z7780 u44 44) u108 108),(R Z721 u80 80)⟩,⟨Z1476,Z4676,Z1476,Z1476⟩,⟨(R u101 Z2313 101),(R Z5754 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2908,(R (R Z7258 u44 44) u108 108),Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3199 128),(R (R Z7489 u21 21) u85 85),(R u68 (R u65 Z64 65) 68)⟩,⟨Z934,Z4142,Z934,Z934⟩,⟨(R u16 Z1618 16),Z5113,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2560,(R (R Z6965 u21 21) u85 85),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z415 1),Z3380,(R (R Z7592 u21 21) u85 85),(R u1 Z415 1)⟩,⟨(R Z1144 u85 85),Z4304,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1891 101),Z5283,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2683,Z7064,Z2683,Z2683⟩⟩,⟨⟨Z634,Z3637,Z7688,Z634⟩,⟨Z1353,Z4512,Z1353,Z1353⟩,⟨Z2112,Z5478,Z2112,Z2112⟩,⟨Z2821,Z7177,Z2821,Z2821⟩⟩,⟨⟨Z764,Z3835,Z7808,Z764⟩,⟨Z1509,Z4728,Z1509,Z1509⟩,⟨(R Z2354 u38 38),Z5805,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2950 57),Z7287,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3241 128),Z7510,(R u65 Z127 65)⟩,⟨Z985,Z4174,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5138 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,Z6993,Z2585,Z2585⟩⟩,⟨⟨Z481,Z3449,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z481⟩,⟨(R Z1195 u85 85),Z4342,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1936 101),Z5350,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2703 37),(R (R Z7102 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u16 Z673 16),Z3707,Z7720,(R u16 Z673 16)⟩,⟨(R u91 Z1388 91),(R Z4560 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2163,Z5587,Z2163,Z2163⟩,⟨Z2859,Z7209,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z787 16),Z3874,Z7835,(R u16 Z787 16)⟩,⟨Z1528,Z5037,Z1528,Z1528⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨Z2998,(R (R Z7322 u21 21) u85 85),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3137 121),Z7351,(R u1 Z11 1)⟩,⟨Z896,Z4064,Z896,Z896⟩,⟨Z1548,Z5082,Z1548,Z1548⟩,⟨Z2434,Z6906,Z2434,Z2434⟩⟩,⟨⟨Z247,(R u128 Z3302 128),(R (R Z7550 u44 44) u108 108),Z247⟩,⟨(R u68 Z1031 68),Z4226,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1791,Z5174,Z1791,Z1791⟩,⟨Z2630,(R (R Z7018 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨Z508,Z3551,Z7647,Z508⟩,⟨(R Z1227 u8 8),Z4400,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1995 101),Z5401,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2774 u38 38),Z7133,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z703,Z3760,Z7760,Z703⟩,⟨(R u91 Z1427 91),Z4640,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z5691,Z2276,Z2276⟩,⟨Z2892,Z7235,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3182 u64 64),(R (R Z7379 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z920,Z4114,Z920,Z920⟩,⟨(R u91 Z1580 91),Z5099,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z6948,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3319,(R (R Z7576 u21 21) u85 85),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1132,Z4270,Z1132,Z1132⟩,⟨(R u68 Z1857 68),Z5191,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z7047,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z557 91),Z3599,(R (R Z7670 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1307,Z4468,Z1307,Z1307⟩,⟨(R u72 Z2057 72),Z5443,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2801,Z7158,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z726 16),Z3816,Z7787,(R u16 Z726 16)⟩,⟨(R Z1496 u89 89),Z4684,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2322 101),(R Z5770 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7266,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3203,(R (R Z7493 u21 21) u85 85),(R u65 Z68 65)⟩,⟨(R u27 Z944 27),(R Z4150 u36 36),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1634,(R Z5117 u36 36),Z1634,Z1634⟩,⟨Z2570,(R (R Z6969 u21 21) u85 85),Z2570,Z2570⟩⟩,⟨⟨(R u65 Z437 65),Z3386,(R (R Z7597 u21 21) u85 85),(R u65 Z437 65)⟩,⟨Z1148,Z4314,Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z5308,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2688,Z7085,Z2688,Z2688⟩⟩,⟨⟨Z647,Z3644,(R (R Z7698 u44 44) u108 108),Z647⟩,⟨(R Z1357 u89 89),Z4526,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2126,Z5492,Z2126,Z2126⟩,⟨Z2830,Z7182,Z2830,Z2830⟩⟩,⟨⟨Z770,Z3841,Z7813,Z770⟩,⟨Z1513,Z4910,Z1513,Z1513⟩,⟨Z2362,Z5812,Z2362,Z2362⟩,⟨(R u57 Z2954 57),Z7308,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3251,Z7516,(R u68 Z175 68)⟩,⟨Z1002,Z4182,Z1002,Z1002⟩,⟨Z1712,(R Z5148 u36 36),Z1712,Z1712⟩,⟨Z2589,Z6997,Z2589,Z2589⟩⟩,⟨⟨Z485,Z3472,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z485⟩,⟨Z1199,Z4354,Z1199,Z1199⟩,⟨(R u101 Z1940 101),Z5359,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),Z7108,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z677,Z3716,Z7735,Z677⟩,⟨(R u27 Z1395 27),(R Z4574 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2167 u108 108),Z5601,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2865,(R (R Z7215 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z796 16),Z3879,Z7843,(R u16 Z796 16)⟩,⟨Z1532,Z5059,Z1532,Z1532⟩,⟨Z2392,Z5869,Z2392,Z2392⟩,⟨(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z7326 u21 21) u85 85),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R (R Z3075 u44 44) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3144 121),Z7356,(R u65 Z19 65)⟩,⟨Z904,Z4078,Z904,Z904⟩,⟨Z1552,Z5086,Z1552,Z1552⟩,⟨(R u16 Z2444 16),Z6913,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R Z272 u38 38),(R u128 Z3306 128),Z7558,(R Z272 u38 38)⟩,⟨Z1037,Z4238,Z1037,Z1037⟩,⟨Z1812,Z5178,Z1812,Z1812⟩,⟨(R Z2642 u123 123),Z7024,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z512,Z3568,(R (R Z7653 u44 44) u108 108),Z512⟩,⟨(R u72 Z1233 72),Z4416,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1999 101),Z5406,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2779 u38 38),Z7143,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z707,Z3780,Z7766,Z707⟩,⟨Z1446,Z4652,Z1446,Z1446⟩,⟨(R u37 Z2287 37),Z5702,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u128 Z2896 128),Z7245,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3188 128),Z7385,(R u1 Z40 1)⟩,⟨Z925,Z4126,Z925,Z925⟩,⟨(R u91 Z1590 91),(R Z5105 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z6955,Z2547,Z2547⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3337,(R (R Z7582 u21 21) u85 85),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1136,Z4284,Z1136,Z1136⟩,⟨(R u37 Z1878 37),Z5215,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2674,Z7054,Z2674,Z2674⟩⟩,⟨⟨(R u16 Z577 16),Z3614,Z7675,(R u16 Z577 16)⟩,⟨(R Z1330 u25 25),Z4488,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u57 Z2076 57),Z5457,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2805,Z7163,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z733 16),Z3824,Z7794,(R u16 Z733 16)⟩,⟨Z1501,Z4696,Z1501,Z1501⟩,⟨Z2336,(R Z5776 u36 36),Z2336,Z2336⟩,⟨(R u121 Z2939 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z88,Z3225,(R (R Z7498 u21 21) u85 85),Z88⟩,⟨(R u91 Z967 91),Z4158,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1647 128),(R Z5128 u36 36),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2577,Z6977,Z2577,Z2577⟩⟩,⟨⟨(R u65 Z450 65),Z3415,(R (R Z7601 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1158,Z4322,Z1158,Z1158⟩,⟨(R u101 Z1899 101),Z5334,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,Z7090,Z2693,Z2693⟩⟩,⟨⟨Z660,Z3663,(R (R Z7705 u44 44) u108 108),Z660⟩,⟨(R u27 Z1365 27),Z4536,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),Z5519,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2841,Z7186,Z2841,Z2841⟩⟩,⟨⟨(R Z774 u80 80),Z3860,(R (R Z7821 u44 44) u108 108),(R Z774 u80 80)⟩,⟨Z1517,Z4980,Z1517,Z1517⟩,⟨Z2371,Z5816,Z2371,Z2371⟩,⟨(R u121 Z2975 121),Z7312,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R Z3263 u123 123),Z7526,(R u72 (R u68 Z184 68) 72)⟩,⟨(R Z1013 u4 4),Z4192,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5153 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2593,Z7004,Z2593,Z2593⟩⟩,⟨⟨Z491,Z3495,(R (R Z7621 u21 21) u85 85),Z491⟩,⟨Z1203,Z4362,Z1203,Z1203⟩,⟨(R u37 Z1960 37),Z5371,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2734 101),Z7114,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z681,Z3722,Z7743,Z681⟩,⟨(R u27 Z1399 27),(R Z4588 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2181,Z5634,Z2181,Z2181⟩,⟨Z2872,(R (R Z7219 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z3883,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1536,Z5065,Z1536,Z1536⟩,⟨Z2406,(R (R Z6888 u21 21) u85 85),Z2406,Z2406⟩,⟨(R u128 Z3096 128),(R (R Z7330 u21 21) u85 85),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3111 57),Z7339,(R u1 Z4 1)⟩,⟨(R u65 Z866 65),Z3915,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1541,Z5072,Z1541,Z1541⟩,⟨Z2418,Z6896,Z2418,Z2418⟩⟩,⟨⟨Z194,(R u128 Z3295 128),Z7537,Z194⟩,⟨Z1019,Z4206,Z1019,Z1019⟩,⟨Z1761,Z5161,Z1761,Z1761⟩,⟨Z2606,Z7010,Z2606,Z2606⟩⟩,⟨⟨Z498,Z3536,(R (R Z7628 u21 21) u85 85),Z498⟩,⟨Z1212,Z4374,Z1212,Z1212⟩,⟨(R u37 Z1971 37),Z5383,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2755,(R (R Z7121 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u16 Z686 16),Z3746,(R (R Z7751 u44 44) u108 108),(R u16 Z686 16)⟩,⟨(R u27 Z1404 27),Z4612,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2211,Z5657,Z2211,Z2211⟩,⟨(R Z2884 u64 64),(R (R Z7224 u21 21) u85 85),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3166,(R (R Z7363 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z909,Z4096,Z909,Z909⟩,⟨(R u27 Z1560 27),Z5091,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u128 Z2469 128),Z6921,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R Z322 u8 8),(R u128 Z3311 128),(R (R Z7569 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1109,Z4250,Z1109,Z1109⟩,⟨Z1845,Z5183,Z1845,Z1845⟩,⟨Z2648,Z7034,Z2648,Z2648⟩⟩,⟨⟨(R u91 Z541 91),Z3575,(R (R Z7660 u44 44) u108 108),(R u91 Z541 91)⟩,⟨(R u72 Z1241 72),Z4440,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5413,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2792,Z7149,Z2792,Z2792⟩⟩,⟨⟨(R Z718 u80 80),Z3791,(R (R Z7777 u44 44) u108 108),(R Z718 u80 80)⟩,⟨(R Z1470 u25 25),Z4668,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2307 101),Z5734,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u128 Z2902 128),Z7252,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3196 128),Z7392,(R u1 Z45 1)⟩,⟨Z931,Z4136,Z931,Z931⟩,⟨(R u91 Z1598 91),Z5110,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2557,(R (R Z6961 u21 21) u85 85),Z2557,Z2557⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3375,(R (R Z7589 u21 21) u85 85),(R (R u72 Z403 72) u80 80)⟩,⟨Z1141,Z4296,Z1141,Z1141⟩,⟨(R (R u37 Z1888 37) u38 38),Z5266,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2680,Z7060,Z2680,Z2680⟩⟩,⟨⟨Z618,Z3632,Z7682,Z618⟩,⟨Z1350,Z4504,Z1350,Z1350⟩,⟨(R u121 Z2102 121),(R Z5471 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2813,Z7174,Z2813,Z2813⟩⟩,⟨⟨Z750,Z3829,(R (R Z7801 u44 44) u108 108),Z750⟩,⟨Z1506,Z4716,Z1506,Z1506⟩,⟨(R Z2350 u38 38),(R Z5784 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2947 57),Z7281,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3237 u59 59),Z7506,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z979 91),Z4168,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5135,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2582,Z6986,Z2582,Z2582⟩⟩,⟨⟨Z475,Z3441,(R (R Z7608 u21 21) u85 85),Z475⟩,⟨Z1184,Z4336,Z1184,Z1184⟩,⟨(R u101 Z1932 101),Z5346,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2698,(R (R Z7099 u21 21) u85 85),Z2698,Z2698⟩⟩,⟨⟨Z670,Z3692,(R (R Z7716 u44 44) u108 108),Z670⟩,⟨(R u91 Z1380 91),Z4548,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2160,Z5568,Z2160,Z2160⟩,⟨Z2856,Z7206,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z781 16),Z3866,(R (R Z7828 u44 44) u108 108),(R u16 Z781 16)⟩,⟨Z1525,Z5005,Z1525,Z1525⟩,⟨Z2379,Z5854,Z2379,Z2379⟩,⟨(R u121 Z2980 121),Z7318,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3124 57),(R (R Z7346 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z887,Z4058,Z887,Z887⟩,⟨Z1545,(R Z5078 u36 36),Z1545,Z1545⟩,⟨Z2431,Z6901,Z2431,Z2431⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u128 Z3299 128),(R (R Z7547 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1028,(R Z4216 u36 36),Z1028,Z1028⟩,⟨(R Z1787 u36 36),Z5165,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2623,Z7014,Z2623,Z2623⟩⟩,⟨⟨Z504,Z3545,Z7643,Z504⟩,⟨(R Z1222 u8 8),Z4388,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1985 101),Z5389,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2766,(R (R Z7130 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z690,Z3752,Z7756,Z690⟩,⟨(R u91 Z1424 91),Z4624,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5676,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2888,Z7232,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3179 u64 64),Z7374,(R u65 Z28 65)⟩,⟨Z914,Z4108,Z914,Z914⟩,⟨(R u27 Z1570 27),Z5096,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z6928,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z334 72),(R u128 Z3315 128),(R (R Z7573 u21 21) u85 85),(R u72 Z334 72)⟩,⟨Z1113,Z4258,Z1113,Z1113⟩,⟨(R u68 Z1851 68),Z5188,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2654,Z7043,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z550 91),Z3591,(R (R Z7667 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u72 Z1246 72),Z4456,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u72 Z2053 72),Z5432,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2798,(R (R Z7154 u44 44) u108 108),Z2798,Z2798⟩⟩,⟨⟨(R Z723 u80 80),Z3811,Z7782,(R Z723 u80 80)⟩,⟨Z1483,Z4678,Z1483,Z1483⟩,⟨(R u101 Z2316 101),(R Z5755 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2915 57),Z7259,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 Z3200 128),(R (R Z7490 u21 21) u85 85),(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,Z4144,Z935,Z935⟩,⟨(R u16 Z1620 16),Z5114,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2561,(R (R Z6966 u21 21) u85 85),Z2561,Z2561⟩⟩,⟨⟨(R u1 Z417 1),Z3382,(R (R Z7593 u21 21) u85 85),(R u1 Z417 1)⟩,⟨(R Z1145 u85 85),Z4308,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),Z5293,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2685,(R (R Z7082 u21 21) u85 85),Z2685,Z2685⟩⟩,⟨⟨Z640,Z3639,(R (R Z7690 u44 44) u108 108),Z640⟩,⟨(R Z1354 u89 89),(R Z4516 u36 36),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2117,Z5479,Z2117,Z2117⟩,⟨Z2824,Z7178,Z2824,Z2824⟩⟩,⟨⟨Z765,Z3837,Z7809,Z765⟩,⟨Z1510,Z4730,Z1510,Z1510⟩,⟨(R Z2355 u38 38),Z5807,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2951 57),Z7288,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u128 Z3245 128),Z7512,(R u65 Z129 65)⟩,⟨Z989,Z4176,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5139,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,(R (R Z6994 u44 44) u108 108),Z2586,Z2586⟩⟩,⟨⟨Z482,Z3465,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z482⟩,⟨(R Z1196 u85 85),Z4344,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1937 101),Z5352,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2706 37),(R (R Z7103 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u16 Z674 16),Z3708,Z7721,(R u16 Z674 16)⟩,⟨(R u91 Z1390 91),(R Z4564 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2164 u108 108),Z5591,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2860,Z7210,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z789 16),Z3875,Z7837,(R u16 Z789 16)⟩,⟨Z1529,Z5038,Z1529,Z1529⟩,⟨Z2386,Z5864,Z2386,Z2386⟩,⟨Z3052,(R (R Z7323 u21 21) u85 85),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3138 121),Z7353,(R u1 Z15 1)⟩,⟨Z898,Z4068,Z898,Z898⟩,⟨Z1549,Z5083,Z1549,Z1549⟩,⟨Z2435,Z6909,Z2435,Z2435⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u128 Z3303 128),Z7552,(R (R Z269 u8 8) u38 38)⟩,⟨(R u68 Z1032 68),Z4228,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1799,Z5175,Z1799,Z1799⟩,⟨Z2632,(R (R Z7019 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z509,Z3563,Z7648,Z509⟩,⟨(R u72 Z1230 72),Z4406,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1996 101),Z5403,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2776 u38 38),Z7134,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z704,Z3762,Z7761,Z704⟩,⟨(R u91 Z1428 91),Z4644,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),Z5694,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u128 Z2893 128),Z7236,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3184 u64 64),(R (R Z7380 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z921,Z4116,Z921,Z921⟩,⟨(R u91 Z1584 91),Z5100,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z6949,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z382 72),Z3321,(R (R Z7578 u21 21) u85 85),(R u72 Z382 72)⟩,⟨Z1133,Z4272,Z1133,Z1133⟩,⟨(R u68 Z1860 68),Z5192,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z7048,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z558 91),Z3602,(R (R Z7671 u44 44) u108 108),(R u91 Z558 91)⟩,⟨Z1321,Z4472,Z1321,Z1321⟩,⟨Z2058,Z5445,Z2058,Z2058⟩,⟨Z2802,Z7159,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z728 16),Z3817,Z7789,(R u16 Z728 16)⟩,⟨(R (R Z1498 u85 85) u89 89),Z4686,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2329,(R Z5772 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2931 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3204,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),(R Z4152 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1636 128),Z5120,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2571,Z6971,Z2571,Z2571⟩⟩,⟨⟨(R u65 Z441 65),Z3388,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u65 Z441 65)⟩,⟨Z1154,Z4316,Z1154,Z1154⟩,⟨(R u101 Z1896 101),Z5312,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2689,Z7086,Z2689,Z2689⟩⟩,⟨⟨Z648,Z3645,Z7699,Z648⟩,⟨(R Z1358 u89 89),Z4528,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2134,Z5508,Z2134,Z2134⟩,⟨Z2833,Z7183,Z2833,Z2833⟩⟩,⟨⟨(R Z771 u80 80),Z3854,(R (R Z7818 u44 44) u108 108),(R Z771 u80 80)⟩,⟨Z1514,Z4914,Z1514,Z1514⟩,⟨Z2366,Z5813,Z2366,Z2366⟩,⟨(R u57 Z2956 57),Z7309,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3252,Z7520,(R u68 Z176 68)⟩,⟨Z1004,Z4184,Z1004,Z1004⟩,⟨Z1732,(R Z5150 u36 36),Z1732,Z1732⟩,⟨Z2590,Z6998,Z2590,Z2590⟩⟩,⟨⟨Z486,Z3475,(R (R Z7618 u21 21) u85 85),Z486⟩,⟨(R Z1200 u85 85),Z4356,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1941 101),Z5360,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2722 u21 21),(R (R Z7111 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z678,Z3718,Z7737,Z678⟩,⟨(R u27 Z1396 27),(R Z4576 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2168,Z5602,Z2168,Z2168⟩,⟨Z2866,(R (R Z7216 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z3880,Z7844,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1533,Z5061,Z1533,Z1533⟩,⟨Z2398,Z5871,Z2398,Z2398⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7327 u21 21) u85 85),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3149 121),Z7357,(R u65 Z20 65)⟩,⟨Z905,Z4080,Z905,Z905⟩,⟨Z1553,Z5087,Z1553,Z1553⟩,⟨(R u16 Z2450 16),Z6914,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u72 Z287 72),(R u128 Z3307 128),Z7559,(R u72 Z287 72)⟩,⟨Z1095,Z4240,Z1095,Z1095⟩,⟨Z1813,Z5179,Z1813,Z1813⟩,⟨(R Z2644 u123 123),Z7027,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u27 Z518 27),Z3569,Z7654,(R u27 Z518 27)⟩,⟨(R u72 Z1235 72),Z4424,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z2000 101),Z5408,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2781,(R (R Z7145 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z714,Z3784,(R (R Z7769 u44 44) u108 108),Z714⟩,⟨Z1447,Z4658,Z1447,Z1447⟩,⟨(R u37 Z2291 37),Z5703,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2897,Z7246,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3192,Z7386,(R u1 Z41 1)⟩,⟨Z926,Z4128,Z926,Z926⟩,⟨(R u91 Z1591 91),Z5106,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z6956,Z2548,Z2548⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3339,(R (R Z7584 u21 21) u85 85),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1137,Z4286,Z1137,Z1137⟩,⟨(R u37 Z1879 37),Z5216,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2675,(R (R Z7055 u21 21) u85 85),Z2675,Z2675⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3615,Z7676,(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1331 u25 25),Z4490,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u57 Z2083 57),Z5462,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨Z735,Z3825,(R (R Z7797 u44 44) u108 108),Z735⟩,⟨Z1502,Z4700,Z1502,Z1502⟩,⟨Z2341,(R Z5777 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2940 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3232 u59 59) u64 64),(R (R Z7499 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),Z4160,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1650 128),Z5129,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2578,Z6978,Z2578,Z2578⟩⟩,⟨⟨(R Z455 u89 89),Z3417,(R (R Z7602 u21 21) u85 85),(R Z455 u89 89)⟩,⟨(R Z1170 u21 21),Z4324,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1901 101),Z5337,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2694,Z7092,Z2694,Z2694⟩⟩,⟨⟨Z665,Z3670,(R (R Z7712 u44 44) u108 108),Z665⟩,⟨(R u27 Z1371 27),Z4538,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2140 u44 44),Z5529,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2850,(R (R Z7202 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R Z775 u80 80),Z3861,(R (R Z7823 u44 44) u108 108),(R Z775 u80 80)⟩,⟨Z1518,Z4987,Z1518,Z1518⟩,⟨Z2374,Z5841,Z2374,Z2374⟩,⟨(R u121 Z2976 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),(R u128 Z3291 128),Z7528,(R u72 (R u68 Z185 68) 72)⟩,⟨(R Z1014 u4 4),Z4194,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1737 u38 38),(R Z5154 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z7005,Z2594,Z2594⟩⟩,⟨⟨Z492,Z3508,(R (R Z7623 u21 21) u85 85),Z492⟩,⟨Z1205,Z4364,Z1205,Z1205⟩,⟨(R u37 Z1961 37),(R Z5376 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),Z7115,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u16 Z682 16),Z3724,Z7744,(R u16 Z682 16)⟩,⟨(R u27 Z1400 27),Z4596,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5636,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2875,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z3884,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1537,Z5066,Z1537,Z1537⟩,⟨Z2412,Z6890,Z2412,Z2412⟩,⟨(R (R Z3102 u108 108) u123 123),Z7332,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3112 57),Z7340,(R u1 Z5 1)⟩,⟨(R u65 Z872 65),Z4050,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1542,Z5073,Z1542,Z1542⟩,⟨Z2427,Z6897,Z2427,Z2427⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u128 Z3296 128),(R (R Z7539 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1021 68),Z4208,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1762,Z5162,Z1762,Z1762⟩,⟨(R Z2616 u59 59),Z7011,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z499,Z3538,(R (R Z7630 u21 21) u85 85),Z499⟩,⟨Z1214,Z4380,Z1214,Z1214⟩,⟨(R u37 Z1972 37),Z5385,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,Z7122,Z2758,Z2758⟩⟩,⟨⟨(R u16 Z687 16),Z3747,(R (R Z7752 u44 44) u108 108),(R u16 Z687 16)⟩,⟨(R u91 Z1421 91),Z4614,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2214,Z5659,Z2214,Z2214⟩,⟨(R Z2885 u64 64),(R (R Z7225 u21 21) u85 85),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3167,Z7364,(R u65 Z25 65)⟩,⟨Z910,Z4098,Z910,Z910⟩,⟨(R u27 Z1564 27),(R Z5092 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u128 Z2475 128),Z6924,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z323 u8 8),(R u128 Z3312 128),(R (R Z7570 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1110,Z4252,Z1110,Z1110⟩,⟨Z1847,Z5184,Z1847,Z1847⟩,⟨Z2649,Z7039,Z2649,Z2649⟩⟩,⟨⟨(R u91 Z544 91),Z3577,Z7663,(R u91 Z544 91)⟩,⟨Z1242,Z4444,Z1242,Z1242⟩,⟨(R (R Z2035 u8 8) u38 38),Z5415,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2795,Z7150,Z2795,Z2795⟩⟩,⟨⟨(R Z719 u80 80),Z3799,(R (R Z7778 u44 44) u108 108),(R Z719 u80 80)⟩,⟨(R (R Z1472 u21 21) u25 25),Z4672,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u101 Z2310 101),Z5736,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u128 Z2903 128),Z7253,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 Z3197 128),Z7393,(R u68 (R u65 Z62 65) 68)⟩,⟨Z932,Z4138,Z932,Z932⟩,⟨Z1606,Z5111,Z1606,Z1606⟩,⟨Z2558,(R (R Z6963 u21 21) u85 85),Z2558,Z2558⟩⟩,⟨⟨Z406,Z3376,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z406⟩,⟨(R Z1142 u85 85),Z4298,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1889 101),Z5278,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2681,(R (R Z7061 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z621,Z3633,Z7683,Z621⟩,⟨Z1351,Z4506,Z1351,Z1351⟩,⟨(R u121 Z2106 121),Z5474,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2815,(R (R Z7175 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z761,Z3830,Z7803,Z761⟩,⟨Z1507,Z4720,Z1507,Z1507⟩,⟨(R Z2351 u38 38),Z5796,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2948 57),Z7283,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 Z3239 128),Z7507,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z980 91),Z4170,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5136,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2583,Z6988,Z2583,Z2583⟩⟩,⟨⟨Z478,Z3443,(R (R Z7609 u21 21) u85 85),Z478⟩,⟨Z1193,Z4338,Z1193,Z1193⟩,⟨(R u101 Z1933 101),Z5348,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2699,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2699,Z2699⟩⟩,⟨⟨Z671,Z3694,Z7718,Z671⟩,⟨(R u91 Z1381 91),Z4552,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2161,Z5584,Z2161,Z2161⟩,⟨Z2857,Z7207,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z783 16),Z3868,(R (R Z7830 u44 44) u108 108),(R u16 Z783 16)⟩,⟨Z1526,Z5008,Z1526,Z1526⟩,⟨Z2380,Z5857,Z2380,Z2380⟩,⟨(R u121 Z2981 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3132 121),Z7347,(R u1 Z9 1)⟩,⟨Z892,Z4060,Z892,Z892⟩,⟨Z1546,Z5079,Z1546,Z1546⟩,⟨Z2432,Z6903,Z2432,Z2432⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u128 Z3300 128),(R (R Z7548 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u68 Z1029 68),Z4220,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1788 u36 36),Z5171,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,(R (R Z7016 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z506,Z3546,(R (R Z7645 u44 44) u108 108),Z506⟩,⟨(R Z1224 u8 8),Z4392,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1986 101),Z5399,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2768,Z7131,Z2768,Z2768⟩⟩,⟨⟨Z691,Z3756,Z7757,Z691⟩,⟨(R u91 Z1425 91),Z4628,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5677,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2889,Z7233,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3180 u64 64),(R (R Z7377 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z916,Z4110,Z916,Z916⟩,⟨(R u27 Z1571 27),Z5097,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z6929,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 Z335 72),(R u128 Z3316 128),(R (R Z7574 u21 21) u85 85),(R u72 Z335 72)⟩,⟨Z1114,Z4264,Z1114,Z1114⟩,⟨(R u68 Z1854 68),Z5189,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2656,Z7045,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z554 91),Z3593,(R (R Z7668 u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u72 Z1247 72),Z4460,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u72 Z2055 72),Z5436,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2799,(R (R Z7155 u44 44) u108 108),Z2799,Z2799⟩⟩,⟨⟨Z724,Z3813,Z7783,Z724⟩,⟨(R (R Z1494 u85 85) u89 89),Z4680,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),(R Z5757 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2923 57),Z7261,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3201,(R (R Z7491 u21 21) u85 85),(R u65 Z66 65)⟩,⟨Z936,Z4146,Z936,Z936⟩,⟨(R u16 Z1623 16),Z5115,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2563,(R (R Z6967 u21 21) u85 85),Z2563,Z2563⟩⟩,⟨⟨(R u1 Z424 1),Z3384,(R (R Z7594 u21 21) u85 85),(R u1 Z424 1)⟩,⟨(R Z1146 u85 85),Z4310,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1893 101),Z5294,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2686,Z7083,Z2686,Z2686⟩⟩,⟨⟨Z642,Z3641,Z7693,Z642⟩,⟨(R Z1355 u89 89),Z4520,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2122,Z5480,Z2122,Z2122⟩,⟨Z2827,Z7180,Z2827,Z2827⟩⟩,⟨⟨Z766,Z3839,Z7810,Z766⟩,⟨Z1511,Z4732,Z1511,Z1511⟩,⟨Z2356,Z5808,Z2356,Z2356⟩,⟨(R u57 Z2952 57),Z7290,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3246 128),Z7513,(R u65 Z130 65)⟩,⟨Z990,Z4178,Z990,Z990⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5141,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,Z6995,Z2587,Z2587⟩⟩,⟨⟨Z483,Z3469,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z483⟩,⟨(R Z1197 u85 85),Z4346,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1938 101),Z5354,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 Z2708 37),(R (R Z7104 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u16 Z675 16),Z3713,Z7728,(R u16 Z675 16)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4568 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2165 u108 108),Z5596,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2862,Z7212,Z2862,Z2862⟩⟩,⟨⟨(R u16 Z790 16),Z3876,Z7838,(R u16 Z790 16)⟩,⟨Z1530,Z5052,Z1530,Z1530⟩,⟨Z2388,Z5866,Z2388,Z2388⟩,⟨(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R Z7324 u21 21) u85 85),(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3142 121),Z7354,(R u1 Z16 1)⟩,⟨Z899,Z4072,Z899,Z899⟩,⟨Z1550,Z5084,Z1550,Z1550⟩,⟨Z2437,(R (R Z6910 u44 44) u108 108),Z2437,Z2437⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u128 Z3304 128),Z7554,(R (R Z270 u8 8) u38 38)⟩,⟨(R u68 Z1034 68),Z4230,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1801,Z5176,Z1801,Z1801⟩,⟨Z2639,(R (R Z7020 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z510,Z3564,Z7649,Z510⟩,⟨Z1231,Z4408,Z1231,Z1231⟩,⟨(R u101 Z1997 101),Z5404,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2777 u38 38),Z7135,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z705,Z3763,Z7763,Z705⟩,⟨(R u91 Z1429 91),Z4648,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2284 37),Z5696,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u128 Z2894 128),(R (R Z7241 u44 44) u108 108),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3186 128),(R (R Z7381 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z922,Z4122,Z922,Z922⟩,⟨(R u91 Z1585 91),Z5101,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z6952 u44 44) u108 108),Z2537,Z2537⟩⟩,⟨⟨(R u72 Z383 72),Z3322,(R (R Z7579 u21 21) u85 85),(R u72 Z383 72)⟩,⟨Z1134,(R Z4276 u36 36),Z1134,Z1134⟩,⟨(R u68 Z1863 68),Z5201,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z7050,Z2665,Z2665⟩⟩,⟨⟨Z560,Z3603,Z7673,Z560⟩,⟨Z1324,(R Z4476 u36 36),Z1324,Z1324⟩,⟨(R u57 Z2067 57),Z5448,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2803,Z7160,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z729 16),Z3818,Z7791,(R u16 Z729 16)⟩,⟨(R (R Z1499 u85 85) u89 89),Z4688,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2330,(R Z5774 u36 36),Z2330,Z2330⟩,⟨(R u121 Z2932 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3209,(R (R Z7495 u21 21) u85 85),(R u65 Z70 65)⟩,⟨(R u27 Z954 27),Z4154,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1641 128),Z5125,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2573,(R (R Z6975 u44 44) u108 108),Z2573,Z2573⟩⟩,⟨⟨(R u65 Z443 65),Z3390,(R (R Z7599 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1156,Z4318,Z1156,Z1156⟩,⟨(R u101 Z1897 101),Z5318,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2690,(R (R Z7088 u44 44) u108 108),Z2690,Z2690⟩⟩,⟨⟨Z650,Z3651,Z7701,Z650⟩,⟨(R u27 Z1363 27),Z4530,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,Z5509,Z2135,Z2135⟩,⟨Z2834,Z7184,Z2834,Z2834⟩⟩,⟨⟨(R Z772 u80 80),Z3858,(R (R Z7819 u44 44) u108 108),(R Z772 u80 80)⟩,⟨Z1515,Z4935,Z1515,Z1515⟩,⟨Z2367,Z5814,Z2367,Z2367⟩,⟨(R u121 Z2973 121),Z7310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3253,(R (R Z7524 u44 44) u108 108),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1011,Z4186,Z1011,Z1011⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5151 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2591,(R (R Z7002 u44 44) u108 108),Z2591,Z2591⟩⟩,⟨⟨Z488,Z3489,(R (R Z7619 u21 21) u85 85),Z488⟩,⟨Z1201,Z4358,Z1201,Z1201⟩,⟨Z1958,Z5361,Z1958,Z1958⟩,⟨(R u101 Z2729 101),Z7112,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z679,Z3719,(R (R Z7741 u44 44) u108 108),Z679⟩,⟨(R u27 Z1397 27),(R Z4580 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2169 u108 108),Z5604,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2869,(R (R Z7217 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z3881,Z7846,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1534,(R Z5063 u36 36),Z1534,Z1534⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,⟨(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R Z7328 u21 21) u85 85),(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3150 121),Z7358,(R u65 Z21 65)⟩,⟨Z906,(R Z4084 u36 36),Z906,Z906⟩,⟨(R u27 Z1554 27),Z5088,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6918,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z298,(R u128 Z3308 128),Z7564,Z298⟩,⟨Z1106,Z4244,Z1106,Z1106⟩,⟨Z1814,Z5180,Z1814,Z1814⟩,⟨(R Z2645 u123 123),Z7028,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u27 Z520 27),Z3570,Z7655,(R u27 Z520 27)⟩,⟨(R u72 Z1237 72),Z4428,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2011,Z5409,Z2011,Z2011⟩,⟨Z2784,Z7146,Z2784,Z2784⟩⟩,⟨⟨Z715,Z3786,Z7771,Z715⟩,⟨Z1450,Z4660,Z1450,Z1450⟩,⟨(R u37 Z2294 37),Z5705,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2898,Z7248,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3193,Z7388,(R u1 Z42 1)⟩,⟨Z927,Z4130,Z927,Z927⟩,⟨(R u91 Z1592 91),Z5107,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,Z6957,Z2551,Z2551⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3341,(R (R Z7585 u21 21) u85 85),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1138,Z4288,Z1138,Z1138⟩,⟨(R u37 Z1880 37),Z5233,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2676,Z7056,Z2676,Z2676⟩⟩,⟨⟨(R u68 Z593 68),Z3616,Z7678,(R u68 Z593 68)⟩,⟨Z1344,Z4492,Z1344,Z1344⟩,⟨(R u121 Z2093 121),Z5463,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2808,Z7167,Z2808,Z2808⟩⟩,⟨⟨Z737,Z3826,(R (R Z7798 u44 44) u108 108),Z737⟩,⟨Z1503,Z4704,Z1503,Z1503⟩,⟨Z2342,(R Z5779 u36 36),Z2342,Z2342⟩,⟨(R u121 Z2942 121),Z7278,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3233 u59 59) u64 64),Z7502,(R u1 Z100 1)⟩,⟨(R u91 Z971 91),Z4162,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1653 u80 80),Z5131,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2579,Z6979,Z2579,Z2579⟩⟩,⟨⟨Z459,Z3432,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z459⟩,⟨(R Z1174 u21 21),Z4326,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1902 101),Z5338,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2695,(R (R Z7095 u21 21) u85 85),Z2695,Z2695⟩⟩,⟨⟨Z666,Z3689,(R (R Z7713 u44 44) u108 108),Z666⟩,⟨(R u27 Z1372 27),Z4540,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2148,Z5530,Z2148,Z2148⟩,⟨Z2853,Z7203,Z2853,Z2853⟩⟩,⟨⟨Z776,Z3862,(R (R Z7824 u44 44) u108 108),Z776⟩,⟨Z1519,Z4988,Z1519,Z1519⟩,⟨Z2376,Z5847,Z2376,Z2376⟩,⟨(R u121 Z2977 121),Z7314,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),(R u128 Z3292 128),Z7529,(R u72 (R u68 Z186 68) 72)⟩,⟨(R Z1015 u4 4),Z4196,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1752,(R Z5155 u36 36),Z1752,Z1752⟩,⟨Z2597,Z7006,Z2597,Z2597⟩⟩,⟨⟨Z495,Z3509,(R (R Z7624 u21 21) u85 85),Z495⟩,⟨Z1206,Z4366,Z1206,Z1206⟩,⟨(R u37 Z1962 37),(R Z5377 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2740 101),Z7116,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u16 Z683 16),Z3739,(R (R Z7748 u44 44) u108 108),(R u16 Z683 16)⟩,⟨(R u27 Z1401 27),Z4598,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5639,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2878,(R (R Z7221 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z830,Z3885,Z830,Z830⟩,⟨Z1538,Z5067,Z1538,Z1538⟩,⟨Z2414,Z6891,Z2414,Z2414⟩,⟨Z3105,(R (R Z7336 u44 44) u108 108),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3117 57),Z7341,(R u1 Z6 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4052,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1543,Z5074,Z1543,Z1543⟩,⟨Z2429,Z6898,Z2429,Z2429⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u128 Z3297 128),Z7540,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z4210,Z1026,Z1026⟩,⟨Z1763,Z5163,Z1763,Z1763⟩,⟨(R Z2618 u59 59),Z7012,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨Z500,Z3539,(R (R Z7636 u44 44) u108 108),Z500⟩,⟨Z1216,(R Z4382 u36 36),Z1216,Z1216⟩,⟨(R u37 Z1973 37),Z5386,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2762,Z7124,Z2762,Z2762⟩⟩,⟨⟨Z688,Z3749,Z7754,Z688⟩,⟨(R u91 Z1422 91),Z4616,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5661,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2886,Z7228,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3175,(R (R Z7370 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z911,Z4100,Z911,Z911⟩,⟨(R u27 Z1565 27),Z5093,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6925 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z324 u8 8),(R u128 Z3313 128),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R Z324 u8 8)⟩,⟨Z1111,Z4254,Z1111,Z1111⟩,⟨(R u68 Z1848 68),Z5185,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2651,(R (R Z7040 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z546 91),Z3579,Z7664,(R u91 Z546 91)⟩,⟨(R u72 Z1243 72),Z4446,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5417,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2796,(R (R Z7152 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R Z720 u80 80),Z3803,(R (R Z7779 u44 44) u108 108),(R Z720 u80 80)⟩,⟨(R (R Z1473 u21 21) u25 25),Z4674,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u101 Z2311 101),Z5748,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u128 Z2905 128),Z7255,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3198 128),Z7395,(R u68 (R u65 Z63 65) 68)⟩,⟨Z933,Z4140,Z933,Z933⟩,⟨(R u16 Z1614 16),Z5112,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2559,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2559,Z2559⟩⟩,⟨⟨(R u1 Z411 1),Z3378,(R (R Z7591 u21 21) u85 85),(R u1 Z411 1)⟩,⟨(R Z1143 u85 85),Z4300,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1890 101),Z5281,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2682,Z7063,Z2682,Z2682⟩⟩,⟨⟨Z630,Z3635,Z7685,Z630⟩,⟨Z1352,Z4508,Z1352,Z1352⟩,⟨(R u121 Z2109 121),Z5475,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2819,Z7176,Z2819,Z2819⟩⟩,⟨⟨Z763,Z3833,Z7806,Z763⟩,⟨Z1508,Z4724,Z1508,Z1508⟩,⟨(R Z2353 u38 38),Z5800,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2949 57),Z7284,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z3240 128),Z7509,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z982 91),Z4172,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5137,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2584,Z6992,Z2584,Z2584⟩⟩,⟨⟨Z480,Z3446,(R (R Z7610 u21 21) u85 85),Z480⟩,⟨Z1194,Z4340,Z1194,Z1194⟩,⟨(R u101 Z1934 101),Z5349,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2700,(R (R Z7101 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u16 Z672 16),Z3696,Z7719,(R u16 Z672 16)⟩,⟨(R u91 Z1387 91),(R Z4556 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2162,Z5586,Z2162,Z2162⟩,⟨Z2858,(R (R Z7208 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z784 16),Z3873,Z7833,(R u16 Z784 16)⟩,⟨Z1527,Z5010,Z1527,Z1527⟩,⟨Z2381,Z5858,Z2381,Z2381⟩,⟨(R u121 Z2982 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3136 121),Z7349,(R u1 Z10 1)⟩,⟨Z894,Z4062,Z894,Z894⟩,⟨Z1547,Z5081,Z1547,Z1547⟩,⟨Z2433,(R (R Z6904 u21 21) u85 85),Z2433,Z2433⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u128 Z3301 128),(R (R Z7549 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1030,Z4224,Z1030,Z1030⟩,⟨(R Z1789 u36 36),Z5172,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2627,(R (R Z7017 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨Z507,Z3550,Z7646,Z507⟩,⟨(R Z1225 u8 8),Z4398,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1987 101),Z5400,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2771,Z7132,Z2771,Z2771⟩⟩,⟨⟨Z702,Z3757,Z7759,Z702⟩,⟨(R u91 Z1426 91),Z4636,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2222 u123 123),Z5678,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u128 Z2890 128),Z7234,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3181 u64 64),(R (R Z7378 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z918,Z4112,Z918,Z918⟩,⟨(R u27 Z1572 27),Z5098,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z352,Z3317,(R (R Z7575 u21 21) u85 85),Z352⟩,⟨Z1115,Z4268,Z1115,Z1115⟩,⟨Z1856,Z5190,Z1856,Z1856⟩,⟨Z2658,(R (R Z7046 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u91 Z555 91),Z3596,(R (R Z7669 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1249,Z4464,Z1249,Z1249⟩,⟨(R u72 Z2056 72),Z5441,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2800,(R (R Z7156 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u16 Z725 16),Z3814,Z7785,(R u16 Z725 16)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4682,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2320 101),(R Z5759 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2924 57),(R (R Z7265 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3202,(R (R Z7492 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R u27 Z941 27),Z4148,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1628 u64 64),Z5116,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2568,(R (R Z6968 u21 21) u85 85),Z2568,Z2568⟩⟩,⟨⟨(R u65 Z434 65),Z3385,(R (R Z7595 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z1147,Z4312,Z1147,Z1147⟩,⟨(R u101 Z1894 101),Z5305,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2687,Z7084,Z2687,Z2687⟩⟩,⟨⟨Z643,Z3642,Z7695,Z643⟩,⟨(R Z1356 u89 89),Z4524,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2124,Z5490,Z2124,Z2124⟩,⟨Z2829,(R (R Z7181 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z768,Z3840,Z7812,Z768⟩,⟨Z1512,Z4906,Z1512,Z1512⟩,⟨Z2361,Z5811,Z2361,Z2361⟩,⟨(R u57 Z2953 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R u128 Z3247 128),(R (R Z7515 u44 44) u108 108),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1000,Z4180,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5146,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2588,Z6996,Z2588,Z2588⟩⟩,⟨⟨Z484,Z3470,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z484⟩,⟨(R Z1198 u85 85),Z4348,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1939 101),Z5357,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2712 37),(R (R Z7105 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z676,Z3715,(R (R Z7734 u44 44) u108 108),Z676⟩,⟨Z1394,(R Z4572 u36 36),Z1394,Z1394⟩,⟨(R Z2166 u108 108),Z5599,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2863,Z7213,Z2863,Z2863⟩⟩,⟨⟨(R u16 Z793 16),Z3877,Z7840,(R u16 Z793 16)⟩,⟨Z1531,Z5058,Z1531,Z1531⟩,⟨Z2389,Z5868,Z2389,Z2389⟩,⟨(R (R Z3074 u59 59) u64 64),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3143 121),(R (R Z7355 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z901,Z4076,Z901,Z901⟩,⟨Z1551,Z5085,Z1551,Z1551⟩,⟨(R u16 Z2439 16),Z6911,(R u16 Z2439 16),(R u16 Z2439 16)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u128 Z3305 128),Z7555,(R (R Z271 u8 8) u38 38)⟩,⟨(R u68 Z1035 68),Z4232,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1811,Z5177,Z1811,Z1811⟩,⟨(R Z2641 u123 123),Z7023,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z511,Z3566,Z7650,Z511⟩,⟨Z1232,Z4412,Z1232,Z1232⟩,⟨(R u101 Z1998 101),Z5405,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2778 u38 38),(R (R Z7138 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z706,Z3776,Z7764,Z706⟩,⟨(R u91 Z1430 91),Z4650,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),Z5700,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2895,Z7242,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3187 128),Z7384,(R u65 Z34 65)⟩,⟨Z924,Z4124,Z924,Z924⟩,⟨(R u91 Z1586 91),Z5103,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6954,Z2541,Z2541⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3326,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1135,Z4280,Z1135,Z1135⟩,⟨(R Z1865 u108 108),Z5211,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2673 u36 36),Z7051,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z565,Z3613,Z7674,Z565⟩,⟨(R Z1329 u25 25),Z4480,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u57 Z2070 57),Z5452,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2804,Z7161,Z2804,Z2804⟩⟩,⟨⟨(R u16 Z732 16),Z3823,Z7792,(R u16 Z732 16)⟩,⟨Z1500,Z4690,Z1500,Z1500⟩,⟨Z2332,(R Z5775 u36 36),Z2332,Z2332⟩,⟨(R u121 Z2933 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,(R (R Z7496 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R u91 Z964 91),Z4156,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1645 128),Z5127,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2574,Z6976,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z447 65),Z3413,(R (R Z7600 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1157,Z4320,Z1157,Z1157⟩,⟨(R u101 Z1898 101),Z5331,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2691,Z7089,Z2691,Z2691⟩⟩,⟨⟨Z656,Z3661,Z7703,Z656⟩,⟨(R u27 Z1364 27),Z4532,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2137,Z5518,Z2137,Z2137⟩,⟨Z2839,Z7185,Z2839,Z2839⟩⟩,⟨⟨(R Z773 u80 80),Z3859,(R (R Z7820 u44 44) u108 108),(R Z773 u80 80)⟩,⟨Z1516,Z4945,Z1516,Z1516⟩,⟨Z2368,Z5815,Z2368,Z2368⟩,⟨(R u121 Z2974 121),Z7311,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3257,Z7525,(R u68 Z181 68)⟩,⟨(R Z1012 u4 4),Z4188,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5152 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2592,Z7003,Z2592,Z2592⟩⟩,⟨⟨Z489,Z3491,(R (R Z7620 u21 21) u85 85),Z489⟩,⟨Z1202,Z4360,Z1202,Z1202⟩,⟨(R u37 Z1959 37),Z5366,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2732 101),Z7113,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z680,Z3721,Z7742,Z680⟩,⟨(R u27 Z1398 27),(R Z4584 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2170,Z5606,Z2170,Z2170⟩,⟨Z2871,(R (R Z7218 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z3882,Z7849,(R u16 (R Z801 u8 8) 16)⟩,⟨Z1535,Z5064,Z1535,Z1535⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,⟨(R u128 Z3089 128),(R (R Z7329 u21 21) u85 85),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3155,Z7359,(R u65 Z22 65)⟩,⟨Z907,Z4088,Z907,Z907⟩,⟨(R u27 Z1558 27),Z5089,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2463,(R (R Z6919 u21 21) u85 85),Z2463,Z2463⟩⟩,⟨⟨Z300,(R u128 Z3309 128),(R (R Z7567 u21 21) u85 85),Z300⟩,⟨Z1107,Z4246,Z1107,Z1107⟩,⟨Z1815,Z5181,Z1815,Z1815⟩,⟨(R Z2646 u123 123),Z7029,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u27 Z522 27),Z3572,Z7656,(R u27 Z522 27)⟩,⟨(R u72 Z1239 72),(R Z4432 u36 36),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5410,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2788,Z7147,Z2788,Z2788⟩⟩,⟨⟨Z716,Z3787,Z7774,Z716⟩,⟨Z1457,Z4664,Z1457,Z1457⟩,⟨Z2299,Z5707,Z2299,Z2299⟩,⟨(R u128 Z2899 128),(R (R Z7250 u44 44) u108 108),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3194,Z7389,(R u1 Z43 1)⟩,⟨Z929,Z4132,Z929,Z929⟩,⟨(R u91 Z1596 91),Z5108,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2553,(R (R Z6959 u21 21) u85 85),Z2553,Z2553⟩⟩,⟨⟨(R u72 Z395 72),Z3372,(R (R Z7586 u21 21) u85 85),(R u72 Z395 72)⟩,⟨Z1139,Z4290,Z1139,Z1139⟩,⟨(R u37 Z1881 37),Z5251,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2677,Z7057,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z605 68),Z3619,Z7679,(R u68 Z605 68)⟩,⟨Z1345,Z4496,Z1345,Z1345⟩,⟨(R u121 Z2096 121),(R Z5467 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2810,Z7168,Z2810,Z2810⟩⟩,⟨⟨Z739,Z3827,(R (R Z7799 u44 44) u108 108),Z739⟩,⟨Z1504,Z4708,Z1504,Z1504⟩,⟨Z2345,(R Z5780 u36 36),Z2345,Z2345⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7279,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3234 u59 59) u64 64),Z7503,(R u1 Z101 1)⟩,⟨(R u91 Z973 91),Z4164,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1659,Z5132,Z1659,Z1659⟩,⟨Z2580,Z6982,Z2580,Z2580⟩⟩,⟨⟨Z471,Z3433,(R (R Z7606 u21 21) u85 85),Z471⟩,⟨Z1181,Z4328,Z1181,Z1181⟩,⟨(R u101 Z1903 101),Z5340,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2696,(R (R Z7096 u21 21) u85 85),Z2696,Z2696⟩⟩,⟨⟨Z668,Z3690,(R (R Z7714 u44 44) u108 108),Z668⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4544,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2150,Z5540,Z2150,Z2150⟩,⟨Z2854,Z7204,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z778 16),Z3863,(R (R Z7825 u44 44) u108 108),(R u16 Z778 16)⟩,⟨Z1520,Z4990,Z1520,Z1520⟩,⟨Z2377,Z5848,Z2377,Z2377⟩,⟨(R u121 Z2978 121),Z7315,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),(R u128 Z3293 128),(R (R Z7532 u44 44) u108 108),(R u68 Z187 68)⟩,⟨Z1016,Z4200,Z1016,Z1016⟩,⟨Z1755,Z5158,Z1755,Z1755⟩,⟨Z2600,Z7007,Z2600,Z2600⟩⟩,⟨⟨Z496,Z3510,(R (R Z7625 u21 21) u85 85),Z496⟩,⟨Z1208,Z4368,Z1208,Z1208⟩,⟨(R u37 Z1969 37),(R Z5378 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,Z7118,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z684 16),Z3742,(R (R Z7749 u44 44) u108 108),(R u16 Z684 16)⟩,⟨(R u27 Z1402 27),Z4600,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2196 u59 59),Z5647,(R Z2196 u59 59),(R Z2196 u59 59)⟩,⟨(R Z2881 u64 64),(R (R Z7222 u21 21) u85 85),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z840 1),Z3886,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1539,Z5069,Z1539,Z1539⟩,⟨Z2415,Z6893,Z2415,Z2415⟩,⟨(R u57 Z3106 57),Z7337,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40086 ok40086)
