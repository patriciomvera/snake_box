import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 10625756967207516225564) (lf 878297596391964716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 118210990497927) (lf 9298113859841822457880) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099005867797004452) (lf 140746884644876) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 7379454317793297612932) (lf 3211615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515783) (lf 954865384912748602) (lf 15503515783) (lf 15503515783)) (node (lf 119311307530389) (lf 9371909845535072895004) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980484269) (lf 120956211920916) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 131403384971407) (lf 1026938372113596502) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622395033) (lf 9298023806540972556346) (lf 123709622395033) (lf 123709622395033)) (node (lf 16443547829) (lf 7969885240535582031904) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521677) (lf 1008892087766876188) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362559541) (lf 123155906297886) (lf 4362559541) (lf 4362559541)) (node (lf 53332690018337) (lf 118756383326216) (lf 53332690018337) (lf 53332690018337)) (node (lf 1153061709118554302) (lf 127557845188696) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1204363) (lf 3522857) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 1026927928967725100) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 7822176177757792567324) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071984270166769830) (lf 5903651735997144842254) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 148437156880390) (lf 3408231) (lf 148437156880390) (lf 148437156880390)) (node (lf 1044928033423917192) (lf 900827140743299136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122610110882003) (lf 9371720695450234617886) (lf 122610110882003) (lf 122610110882003)) (node (lf 140203773485231) (lf 87971265249306) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307817394327) (lf 711652313336627224) (lf 119307817394327) (lf 119307817394327)) (node (lf 134152768102548) (lf 1135030260728823904) (lf 134152768102548) (lf 134152768102548)) (node (lf 14698569883) (lf 9150620998433449492552) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410180968632) (lf 122056797306916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 720662262378037388) (lf 810734803673841694) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389042221) (lf 123157382692916) (lf 8389042221) (lf 8389042221)) (node (lf 106390194929469984315408416) (lf 5903597691702104670220) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 14167680482238421270592) (lf 122059750096976) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 1008901983371526190) (lf 95119098552483) (lf 95119098552483)) (node (lf 8560262142083443769480) (lf 7822203199355556839452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835916005) (lf 127552879132686) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 3506553) (lf 46731190542357) (lf 46731190542357)) (node (lf 8633859947400709554314) (lf 1144021520621748288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287348761) (lf 9150611973642008690728) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753462165712) (lf 108861986488346) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7969822190145161560200) (lf 954870333587488792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362543157) (lf 1135043454868357240) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 8117197971152999383048) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9372081034554964132026) (lf 108863060230186) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357615255) (lf 1116999920575774750) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 139650862661696) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 7674539165976971395084) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249018081) (lf 129757271130206) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1008905281906409524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15101206729) (lf 9150422815860589019164) (lf 15101206729) (lf 15101206729)) (node (lf 15906726059) (lf 7969714097152671875092) (lf 15906726059) (lf 15906726059))) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 130303739125925) (lf 1144024269602144328) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441764553) (lf 9372080991117006307372) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121131093) (lf 93469226123296) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539877081226) (lf 878288799225069596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 102265050841116) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 87970057289736) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606910172) (lf 1769560) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191210140627843104918) (lf 900827139132686376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140750441922744) (lf 139653010145376) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 93467883945996) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 9445723872015111913552) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286727) (lf 3244315) (lf 286727) (lf 286727)) (node (lf 106113677910169) (lf 878304193461829676) (lf 106113677910169) (lf 106113677910169)) (node (lf 963880284776317062) (lf 9372062965723380514840) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029942616135) (lf 8117540246923703418892) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171595) (lf 3342687) (lf 1171595) (lf 1171595)) (node (lf 57727112224777) (lf 1008908580441292858) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206549) (lf 9298167905236374257692) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438291503) (lf 130851816718356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 1071952929991475342) (lf 1117010364661170262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265118743802991411352) (lf 9298122889031309770816) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 70926621024345) (lf 8781623044573571514400) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6241361941) (lf 1035935127148740636) (lf 6241361941) (lf 6241361941)) (node (lf 3959857197) (lf 102265856147496) (lf 3959857197) (lf 3959857197)) (node (lf 53332555800657) (lf 7674737322161552801800) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105473) (lf 129757271130206) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1116999921515298860) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 9150341751067296202780) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273498697) (lf 6272613639069771235342) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95667109314694) (lf 3195245) (lf 95667109314694) (lf 95667109314694)) (node (lf 32438747504683) (lf 963877535526600768) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441649815) (lf 9297969747952281223198) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248936173) (lf 8191075029336124031002) (lf 17248936173) (lf 17248936173))) (node (node (lf 119307817394325) (lf 878296495538143256) (lf 119307817394325) (lf 119307817394325)) (node (lf 466967) (lf 1035953267949748324) (lf 466967) (lf 466967)) (node (lf 53332555767837) (lf 9150593983432754987092) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 118758262374436) (lf 2056315) (lf 2056315))) (node (node (lf 990878240020267148) (lf 864777999202385950) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658900736126495326236) (lf 109963645616186) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002305) (lf 140751448047696) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 1116999921649516590) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925339) (lf 9150368772665060474908) (lf 1925339) (lf 1925339)) (node (lf 16712016101) (lf 9445705821332718682126) (lf 16712016101) (lf 16712016101))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 53332287332425) (lf 9297969755648862617644) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007699) (lf 122056126218266) (lf 1007699) (lf 1007699))) (node (node (lf 1270031589472165906) (lf 1008913529116033048) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4362543145) (lf 1144052853146370172) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471708) (lf 5903624711100845686792) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067549) (lf 127554758180906) (lf 8658067549) (lf 8658067549))) (node (node (lf 88521357582479) (lf 1144021518340046878) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 125357748158536) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 8707556834106585333772) (lf 141302345375905) (lf 141302345375905)) (node (lf 9482770506747171569856) (lf 140753058660456) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1035926879670681652) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 8265042150715703230492) (lf 14430150867) (lf 14430150867)) (node (lf 15772442795) (lf 90169885884436) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 129753983303844) (lf 1008922877850550356) (lf 129753983303844) (lf 129753983303844)) (node (lf 136904298930391) (lf 9371900848231422787630) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566517) (lf 1310752) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214830107) (lf 783712106397941788) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 117658213859356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 8560027915313891016712) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 1933420) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1318945) (lf 963877533915988008) (lf 1318945) (lf 1318945)) (node (lf 140750441873568) (lf 139654889193596) (lf 140750441873568) (lf 140750441873568)) (node (lf 13134568226422340206628) (lf 118756651761676) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211535) (lf 8707854113463434182744) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 123705863938201) (lf 900827139401121836) (lf 123705863938201) (lf 123705863938201)) (node (lf 48933703852103) (lf 7895918118056491204636) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 8191345237617185357836) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206988891270258692) (lf 3514795) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 92919941079177) (lf 1035935129162006586) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364884) (lf 9371972895929856196636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1648386740300070958) (lf 122055723565076) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 48930482233353) (lf 15436636262) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 1144031962425442390) (lf 1482805) (lf 1482805)) (node (lf 9150593986187708924056) (lf 9298167925027583557696) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496542763149099064) (lf 9445723845626832846880) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 121506840682651) (lf 1135014318951071772) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389091373) (lf 138549740404776) (lf 8389091373) (lf 8389091373)) (node (lf 70925010313249) (lf 7969930263337716285448) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 120959567364166) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668971721) (lf 7379472334386467536924) (lf 128107668971721) (lf 128107668971721)) (node (lf 57731273269289) (lf 7969759129850410778638) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (node (lf 1342104577880973346) (lf 1026927930309902400) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 972895731106496662) (lf 9371810772940340330536) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248936145) (lf 1261594) (lf 17248936145) (lf 17248936145))) (node (node (lf 119307817394313) (lf 878300893584719896) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564857) (lf 1135032463510175844) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 9298276029010826690656) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 8560280132286187012132) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165851) (lf 963857191004717086) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 138550948364346) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 7969660049559096819724) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249067201) (lf 129756868477016) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 864790093830291508) (lf 99517145063557) (lf 99517145063557)) (node (lf 761937) (lf 7084360458003596869660) (lf 761937) (lf 761937)) (node (lf 136904835899561) (lf 84672327663636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251149) (lf 1026930679290298440) (lf 3020251149) (lf 3020251149)) (node (lf 48933972287513) (lf 9298023798844391161900) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007251) (lf 7969930273233320935450) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 1035935126880305176) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 105563317338136) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 7674512142180183867400) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 7969930282029413957674) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365609119) (lf 878297596123529256) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167)) (node (lf 9445746396616225063072) (lf 87970325725196) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3416479) (lf 8560226107782356140102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083657170948) (lf 3424599) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766243) (lf 1135006071473012788) (lf 11342766243) (lf 11342766243)) (node (lf 8043744303020015894674) (lf 9298059818845317169180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389501029) (lf 8560027921910960783380) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838675991) (lf 13087703092) (lf 5838675991) (lf 5838675991)) (node (lf 1433647) (lf 1035944475614822484) (lf 1433647) (lf 1433647)) (node (lf 136903762043033) (lf 7822284277342989189172) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980582645) (lf 130852622024736) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069845) (lf 864776899690758172) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751532957843482) (lf 136349911810076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621446814) (lf 1114120) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093889002892771967038) (lf 122059079008326) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 7084360455804573614104) (lf 1630279) (lf 1630279)) (node (lf 130307766132963) (lf 129751768203276) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326223) (lf 9445732883612413182040) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773784) (lf 963877534184423468) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 48933166964745) (lf 9371657643955939688476) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 5903624714399380570126) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 94568470126730) (lf 3424613) (lf 94568470126730) (lf 94568470126730)) (node (lf 128105521160357) (lf 1135014320964337722) (lf 128105521160357) (lf 128105521160357)) (node (lf 12617996333166656897094) (lf 9372080982320913285148) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 17114718439) (lf 8781587009179482718228) (lf 17114718439) (lf 17114718439))) (node (node (lf 84628054252200188107210760) (lf 16913031292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 134702591025317) (lf 1035951068926492768) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853147) (lf 9372081002112122585152) (lf 14832853147) (lf 14832853147)) (node (lf 136905641107641) (lf 1343524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521223348365) (lf 878294296917508126) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389140533) (lf 123156980039726) (lf 8389140533) (lf 8389140533)) (node (lf 70925010214945) (lf 8560280116893024223240) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590849) (lf 130855172161606) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 878307492130979886) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1044953874766045382) (lf 9150359765465805717532) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500509225) (lf 118756785979406) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 102815948431523) (lf 1116999922857476160) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287348821) (lf 8412670153098246389800) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248886993) (lf 120956614574106) (lf 17248886993) (lf 17248886993))) (node (node (lf 7969714099905612644488) (lf 878307490654584856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564823) (lf 1135033559263707238) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 9372081032898448162936) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 120957688315946) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 1026907585788018718) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 125357211287616) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474265) (lf 5903651734897633214476) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224751809) (lf 127558113624156) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 125905692565637) (lf 954862086377865268) (lf 125905692565637) (lf 125905692565637)) (node (lf 761869) (lf 7379535384781250838556) (lf 761869) (lf 761869)) (node (lf 136904835670185) (lf 8117261028144852451348) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525703317) (lf 13087473688) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 1117002671837872200) (lf 7315234853) (lf 7315234853)) (node (lf 66526426767385) (lf 9371909854331165917228) (lf 66526426767385) (lf 66526426767385)) (node (lf 137455329886418) (lf 8707854079378573721626) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 6862900449933387776138) (lf 1135014318682636312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 86871887822876) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255452702) (lf 84671522357256) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 139104664527069) (lf 8707908131370195288106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218043535) (lf 878304193193394216) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705568800) (lf 139652339056726) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772459235) (lf 9445453618654073847820) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 8560262142076933308496) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261243017) (lf 3277145) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419427) (lf 864793392365174842) (lf 11745419427) (lf 11745419427)) (node (lf 102762974726248130400632852) (lf 9150539909450900865052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980484331) (lf 1212436) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268893319) (lf 13087801408) (lf 10268893319) (lf 10268893319)) (node (lf 96218744414351) (lf 1144030862913814612) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762026697) (lf 9298167918430513791028) (lf 136903762026697) (lf 136903762026697)) (node (lf 16980549861) (lf 120957017227296) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888187405) (lf 954848892238331932) (lf 18143888187405) (lf 18143888187405)) (node (lf 137451705688234) (lf 105563719991326) (lf 137451705688234) (lf 137451705688234)) (node (lf 70925010329693) (lf 127552476479496) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 122059750096976) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53330676293661) (lf 1134999474403246120) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468220762355195910) (lf 8265042148516679974936) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 134705812644005) (lf 120955675049996) (lf 134705812644005) (lf 134705812644005)) (lf 3277077))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 810742500255236140) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007083520135) (lf 8265105198911463276568) (lf 127007083520135) (lf 127007083520135)) (node (lf 1099008066820260004) (lf 8117459182130410602508) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900812294652502150) (lf 3244383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8486285992611741450374) (lf 954870335869190202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510330785941) (lf 8412724189696705167388) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127590573) (lf 122055723565076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 14362435670) (lf 14429708439) (lf 14429708439)) (node (lf 131403384938639) (lf 1026938375871692886) (lf 131403384938639) (lf 131403384938639)) (node (lf 136904298930329) (lf 9298167921729048674362) (lf 136904298930329) (lf 136904298930329)) (node (lf 16443416757) (lf 8117540257918819696672) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241394717) (lf 1008913529384468508) (lf 6241394717) (lf 6241394717)) (node (lf 4362559533) (lf 136350046027806) (lf 4362559533) (lf 4362559533)) (node (lf 70925010329681) (lf 127552476479496) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153061709118423230) (lf 130856380121176) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 1035922481624170540) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 8264898035527627112476) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071983720075411622) (lf 84671925010446) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 148437157003279) (lf 3424615) (lf 148437157003279) (lf 148437157003279)) (node (lf 1044936279962468488) (lf 954868683447631936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311441748167) (lf 6862999530218191224862) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773452463) (lf 87971265249306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507017) (lf 878288798956634136) (lf 119307280507017) (lf 119307280507017)) (node (lf 1098979476296204436) (lf 1135030264486920288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16846119067) (lf 9298276015816687157320) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410180837560) (lf 127554355527716) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8117288054694580748428) (lf 878300893987373086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389042205) (lf 138550545711156) (lf 8389042205) (lf 8389042205)) (node (lf 123710025212121) (lf 78074720927756) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304359002361) (lf 127557308317776) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063587) (lf 1008913530592428078) (lf 99517145063587) (lf 99517145063587)) (node (lf 1044953874766045320) (lf 7895990175650529263644) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16712016103) (lf 129751902421006) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 8633913991695816810634) (lf 954873081494143048) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 66526426882121) (lf 9150620980841263448104) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753327947984) (lf 114359544709146) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1269787) (lf 963853892469833752) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1135043458626453624) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 5460875831733246869512) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 114360618450986) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 1134993976845107230) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575599) (lf 116561655005256) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 7969687071156861091852) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249018049) (lf 140752387571806) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15034097864) (lf 9297996768450533867548) (lf 15034097864) (lf 15034097864)) (node (lf 16040943843) (lf 8117288049742616723476) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822122132367603810436) (lf 11275427880) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130303739125901) (lf 963886877818667092) (lf 130303739125901) (lf 130303739125901)) (node (lf 136903762043093) (lf 8265006131814288850990) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121131061) (lf 7969759139746015428640) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 756690508633669660) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 105563585773596) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 8781370829800298774536) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703836) (lf 1802332) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627843104910) (lf 954855489308098600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620231119008) (lf 138553766936676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930430971941) (lf 7969759128750899150860) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326217) (lf 8560289163674697580624) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 864785695783780396) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035937878814244998) (lf 6346391615862070296604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208364209916567371814) (lf 8191327223218675843084) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1269899) (lf 3375457) (lf 1269899) (lf 1269899)) (node (lf 10920940896786378440740) (lf 1008913531397734458) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1098999269854716114) (lf 9371954881531346681884) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 201219084509286) (lf 114359142055956) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 18143619751945) (lf 15301959780) (lf 18143619751945) (lf 18143619751945)) (node (lf 1071961176664260750) (lf 1117010368419266646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9150593986187843240088) (lf 8412724209487914467392) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 13872528070710125199448) (lf 9445705831228323332128) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 6241361933) (lf 1116978478823964700) (lf 6241361933) (lf 6241361933)) (node (lf 3959857181) (lf 105564391079976) (lf 3959857181) (lf 3959857181)) (node (lf 70925010313305) (lf 7969885227341442498568) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023841401) (lf 129757942218856) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1135001673426501676) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906183) (lf 9297915703657241051164) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273498665) (lf 87970459942926) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95668115988618) (lf 3260783) (lf 95668115988618) (lf 95668115988618)) (node (lf 10994520702001000833058) (lf 1008911878976176192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 122609976631495) (lf 7379481348182792060968) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040960209) (lf 90170288537626) (lf 16040960209) (lf 16040960209))) (node (node (lf 101715094446217) (lf 783709907374686232) (lf 101715094446217) (lf 101715094446217)) (node (lf 516135) (lf 1035953271707844708) (lf 516135) (lf 516135)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 120957285662756) (lf 8523849851) (lf 8523849851))) (node (node (lf 990879889489035404) (lf 878307491057238046) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 5903624713299868942348) (lf 123710025179345) (lf 123710025179345)) (node (lf 17249067257) (lf 120960775323736) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794187) (lf 9297942725255005323292) (lf 1794187) (lf 1794187)) (node (lf 15638241481) (lf 8191345238716696985614) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980840616371656237074) (lf 3359103) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3020251173) (lf 1008916277022687304) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769429) (lf 7084387488397454164012) (lf 66526963769429) (lf 66526963769429)) (node (lf 811091) (lf 127553684439066) (lf 811091) (lf 811091))) (node (node (lf 1270046982769180699) (lf 1026904287253135384) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362543129) (lf 1144052856904466556) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 6051198663690790535176) (lf 1826911) (lf 1826911)) (node (lf 8389501021) (lf 129753781469226) (lf 8389501021) (lf 8389501021))) (node (node (lf 122606352326807) (lf 774711504212951080) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325087) (lf 136352864600136) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005191888) (lf 9445426597056309575692) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195139) (lf 130857722298476) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154452519) (lf 1035935128759353396) (lf 3154452519) (lf 3154452519)) (node (lf 14698602707) (lf 8412616103305648078876) (lf 14698602707) (lf 14698602707)) (node (lf 16846250155) (lf 90169885884436) (lf 16846250155) (lf 16846250155))) (node (node (lf 7822230220957885309060) (lf 11678081070) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 129753983303820) (lf 1026937272601968724) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709622509721) (lf 7084387492795500675124) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564565) (lf 114359947362336) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521691) (lf 810733704162213916) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 93467615510536) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14093889002893577404510) (lf 1949806) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 18144022470681) (lf 1008898684836642856) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630403) (lf 6420169582758764707864) (lf 1630403) (lf 1630403)) (node (lf 13134604255219359170596) (lf 120955675049996) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244303) (lf 9445723876413158424664) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 954857688331354156) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 8264852999531353325596) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 8560289126291302236172) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774704907278172292) (lf 3539297) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 128104447402149) (lf 1116994971498381370) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269854716052) (lf 9150620974244193681436) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16040943847) (lf 129752305074196) (lf 16040943847) (lf 16040943847))) (node (node (lf 84628054144109948558278664) (lf 16644137080) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3557072917) (lf 1144031966183538774) (lf 3557072917) (lf 3557072917)) (node (lf 14967087323) (lf 9371954901322555981888) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070709319761976) (lf 8560289137286418513952) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86322065875085) (lf 1144000076588236828) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389091357) (lf 102266124582956) (lf 8389091357) (lf 8389091357)) (node (lf 70925010280529) (lf 8560226073697495678984) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023808577) (lf 122059079008326) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 810743599766863918) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013001) (lf 7822194192156302082076) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500738633) (lf 1163278) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 1035933476740448320) (lf 96218878664867) (lf 96218878664867)) (node (lf 999917878962077846) (lf 8412616109902717845544) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17248919785) (lf 108861986488346) (lf 17248919785) (lf 17248919785))) (node (node (lf 119309428072601) (lf 837753102903230488) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515687) (lf 1144039659006836836) (lf 1515687) (lf 1515687)) (node (lf 123709890977949) (lf 9372063005305799114848) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 1392682) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165847) (lf 963877533244899358) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523358271) (lf 139650460008506) (lf 8523358271) (lf 8523358271)) (node (lf 123710025113761) (lf 8117234002149041668108) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358772929) (lf 130856380121176) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 893009) (lf 7896017197248293535772) (lf 893009) (lf 893009)) (node (lf 16712016073) (lf 84672327663636) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 1035937874786959432) (lf 7315234859) (lf 7315234859)) (node (lf 66526426865689) (lf 9371810775139363586092) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056419) (lf 8117540254620284813338) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 1116976279800709144) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 109961363914776) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 8117233999950018412552) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 8781623050071129653290) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87421577519247) (lf 810740301231980584) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 123159530176596) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 7969714092754625363980) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 8191345269503022563398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325703) (lf 3473751) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745435815) (lf 1135014320561684532) (lf 11745435815) (lf 11745435815)) (node (lf 1744981) (lf 8265096193911231774748) (lf 1744981) (lf 1744981)) (node (lf 68726792429613) (lf 93468420816916) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838725143) (lf 12483387450) (lf 5838725143) (lf 5838725143)) (node (lf 25841409253391) (lf 1117009268907638868) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622493385) (lf 7896071253637961613364) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712114405) (lf 108862389141536) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378253) (lf 878307490923020316) (lf 1946378253) (lf 1946378253)) (node (lf 105015911211163) (lf 138548935098396) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915530088606) (lf 108860778528776) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14093884496544365527102) (lf 127556637229126) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528793625) (lf 1035920282600914984) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687899719) (lf 7084387477402337886232) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 108861046964236) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178773) (lf 8560289170271767347292) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079196) (lf 1008900883859898412) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259986953) (lf 6346436651858344083484) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166999238) (lf 81373390077966) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 774704907278172292) (lf 3457381) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 128104447385737) (lf 1144016569262653498) (lf 128104447385737) (lf 128104447385737)) (node (lf 12617996333166656897046) (lf 6641602572536254922782) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16040911023) (lf 8560280123490093989908) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054252200188107194376) (lf 17046790270) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702322458773) (lf 1035951072684589152) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070931) (lf 9371909869724328706120) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185305) (lf 108862657576996) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682645) (lf 878296495940796446) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140525) (lf 102266661453876) (lf 8389140525) (lf 8389140525)) (node (lf 106390194929471084095537232) (lf 8560289124092278980616) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926889394241) (lf 140750776959046) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 954858787842981934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 972891882211819656) (lf 9297933718055750565916) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13282128667113555558440) (lf 122055320911886) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 945840594210685075) (lf 3424633) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 129205167038635) (lf 1135012668542779456) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882133) (lf 8412679160297501147176) (lf 66526426882133) (lf 66526426882133)) (node (lf 140753462198504) (lf 122056126218266) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7969822190145161576596) (lf 900803497686532120) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1368215) (lf 1135033563021803622) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 5460866824533992112136) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 122057199960106) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882882575) (lf 1035914785042776094) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 126456722931776) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961569) (lf 84671790792716) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050849) (lf 129757136912476) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 954870335466537012) (lf 125906229436549) (lf 125906229436549)) (node (lf 892941) (lf 7822257242551085383708) (lf 892941) (lf 892941)) (node (lf 16040960235) (lf 9445426601454356086804) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 10470121500) (lf 99516071190661) (lf 99516071190661)) (node (lf 59926403915789) (lf 1135017066589290568) (lf 59926403915789) (lf 59926403915789)) (node (lf 103972048137830297584074776) (lf 9371954890327439704108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 9445777885523826507802) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 1143997877564981272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 92369446043676) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 84671522357256) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345131228) (lf 9445777894319919530026) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122608365592719) (lf 864783496760524840) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744801) (lf 126458870415456) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772475619) (lf 90169349013516) (lf 15772475619) (lf 15772475619)) (node (lf 3178761) (lf 9445705857616602398800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 756688309476966532) (lf 3244381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503515811) (lf 878307492936286266) (lf 15503515811) (lf 15503515811)) (node (lf 12544308436063486623764) (lf 9298113862040845713436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104127639725) (lf 108861583835156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429659287) (lf 13422911560) (lf 14429659287) (lf 14429659287)) (node (lf 131403384971431) (lf 1144030866671910996) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307448473) (lf 7822284280641524072506) (lf 119311307448473) (lf 119311307448473)) (node (lf 16980549845) (lf 122056528871456) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830101) (lf 954870333855924252) (lf 2214830101) (lf 2214830101)) (node (lf 137451705688218) (lf 109961766567966) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690051105) (lf 129751499767816) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 127557308317776) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293657) (lf 1135014319756378152) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468229558448218118) (lf 7896161310237346398232) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 134706081079461) (lf 122055186694156) (lf 134706081079461) (lf 134706081079461)) (lf 3326229))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 878300894926897196) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023044231) (lf 9150548914451132366872) (lf 127008023044231) (lf 127008023044231)) (node (lf 1099008067021611172) (lf 7969930265536739541004) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 900812294652502148) (lf 3277151) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1384489) (lf 963872584167505978) (lf 1384489) (lf 1384489)) (node (lf 134705007239381) (lf 8486511165991677591580) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135037413930598572) (lf 127553281785876) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (node (lf 855780147877691534) (lf 1035945571368353878) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136903761928345) (lf 9298059838636526469184) (lf 136903761928345) (lf 136903761928345)) (node (lf 9298276040562678857908) (lf 8191327234213792120864) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946329101) (lf 1026927927893983260) (lf 1946329101) (lf 1946329101)) (node (lf 4362559517) (lf 138549069316126) (lf 4362559517) (lf 4362559517)) (node (lf 53332689952801) (lf 129751499767816) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153061708313116862) (lf 129757136912476) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597579) (lf 3195179) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 1035935128222482476) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 8412471988117571960860) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 84671925010446) (lf 1908841) (lf 1908841))) (node (node (lf 1215997190170861574) (lf 3457383) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1044936279962452104) (lf 954870336271843392) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122610110881991) (lf 7084360459103108497438) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144045712696983726) (lf 7969714100451206758426) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954912905) (lf 756688309610414104) (lf 88520954912905) (lf 88520954912905)) (node (lf 134152566636692) (lf 1144037459983581280) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 1121530463204868280) (lf 129753378816036) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 990879889489084564) (lf 837756401438113822) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8388976669) (lf 139650057355316) (lf 8388976669) (lf 8388976669)) (node (lf 123710025212113) (lf 7969633027961332547596) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249067261) (lf 129756331606096) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 1026927929101942830) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794243) (lf 8264925057125391384604) (lf 1794243) (lf 1794243)) (node (lf 15638257865) (lf 8117540248023215046670) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 8633913990596238000266) (lf 954873085252239432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106505241) (lf 6862999537914772619308) (lf 48934106505241) (lf 48934106505241)) (node (lf 958563) (lf 118757591285786) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 1144050654123114616) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520860) (lf 8559928836122088685576) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492573) (lf 120957688315946) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014166282395) (lf 1135014319085289502) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 117661166649416) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 8117261023746805940236) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956119745) (lf 129757942218856) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1026919680415924276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728595) (lf 9371783744745506291740) (lf 1728595) (lf 1728595)) (node (lf 16846282987) (lf 8191075026037589147668) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309074) (lf 13087604776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 130303739076749) (lf 963886881576763476) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441764505) (lf 8265096203806836424750) (lf 119311441764505) (lf 119311441764505)) (node (lf 8389566565) (lf 8191120068630932701216) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 774704907143184412) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 109961632350236) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 90169080578056) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609204256988) (lf 1818718) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8191210140627843072142) (lf 954870334661230632) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140750441922720) (lf 138555109113976) (lf 140750441922720) (lf 140750441922720)) (node (lf 13134604257418583777378) (lf 1146892) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3195149) (lf 9445732879214366670928) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1161947396767268868) (lf 3293467) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 123708011454623) (lf 878307491996762156) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035945575395639430) (lf 6420178592157042720796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208337187768711561254) (lf 8560262104693537964044) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 1400971) (lf 3440993) (lf 1400971) (lf 1400971)) (node (lf 89464347826474012186542088) (lf 1026927929907249210) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 990910679573217428) (lf 9150611967044938924060) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 201218077802542) (lf 118757188632596) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 48930482233365) (lf 15302418532) (lf 48930482233365) (lf 48930482233365)) (node (lf 1071961176664227982) (lf 1135024763170685014) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9150562459341049888920) (lf 8486511185782886891584) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13872528070710125199416) (lf 8191345248612301635616) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 88521223397525) (lf 1116999920441557020) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389091381) (lf 109962437656616) (lf 8389091381) (lf 8389091381)) (node (lf 53332555800609) (lf 8560181037701221892104) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023841377) (lf 114362497499206) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1135014320024813612) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 6420241642551826022428) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755017) (lf 7969714093854136991758) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1342097980676988962) (lf 1008913531800387648) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 999917878962176198) (lf 7379535391378320605224) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 17248936169) (lf 93468823470106) (lf 17248936169) (lf 17248936169))) (node (node (lf 119307280490633) (lf 878297595049787416) (lf 119307280490633) (lf 119307280490633)) (node (lf 516119) (lf 1117018065000661092) (lf 516119) (lf 516119)) (node (lf 68725718556701) (lf 9371954913417183887446) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 127554355527716) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 900806796221415454) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 123157785346106) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490649) (lf 6051198665889813790732) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358969537) (lf 122060286967896) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 837768496066019380) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925259) (lf 9371729701549977747484) (lf 1925259) (lf 1925259)) (node (lf 15638241449) (lf 5903651739295679725588) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 24741897609229) (lf 1008916280780783688) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332377) (lf 9297996777246626889772) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056437) (lf 129752707727386) (lf 2056437) (lf 2056437))) (node (node (lf 1270046982634954770) (lf 1026927927625547800) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8120705081) (lf 85772107743256) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 81372987424776) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768237) (lf 130853293113386) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014166282383) (lf 878296496611885096) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325179) (lf 138551887888456) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005126304) (lf 6051252709085342334988) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227907) (lf 140753461313646) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6912548903) (lf 1116991672963498036) (lf 6912548903) (lf 6912548903)) (node (lf 14430134419) (lf 8486403079600620503068) (lf 14430134419) (lf 14430134419)) (node (lf 9224444023324234498218) (lf 8117306064141126238228) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 1062944631225090188) (lf 1026937276360065108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043081) (lf 8264979113515059462196) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564533) (lf 118757993938976) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 837755301926486044) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959775259) (lf 125354795368476) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708973726) (lf 93467615510536) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 14093889002893577404478) (lf 2097280) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 35736342749213) (lf 1008913530189774888) (lf 35736342749213) (lf 35736342749213)) (node (lf 1728707) (lf 6641530511643681980440) (lf 1728707) (lf 1728707)) (node (lf 13134604257418382426148) (lf 122055186694156) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260687) (lf 8560289168072744091736) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 954870334929666092) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453641) (lf 8412426952121298173980) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 8707863078881247084556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 85771370446980) (lf 3375461) (lf 85771370446980) (lf 85771370446980)) (node (lf 128104447402121) (lf 1116999922454822970) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 9298275991627431346204) (lf 1761367) (lf 1761367)) (node (lf 17114718443) (lf 130851816718356) (lf 17114718443) (lf 17114718443))) (node (node (lf 84628054252200188107210772) (lf 16644595832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363716797751741415444) (lf 1026943869671735392) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832853203) (lf 9298276011418640646208) (lf 14832853203) (lf 14832853203)) (node (lf 141303956283609) (lf 9445795903220870905888) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506572230805) (lf 1144021518205829148) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362510381) (lf 138550008840236) (lf 4362510381) (lf 4362510381)) (node (lf 53332287299617) (lf 8781623031379431981064) (lf 53332287299617) (lf 53332287299617)) (node (lf 70927023611969) (lf 127556637229126) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 878300895061114926) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 8264916049926136627228) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738601) (lf 108861181181966) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 102816082665643) (lf 1035935129564659776) (lf 102816082665643) (lf 102816082665643)) (node (lf 999917328870719638) (lf 8486403086197690269736) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 15906709713) (lf 114359544709146) (lf 15906709713) (lf 15906709713))) (node (node (lf 119309428007049) (lf 878304192119652376) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515671) (lf 1144039662764933220) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 9372081019704308629600) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 114360618450986) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165839) (lf 1008893187278503966) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 109964048269376) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 8191020978444014092300) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249050873) (lf 140751984918616) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 900818890849321012) (lf 99517413499013) (lf 99517413499013)) (node (lf 663565) (lf 9297969746852769595420) (lf 663565) (lf 663565)) (node (lf 16712016041) (lf 7674539170375017906196) (lf 16712016041) (lf 16712016041))) (node (node (lf 86321931657349) (lf 3178881) (lf 86321931657349) (lf 86321931657349)) (node (lf 59926403964941) (lf 1035937878545055816) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769417) (lf 9298113870836938735660) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 8191327230915257237530) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 1116999920173121560) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 116558433779736) (lf 12953526453) (lf 12953526453)) (node (lf 1576329145255452758) (lf 8191020976244990836744) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304224719069) (lf 9445705836725881471018) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 8117288045344570212364) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 8117540284307098763344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 3490135) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766215) (lf 1144013270727770164) (lf 11342766215) (lf 11342766215)) (node (lf 51133264076821) (lf 8412670146501176623132) (lf 51133264076821) (lf 51133264076821)) (node (lf 1639378441399468076) (lf 8117333085738890510356) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10268893331) (lf 13087752250) (lf 10268893331) (lf 10268893331)) (node (lf 61026049810447) (lf 1135023663659057236) (lf 61026049810447) (lf 61026049810447)) (node (lf 136904298930389) (lf 8265006135112823734324) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712114389) (lf 114359947362336) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069837) (lf 900805696709787676) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260044443) (lf 139648446742556) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690051161) (lf 114358336749576) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358985951) (lf 118761215164496) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53330676293663) (lf 1035935127954047016) (lf 53330676293663) (lf 53330676293663)) (node (lf 47833655336967) (lf 9298023787849274884120) (lf 47833655336967) (lf 47833655336967)) (node (lf 134706081112293) (lf 114358605185036) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195157) (lf 9445732885811436437596) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 1008913530458210348) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57730333810761) (lf 6862945485923151052828) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071984270166999206) (lf 7969660050658608447502) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (node (lf 828755251310133384) (lf 1144021520219095098) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12617969311018801217558) (lf 7895981169550786134046) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17114718383) (lf 8560289130689348747284) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (node (lf 101167217803412) (lf 1117015862219309152) (lf 101167217803412) (lf 101167217803412)) (node (lf 16846151899) (lf 8486529204579442917448) (lf 16846151899) (lf 16846151899)) (node (lf 136904835801273) (lf 114360215797796) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682637) (lf 783713205909569566) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140509) (lf 105565196386356) (lf 8389140509) (lf 8389140509)) (node (lf 106390194929471084095537184) (lf 8781650052977196253192) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926620958785) (lf 118761215164496) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 954870335063883822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249747592) (lf 9371720694350722990108) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196222757233557544) (lf 114358739402766) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 1135014321366990912) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106603545) (lf 8412724196293774934056) (lf 48934106603545) (lf 48934106603545)) (node (lf 130857723298000) (lf 127553684439066) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7969822186296669536392) (lf 900827138058944536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954029718) (lf 1144040758518464614) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218653) (lf 5682227753418909384712) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 127554758180906) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614550798358) (lf 1035935127282958366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 136352327729216) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 84671790792716) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050817) (lf 130856648556636) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 963869285632622644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 8264979100320919928860) (lf 1712209) (lf 1712209)) (node (lf 15906726115) (lf 87970862596116) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 13087506460) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234829) (lf 1135017070347386952) (lf 7315234829) (lf 7315234829)) (node (lf 103972048137830297449857048) (lf 9298276000423524368428) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389599349) (lf 6272631663363885400096) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539944263818) (lf 1144021517937393688) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 94568469331996) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 8117261021547782684680) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975724) (lf 1622086) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7010483411371519295630) (lf 878307491728326696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695649) (lf 136354475212896) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 90169349013516) (lf 15504007331) (lf 15504007331)) (node (lf 3211529) (lf 8191345275000580702288) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900803497552822404) (lf 3342685) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745419399) (lf 900822189384204346) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262711230484) (lf 9371900838335818137628) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16980484325) (lf 114359142055956) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671546515) (lf 13423370312) (lf 10671546515) (lf 10671546515)) (node (lf 105015105904783) (lf 1008923973604081750) (lf 105015105904783) (lf 105015105904783)) (node (lf 136903762026649) (lf 7896071256936496496698) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980549813) (lf 127554087092256) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521685) (lf 963856091493089308) (lf 51129505521685) (lf 51129505521685)) (node (lf 137451504222362) (lf 116558836432926) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332690018385) (lf 108860778528776) (lf 53332690018385) (lf 53332690018385)) (node (lf 140203773386943) (lf 120960775323736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756950164884652056) (lf 1144006673658003496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1468229559387742214) (lf 8265096191712208519192) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1099008067021611234) (lf 127552744914956) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3375385))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 837764098019508268) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575462789314) (lf 9150593950447406153752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 8191291194421656813580) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 963877535123947578) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510599237781) (lf 9150593952646429409308) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 15033524320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071961176664260774) (lf 1035945575126450262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9150593986187843240136) (lf 9298113881832055013440) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2039929) (lf 8560262115688654241824) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 1035913685531148316) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140539) (lf 139648580960286) (lf 8389140539) (lf 8389140539)) (node (lf 70925010329633) (lf 140746616209416) (lf 70925010329633) (lf 70925010329633)) (node (lf 1148555359906676926) (lf 127558247841886) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 1116987274916986924) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 8486258964412544385052) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 7969687072256372719630) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86871016292486) (lf 3309929) (lf 86871016292486) (lf 86871016292486)) (node (lf 1400875) (lf 963875882702389312) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 8264952079822667284510) (lf 122610110881943) (lf 122610110881943)) (node (lf 16040960233) (lf 8117288053041151606810) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715631349909) (lf 878294296514854936) (lf 101715631349909) (lf 101715631349909)) (node (lf 466983) (lf 1144037463741677664) (lf 466983) (lf 466983)) (node (lf 68725987057749) (lf 9150548947436481200212) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058409375531192) (lf 108862657576996) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 990879889489084556) (lf 878304192522305566) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11658630516849915559964) (lf 105565599039546) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 141302345490653) (lf 8117206980551277395980) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002337) (lf 130855843250256) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074183301) (lf 3244349) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1035923581135798318) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925315) (lf 8412499009715336232988) (lf 1925315) (lf 1925315)) (node (lf 15638257833) (lf 8191327224318187470862) (lf 15638257833) (lf 15638257833))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8633913991695749628042) (lf 963880280748900424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 7084360466799689891884) (lf 66526426882073) (lf 66526426882073)) (node (lf 958547) (lf 120956614574106) (lf 958547) (lf 958547))) (node (node (lf 10404224882845128286226) (lf 1008889888743620632) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 1144050657881211000) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 5682263782215928414216) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067565) (lf 122057199960106) (lf 8658067565) (lf 8658067565))) (node (node (lf 122606352326811) (lf 1144001176099864606) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114341567) (lf 123158724870216) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441441) (lf 8191048000041778364428) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248821441) (lf 130857453863016) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 1026927929504596020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5839167571) (lf 9298023790048298139676) (lf 5839167571) (lf 5839167571)) (node (lf 16040943787) (lf 8781370836397368541204) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230218758660702340) (lf 11543863340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 95119165653132) (lf 1008922874092453972) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709622509769) (lf 9298113871936450363438) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566549) (lf 8781415878990712094752) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 878296495806578716) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 116558702215196) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 90169080578056) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 1900648) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 963862688562855976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119008) (lf 139654620758136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 107598678076773038304280612) (lf 108861046964236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 8191345279398627213400) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 900814492802809900) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 7822131141761518780444) (lf 1646665) (lf 1646665)) (node (lf 131407277777123) (lf 9445705820233207054348) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 10920940896786378440712) (lf 1035930178205564986) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1098997070630109332) (lf 9298185919634883772444) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 201219084509230) (lf 120956211920916) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 48929945329673) (lf 15436177510) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9150593986187843141784) (lf 9150593972437638709312) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872528070710125068344) (lf 8560280130087163756576) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 88521223397517) (lf 1134992877333479452) (lf 88521223397517) (lf 88521223397517)) (node (lf 3959791645) (lf 125355600674856) (lf 3959791645) (lf 3959791645)) (node (lf 70925010313297) (lf 8781541966586139164680) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 118760544075846) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1144008872681259052) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 6862963500321660567580) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 90169483231246) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 1342104577746755618) (lf 1026926277485690944) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 999917878962176150) (lf 9297996775047603634216) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16040927441) (lf 8781415875692177211418) (lf 16040927441) (lf 16040927441))) (node (node (lf 101715631349897) (lf 810731505138958360) (lf 101715631349897) (lf 101715631349897)) (node (lf 1396149973103722518) (lf 1135032459752079460) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492374438441811996) (lf 9371981940512506298464) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114833147) (lf 129753378816036) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022454287) (lf 954849991749959710) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 136351925076026) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179297) (lf 81373255860236) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249067233) (lf 127557845188696) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 125905692598437) (lf 878304193998700596) (lf 125905692598437) (lf 125905692598437)) (node (lf 128657491771530) (lf 6862999529118679597084) (lf 128657491771530) (lf 128657491771530)) (node (lf 136904835899593) (lf 6051225691885624573972) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371656237060) (lf 3408255) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 59926403964965) (lf 1026930675532202056) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426865737) (lf 9150449846254446313516) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007267) (lf 8117459189826991996954) (lf 2007267) (lf 2007267))) (node (node (lf 87421711769747) (lf 1035911486507892760) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 95667712540696) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 81372987424776) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 140748897910826) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606352326799) (lf 783718703467708456) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819226783) (lf 139651399532616) (lf 12819226783) (lf 12819226783)) (node (lf 9445746397715736690848) (lf 87970325725196) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6912598055) (lf 1116999922052169780) (lf 6912598055) (lf 6912598055)) (node (lf 14698569875) (lf 9150485866255372320796) (lf 14698569875) (lf 14698569875)) (node (lf 1941613) (lf 8191093040436098662420) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 12080734260) (lf 2080579607) (lf 2080579607)) (node (lf 129753983254668) (lf 1035944471856726100) (lf 129753983254668) (lf 129753983254668)) (node (lf 119311441666201) (lf 9297996781644673400884) (lf 119311441666201) (lf 119311441666201)) (node (lf 7852433461) (lf 129753110380576) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946378261) (lf 878304192388087836) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 126454307012636) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 8781415865796572561416) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 14093889002893577273406) (lf 114362497499206) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 53328528793629) (lf 1026913083346157608) (lf 53328528793629) (lf 53328528793629)) (node (lf 1859779) (lf 8412471985918548705304) (lf 1859779) (lf 1859779)) (node (lf 13134604257418583777316) (lf 127552744914956) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3293455) (lf 8707863120662688940120) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505688) (lf 963864887586111532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 57730333745223) (lf 9297870667660967264284) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 9445732841830971326476) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 94567463469188) (lf 3391845) (lf 94567463469188) (lf 94567463469188)) (node (lf 101716168319113) (lf 1135009370007896122) (lf 101716168319113) (lf 101716168319113)) (node (lf 52232775721031) (lf 9372062967922403770396) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040943791) (lf 7969930269934786052116) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252196339615170568) (lf 16912572540) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 1026943873429831776) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 9372062987713613070400) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238745) (lf 93469494558756) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506572230797) (lf 756691608145297438) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362510365) (lf 105564793733166) (lf 4362510365) (lf 4362510365)) (node (lf 70925010280481) (lf 8191345235418162102280) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926889590881) (lf 129755660517446) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 878304193596047406) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668906121) (lf 8412490002516081475612) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731139051561) (lf 114358739402766) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 1116998270033264704) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777753) (lf 9150485872852442087464) (lf 1777753) (lf 1777753)) (node (lf 17248919761) (lf 118757591285786) (lf 17248919761) (lf 17248919761))) (node (node (lf 6789122479188201341064) (lf 864774700667502616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564839) (lf 1117019164512288870) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 9150621013826612281444) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816747) (lf 118758665027626) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915351) (lf 1008913529518686238) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 123158187999296) (lf 4228341791) (lf 4228341791)) (node (lf 123709890961617) (lf 9445399575458545303564) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304224751841) (lf 122060555403356) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 900827139937992756) (lf 125906229502117) (lf 125906229502117)) (node (lf 893021) (lf 7084387479601361141788) (lf 893021) (lf 893021)) (node (lf 15638012073) (lf 7969687075554907602964) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339658901) (lf 10201686040) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020201997) (lf 1117002668079775816) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769369) (lf 8265105209906579554348) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859795) (lf 8191345245313766752282) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 1134990678310223896) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 138548666662936) (lf 12416622761) (lf 12416622761)) (node (lf 1576312652513853470) (lf 8559955857719852957704) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304224653533) (lf 8781650071668893925418) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 837761898996252712) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575969) (lf 123159664394326) (lf 8657575969) (lf 8657575969)) (node (lf 15504023779) (lf 8191075021639542636556) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8191327260602071187536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3227993) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503532199) (lf 1144021519816441908) (lf 15503532199) (lf 15503532199)) (node (lf 12544200349672429731860) (lf 8486457122796149047324) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 15906726117) (lf 8781415872393642328084) (lf 15906726117) (lf 15906726117))) (node (node (lf 10671562903) (lf 12886040640) (lf 10671562903) (lf 10671562903)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709622493337) (lf 9298023803242437673012) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712114357) (lf 118757993938976) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361947) (lf 900827138327379996) (lf 6241361947) (lf 6241361947)) (node (lf 104466155389082) (lf 102265185058846) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690051153) (lf 118756383326216) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 120960238452816) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342732825) (lf 1116999921246863400) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468229559387750471) (lf 9371810764144247308312) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 130307766132901) (lf 118756651761676) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 8781695136252470034526) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 1008911880453062808) (lf 1026915282369413164) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 48933703852041) (lf 7379454319987958022172) (lf 48933703852041) (lf 48933703852041)) (node (lf 1044962122311188646) (lf 8117234003248553295886) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 148436083138566) (lf 3359079) (lf 148436083138566) (lf 148436083138566)) (node (lf 1044936279962468516) (lf 900825487919087680) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12617996333166656798742) (lf 8264916051025648255006) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 131407411994799) (lf 6272613645666841002010) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307280507029) (lf 702645114081869848) (lf 119307280507029) (lf 119307280507029)) (node (lf 134152768102564) (lf 1117015865977405536) (lf 134152768102564) (lf 134152768102564)) (node (lf 14967070875) (lf 9150611991234194735176) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410180968664) (lf 120957285662756) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 121506572181645) (lf 878297595452440606) (lf 121506572181645) (lf 121506572181645)) (node (lf 3557138461) (lf 109963242962996) (lf 3557138461) (lf 3557138461)) (node (lf 106390194929471083827036192) (lf 5682236762817187397644) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 14167680482238421467232) (lf 120960238452816) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608580) (lf 963877534318641198) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1044953874296258696) (lf 6862972507520915324956) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257893) (lf 122055320911886) (lf 15638257893) (lf 15638257893))) (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (node (lf 6862972516324592599178) (lf 1144019867797536832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769431) (lf 8486529186987256873000) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753462198480) (lf 130852219371546) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7969822190145161576584) (lf 954846693215076376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 1144040762276560998) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 76974940848136) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 129753781469226) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550765582) (lf 1116979578335592478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 138551351017536) (lf 8523341855) (lf 8523341855)) (node (lf 123709890896033) (lf 7305604284502109274124) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224555201) (lf 127558247841886) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 963877534721294388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 184724396580936) (lf 8412553052910864777244) (lf 184724396580936) (lf 184724396580936)) (node (lf 16846266603) (lf 87970862596116) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136348821) (lf 10604339230) (lf 117110136348821) (lf 117110136348821)) (node (lf 95119232770189) (lf 1144024265844047944) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622509781) (lf 9372062976718496792620) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121131109) (lf 90170691190816) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618171440365453450) (lf 711654512359882780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 95667980976156) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 8559982879317617229832) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975708) (lf 1704016) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191075032088930599054) (lf 900812293779554344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624272032) (lf 138553498501216) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 93467883945996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227913) (lf 8560280156475442823248) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812293645844612) (lf 3162463) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15503581351) (lf 900827140340645946) (lf 15503581351) (lf 15503581351)) (node (lf 121510599237843) (lf 8265105201110486532124) (lf 121510599237843) (lf 121510599237843)) (node (lf 15906676909) (lf 118757188632596) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642899) (lf 14228217940) (lf 14429642899) (lf 14429642899)) (node (lf 131404458746027) (lf 1008923977362178134) (lf 131404458746027) (lf 131404458746027)) (node (lf 136904298930377) (lf 8265006138411358617658) (lf 136904298930377) (lf 136904298930377)) (node (lf 16443547861) (lf 129753110380576) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830093) (lf 963877533110681628) (lf 2214830093) (lf 2214830093)) (node (lf 1126004372998013082) (lf 117658348077086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 70925010329689) (lf 114358336749576) (lf 70925010329689) (lf 70925010329689)) (node (lf 1153061709118554334) (lf 122060286967896) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 87046201075363972919820312) (lf 1144021519011135528) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 127008023060679) (lf 9150539907251877609496) (lf 127008023060679) (lf 127008023060679)) (node (lf 1062977070778040484) (lf 129751768203276) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p29287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366657a879b15452c36538879b14a10c2e471905f0896006400886f30de21bd437b830b14b229745328a7109da13a4278808114aa29842a0892f00ce18dc2938d988617008c37b80110de6098c37a86f111c6417c225802100322c3427684e909e202042a080e70616425484fc93f15d62b0c11a8067213318dc6b45095a12a08d44a58b2f159e030c2938d5380ce354a84ad0951296255c49d85270c6e3cc284ac0c31cda352c293806715b542364ad878d12ad41ce01180190f021e0c34e8699094e41ca586c0230dee004437982630dea1bc436688e320be112c5718b01161a08d48468afd0a821e6c3c68527154e2c4479883c70c561e0434c8b04a11b1bcc58082350dea2b8c01186f70022098c01080190a0613fc073894301022b1c06180671a95355e4718361211a355c27190889aaf238c8468361066202340458d5715c62a8c2748ae70f361e5457a8af90e5e0dfc1c08a80a11b0d6c1b38361067e0cc4046808b096e24bc5288a5d09da13a452a8a6100ce1e6c3ca81fb14e229d408c872f0ffa0dfc3c087d9149a1a7441d83ad1466422e135832e9aaf0d846ab9089954e0e0484a4d57a0be238c84690892132030c010801106b60d9c073871906c2008c00c84ed0102422c54f80671aae18dc55790918bae18042fe867f04b9422e008801906ce13b404084e920be238c84690892132030c010835b01ce0cd4199833101160224012908b0da6187c30e88a703ce424434c9092a1232b2c84889b4a1271e6c3ca909b0e6a2d22846d089004200441ad836701ce0cd4198808b011242340f39092a1170cc4046808b06fe13a4845909b213b0e04544509b8f2a0e0454d508b8662422a84cc36706c20cc449b894f128613a484bc9471be21e544ad872f21171a643c05089804200441ad836701ce0d84198808d011642241c0908b212b0cc4046808b150a0dfc39d873516221e3c5865093803200444a78b051376030c276808115a642460338d42a11b0084008835b06ce039c00c908d129e2c1406184ed01022b4c847c0671a9d4236010801106b60d9c073836106620234045908907024234845c4e9211624cc6f8873506fd422e061908aa11b0cd4198844b011a022c0448a8506fe1cec2b585730b5e0772845c367066202340458019002213b42748081210e2b2c53e879506fe1cec56f508986ce0d8400c8011154e24dc27680c301022a7c843c0670c62355a842c27f0d361882841c6f10e4142061e3872f20ff351c3c1507d8302393283ac993145e0e3c54d4d5591fe235c010801111b6038c83a80c10b5e08346a188de820f008400c84a70396041a6a3c44b011602240128023003200442b68c03041207726a1c08b0112350c6aa81b91a8d41ee21b813101010c2e4a38b1514c22b2c11a830aa0f313c42b650778e5e1d7a83ac0c11a7541ce141833ca0e339340c08da8a0df35246d5816b1b6535260ba81671cc534ee04580871a8e35240b38d3aa0db1f54400506b8ad2079a834c73b0db1287e50f82330462299250fca1f046a280a792caaf0466282a6f8c94712ae1e6c49b4b4580ce235a16dcb451e7e0b6c6ef4b45859a0b3c6f84b4196822d143c78ab685ab3c946ed82d51e2d41963cd8b40a0bf417c8325067886e01fa832d06720ca0064008807b1ae1419600c80111226194c278904720c9419e00c891311c6190c329890f208e23ec03388d709e2240c1f98f5ca0cb01fc47d890f1206418e1f98d7ca0c3227c46687fca0bf190c489505d919a21b26b3c72f0f010c2e0338d6686130c2419b830aa03319843fc484b8336087a3fcc08d044e0b023b2c8ad0ff1181628c815a8bff1d9436687608bbb1cd41be43e981f611a425743d98df61d8a1d7c3af07b20cbc80c884a84f709ec2ee861c828317fc36786048273050419a813887cb0fa419883e4a0b71bfc2fe47b38f6641661e38782a0af0d8c1515055808a40d2829c19920a3021c0218094914f129420447cf8f9e229a04bc08705ca011404b504f86ba0a8c826c33707c1412e021819f012941261b08726a08f0fac205504586ca1c9a821cb45163a1e5455b456386ba0d8c10e44938d2a113c23585630e7212bc19c8782891b12343688492980f1b3436a848a854b09dc31042a185420ccc1524c0586ca1c92601c0f701ea15b4225802c97ff300c5ff8c050972301a820c0dd091d40fe1b38726a07b0d9c3924c0397f6300c25d8bfc97f712fc2658bfaa077022405450398bae187281bc6f30e3d408e4ef862f15a5288e511862f1395081e20d9022829f021c1f5805d081200b423180950152029c07e814f079e157c10381e0a06b021c04b4823918a208a819c1af2063013c04f502f88b23faa415c7cf105540b632d844ea05740341564825918e2092814c04b0141409e050900da01a2092812c51f089d408e026806aa0431bc4391501f80460054171809690a32314428501d9036231c3ee501b865e20bc80cc8cd1075405e02780a0a02b0a6c03f40d587a61cbc06a5013918a1f9a808c8c51009403e403900d918e1fa2447c891111d1e9e233849a81ab15843d3878281a3034406a802ca01709dc19e5009879a1cec1bd500786be083c09d5005876207d41ec46a38d46400e13f8622a00309dc30e4fff89de3fea7fec4ad096a03ec2884ffb81f612ba7fcc5d50c15) (q (ReplayFast.packedGroup 6 0x2964225850914aa0d9c31b87210de229c42a085271f7129f61b78495004a0064008850309fe0204204892f14aa019c6c68a69127620bc532493b8de6357c1998720905f18dc6c1436f8dee0d6c390410791c6417c011802100320044188836f0e421bcc37a8263020e140c27f80e70102427c417894b21422b3a417c23516722c6449d410780460c44008905f06de1c8437982630dea1bc436d86cd11c60c2c046808b14fa2b2c0838af50f1a2be41e3837f071a2a02083d05f11c60c2c1b787210db61bcc37886f500460c440088263159629f43668495003220bc597878d16660f1c3c087830d321a746a38283067a041c1f3482f8896150424a84b7046a2ce4417850515b61e3456f83c720fd20be11a83430622008400880e7105e255c8468527078e1e04798862b0d32253a417c0f101860c54736882f0af21f646b44acb80220c440108ae7162a08d459c8acb0a0a039c4a38b19818639aa53eca7d16320e645904b1994fa0d0c25b879b1b322cbc11a8b191be2141456d8b398c6e3cb258cc0f1018607ec18a8d5302291ffe46487fe94fb112c2a08aa315562abc55d82350a4e3caa1b7c8e306860c44185849520be112c04580890042004425b8331066a0d8438c836714fa13fc27c80e716322ce45518aab126e1bbc06180f1168a29e46a28abf06de1cbc3c1854b0ada1e9c0ee886d03d21f643fe811486df2a8c3778aab0896023404585411576149c74d8e591cea0dbc1434d45892a112c3b3854d077215ac1438e9c968b0234045837f0e6a1cec55d878d157d2ce624a80250042112c2388331168a2ce46a286d307022a2439a906916421e3c5924d45811a022c1bf909c967303c4199833106861254046808b03f61e5459c8d4b06fe366c6a28af89b3707ec07880c3022a426c3fe87830fb2152c6b4c86d0f4d352e07886d31ad2187c23380c307e2045424e905d0ff92ce63ca80250042112c2388d4b0da635a459c9069212535a66cc872f15f12ce63cd81fb0686030c08a909b0ffa1cbc3ec8b39152e20ec1368d689a970094010844b08e2113401186d90bbe1e6c6ab8916968b0094010844b08e211340118df1128e425c6cd4b19861612540128021089629f427c847109fe0d9c38c836111c60d0c82f844d0046006425b8b19081a2d146a58df1128e366e3ca895b0e5e1b642ef8d578cfa1d726a5c3310686023404580f11a962b9c6ab901b1b321e5408c8af90ffa1cbc3ec837f10762a046b4c3ad065d352e078808d0116119c37780c3022e1ff43ff87d90fa221b443387a708f20e042bc837715112d165518aab126e119c37780c301e2045c3fe87ff0fb21f4443688670f4e15e423c4b1994fa13e427f83670e320d8419a83330662238c1a183110616417c046808b0046004425b8b4504c62c64216861f0da60dfc6a58aa3126e2abc37780c301e208d408b83151aa7423c3ff4d4b8042004418880e7092a112c0458089212e428c2b581e72136112c24a856b15ce2c5459289b5018608d42a98e6e968b008c00890909633125401080110622039c19a83310046098c58c9097168a351634c833306621e04369861c968b112c04580890ad6079c6a2879515ce2d144da4d4595f2271c5a2c0c31a852c6601080110622039c5518937155e030c11a8d4a94fb0d9c1b0833306620c44185849511c6417c01280230032004425b80810812354c27a8b4501e229f40338d8d16322acc6af826321322aba58cc06700320094204833506660cc4225808b0112422c2b581e71a8a357c58c87951679357e2eb861e9a8b0c44011801104c6351431b8b330f2a2c526a2c08b011235146af8d9b1ad206e411a89b8a13308d484c508b86660cc41a1808d0116428c58c81fb0f36046459c87fd0e5e1f641bf878110762a3c34e83ad2116291a851c6990c41363631883f31b1929f6046808b153e2b2c3cd879515b62b7c397837f070229f25a2c4950032009420489371be2251c49d879512b61cbc3c08699129e18c41f98b451b19354e1858495003200441b3808106c2238c188905f0042039c2848d5311ad423e4648830a1130cd4198808b011207742d781e69aa7009424a801908120cc41a184b701e2354c5618aa300ce355c80d81190ffa1f6441d832f07660eb41d88af9150226bc2b090878e761e0a80dc3350662022c04481e903e207744d74d5784da09ac57790851475354e061908f11f50a1e1a18289050e406c18a4ae38fb220ec197430b91c6417c010801900220c2c390836706b6354c27a84e909fe039c5718a5d12862b1c04090a09aa7417c185872106b60d846a984ed210d354e82f830b0e42355c1ad836706c2238c00c80110102354c2719087a11229726a9c72106b60d9c010801101ce354c5308ae7128e42845654d538e420d9c284835b06c20cd4198808b0112354c8438a51125e1e540778a7520d62682843c01100421c841ad836701ce0d848438aa3126e2a7c850c0c3211d421e00880210e420d6c1b380e7066a0cc404580890f2a42840779087135e41ac57c50a18f2a0d9c198808d0116256c397837f070224ca84ac8cd113d421e07780c3210e423c56f50878e5e1e043c18569135a421c34c89ba9aa7008400880e70896022c0448df10a8203bc5868d990186354c55d89c30f2a079c2b48b489aa71e6c2938d53153d) (ReplayFast.packedGroup 6 0x1df434c85cd08c21aac823875b0da21bec25a850c907b0d441e883ab0e5e12dc3bf85ab0fa61c4445b87d910760cbc13588ea8fa7189436043b58d9628bc39784b706fe1e043c186870d321a742a5855d1cda0d4c4e583b50116021c4ed89d7139e265c4f983ad03e209bc197883b107a1f643e987fd102604540de80bd028a20fe0d188da8d9728bc39787b30b463c8c47187b30aba12dc72783c706fe152c3c086991cda272c1a98687076b12dc3658a47151e2c1413583b5065e20ec41f87d90faa22dc43a87110f4e18e457784f320451b2e317826d0e2222dc3ec883b10da227c197860b0d96126c54283b7136128ce5198a69149a09ac1da8f2b8c5e0cbc388883b1e4b233445b4f238db61d7a736c925124224ac4a7893312860d4413583b50c5e03cc197883b107e1f643ea88b710ea1c44363849a93fb27f47364edd86a23b72736c107122e1e6447b481f9166207a4fec9fd1cda239a74ec0c115b539b61e3837f122e0e444794a2f811602242b081de86ff0234045873b06fd288e05f8ada93fb0f1c34189f986aa0f824e5c0f101de26c2341c08d010e0bac04680870046004433f826305cd174e48385d30d06041c3cb8791139627f45178e6c939727e44e58a038d0217fa4fec1070f2e245c3978683020e1c1c4fe8e710a1527f64fe83c70e5e1e0434c85d30d06041c5118a031ce31bec3af4a23878e0d548394a038116021c01180210022039c2ff81a90d0219f43538a1312ca288c12e8a03143e03147384a0b818a14a40a28e5893fb041c3ce87910ba61a0c6b48a0b157e1a0439787608ba7041c4fe8ee50ba629e655f879d1649174e08389fd1ad21a0c39785d315560e545868a60917722f445d45d3820e35a4164808d01161e744ed85d314a20e242ee8a788ba70d44397844b096e1bf43ad866f0cfa3c9455786350dbe1c4445c87d1112e179c2e985d50db22acc34c87810efe0f4c250856c93fb1a0c4fe81069cdf39b4592878b164139b63cb87911691393e04680891d3936b64c0879113252c5604580871cda393c0ba8dac93fb022c043892f120e1e5c3c88e6f13f2275c4fe8b1503520e3c4b14e6f920e1e5c3c8892f1cde2a5c54d83c71e4539be48387970f2239bc79583c7122e3c8e1648023002217fc397867d0ebe1e0413086fd0d321a9c50f8f230c5e18d45944f2b871e264a737c91b010e022c0d48917162b0084008872f0ebe1bec37e80e694e31be43af4683820e1c1c2258021002229c42a185410a161a0c0cd80e70dfa39bc58a835507c60f1c6e6c9070f22246a58ac2c9004600447728b150f3a276c49b8abf0e5e21cc3ae89a90cfa07cc1308f251b992c5677282c9004600444f5894715562c9439788730eba26d433e81f104c22c541198dcc9cdf112c2a086fd07ca3b948358a1b1cde2c92341c1070e0e29c4285844b0a82150c04580871e56068483788e7011a021c17587591cea1a0a837cee520d62c94439821ca0d70234043802300221e746a58a0b0dfa1be43ac826305d93cae0838a711e55417e0f989a89e573cac3c88906a0371bf473a4f2b8896150479589069e6341b44604f2b811602342ee879d1e561b343978abf153639d41c48a749e57022c04685dd0592008c008901b0eb23cc433e8261064a3caa798ce75011602342ee8f30a037022c04685dd0eba1bf4798c8ef071223ca795ca7907122942538c107090e12145384ee58f221e4c5554e9d8d3a0c22538ce9d1dca39d44978f2b0f2e1e447988a70925f0234045892e9e630234045853f0bba37c4798896a94e302340458a7116920e241e38377152d3cc61c78a4c9e572a241c48a609dcb02340458d690a7e1774772808b011a17743ce8a79071e25c2772caab07062a2274ece9d120d3b761478ea98e223a7e40f88b3117d3a7622587970f22352c73a8e9d02c61514045808d0bba28bc397875d0d06281c1c58a028d070234043802300220b9c3418262945f02340438e9f145d39d61aa83209a9739d46a54e9d811a021c74e853f12ca3a7e34082ea9d3b02340438023002228ac17382eb0cfe098a74dc38b151139d63c8879d157e282c737c72f0d021d726f8c39f071225b26e6c08d010e37341688edc9b370aa474f4d99a11e22e26b4cd4b16421e645554d4b8f2e1e7455d4d4581ee2d161e981dc967303dc0f1c3c503b9077e0ef833903c52b2e565818715cf05c46dc4adb8116021c5738ada965f1be433e85fd0da61d6a439c3d310e52c66754836d1dc92c3637e875e909b1f5c4264adb8116021c56d4ae7a0de41c256dd06f1cb12b2e04580871baa398c0b68ea694fb16dc2a04a658bae17f2497c3c106ed21ce0458089020641aa185c3550e06008c008830a820f041c489430b863e0c8424385ff0cfa1a04130410791c6417c012801900220c2c24a810706de21cc27c84fd0dea13d42048a55125e02043908a6100ce0ccc1b08d8d14a229a43ca86210d3229d2439d05f06de041c18588e314fa298443986f30e420d845288b0d0f2a29d433e88a58e5e1d72439c36f14c2296424a80250042112c238844d004612dc5328acb0a0a24bc07888730e420cc41b08a51161a1e5453a872f0db21e0434c85de90e71b343788b0d14e21e3453a83c70f021e0c34386990a9629a43d3826d0c563fe443988b311492b2e1b78a6514c2))) (q (q (ReplayFast.packedGroup 6 0x1b343c190730ad90bb61438107065e08441768087011606821bfc3cd06fd0bb60458211011220bc0ef84eb0a0213dc25b80bd01ae04b417686e10dc62962176c5d301160bb44f189df13ce265c23380f310621f4443788b90f4e1274388841b1ab606c46b048318116021c43384790a4a069a176c5d311de20e40458087034e14941768315106220dc3e887d5117221ac38884790c72119c56342ed811a021c1178231046a20f4233847910ce1f4445c87110c72283c1768ace907b02340438a1705da2c0241cc08d010e2b0c31c871111721f444188315045e08c411a8a1315d60bb633f82ec905f084404580870b46069a3ebc7d71071174e1a8834713a50cbe197828709d6140427b85d3020d1f4e397877e8ec31cbc3bf86ab0eb5174e25b89030ba6238a0f6c1ed11ed174e47d88ff06a2119c37086390e2222e43e8886708f50ed64648866865f0a1c46d832f05ee168c04583b50ba605e475145d3811602240ef80871b72371c6cf81b511bd0ed6043816502da3742197c0250a0213ac00c8409010e16ec2e28131065e0ed42e9816d1bf1174e0458ec6876b022c0438171030e36fc6e0841511f50cbe0458087065e35040b88d3c865f061c0b68d5c85ef02f404580871596022c0438932850f0bdc143891a86173cc408b4287820e0a1c3c58916850f235c2e9882f0ffa0bdc08384b706a61f4c185901b065e07a410688ef0dc6238c46d891b11be02fc1df80ef050e04547988710865f20bc185901b0ba61ff4045808911b60cbc2d181df11de02fc1da88de865f174c41787fd11b60c2c80d876114460cba3b0c82f0616406c3e985d30ffa11cc279876100ce295451189748617174c41787fd0042004418580e08ffb14f4109891e861720bc2e9802100221ff4109830a8ffb20bc2e9802100222494185c30b01c51f4e0838353105e174c0108011096e1f4c3fe8925107a02f407080e3022e0d5426f83e3078a272a41ec5d3105e12dc08383530fa61ff4492808b0112406c41e811701da03bc4a581e312bd252e04580890032004456d8d3b0b4602040ef84e7139520f62e9882f096e041c1a987d30ffa249441e9089127f0f141f1493382f205940be8dc4907b0d4c25b88db017e268407781eb02311ff60f48213041a046c08c80bd01de406c4af80bf13411f4e41785d3003200443e9847307ca084c03d8d54876b07ac1da47d3905e174c41e87d30ffa249629e891e8ffb008400c801101c625e480d8a59017e01ec69d47d3907a1d84083882f05ee174c29c891f06a61ff44c987d30616288c53a47fd8a721ff448fc08b010e069a3fec30b09e620043ea88c106a612dc3fe896b12ea1b8c31c87108ffb137c279853910021f5446087fd0fb221b41a9808b0112008400884b7061603845118a5d14aa03c431c87110d8e247c24d854b03bd1d8641785d30116021c010801113c614e418581a70ec120f647185d3105e0bdc0838019002201ec10682130b5e16ec40087d511821ff43ec886d06a6008425b883d124a1c4431c88ff09e60c2c52a89ad12ea038405f8d42924b0834109802100221b1c36d86e3123e038c73a8a58923f12dc26f830b1396268452e8553093520f657c883d06161b8c53a483d896e20043ea88c10e22189431a883b965e2cca417c8f705ee041c408c79312351f4e05e84b709e6137c56f8b110c72019c07881170ffa20043ec87d510da230438886c70dbe127459983f3165e18fc59e47b38116021c0108011034e038a365c0870116068c3c9895b132607dc36542f78ba6041c17b89fc818303041da476192c6274c0708a228d972b2c56d432f94b23a744b542f78e5e12dc17b85bb0b5e1ecc3c1877f07560f341e983d10d0e1a6419787d30d961d8437e89a9134a0e044d047d3924a24ac49f894f06a209ac370862f0e2222dc3ec889f1ff2252c33e85fe8ec316ec197868703d2008400884b706a603bc36586fd0df2039c3b089cf13c627cc4f789d3018609bc2ea8627022a4184305476180461bf400886f904c61b6c1a98a330ec21be437e86db0116021c3408a1f03521f4c05f8b148d970cbc226844b004a008c010801900221d6c33e86a70bbe1b6423884e7010223ec471890b00ce20ba197c0250032004437d84f309be1d6c04084090d4e23ec48188e311ae243c0338d8c85ef1cbc36582f70db61b7c37086e30ebe28bc397808d0116008400885a30a7a14e43c180e315d62a8c49f89af12f2296419883cd07a207c41918a811476095c0a28d9b14250bde3658a2f0e5e022c0108011096e0bdc2d1853d0a721e0c3bf80e307560f341e88699065e204449b89211266247c0a281ed1d41204640889a9135e257c0fb80c11cb9204640881f103d625c2408c0ef076a20ec40887d301822a8a41dc96d01822a02408c0ef070a1f4e1a88969130e09ac79543b58116022470c8e6503723932197c0210022038c045892513b6275c4cb896313c607c40a280c11c990bde3658a2f0e5e1c1c04684b7076a0eac1e88a470efe152c2d5855d107a24944ed89cf132e0d4c4e581f105ee1f6445b87d30e210bde408883b037e0cbc17982f71dcd20f63978707076a291c3bf855d0b560f441d58a2f096e0d443e98711116e1f6441d883d124224ac4a1826b01e60cba41ec72f0efe157451789cb1079291e19c872f0032) (ReplayFast.packedGroup 6 0x7c646f81f111ad1736096807c8a1b22f4419446583ea2482152c1f103f626d2143cb2103f6255a05fc0bf11f61194012802108960a1c2738471020e195c06085c50b5e16ec01180110d821b0c33e8681054a1cbc34c87830a1a0cc419b8265053d0a960608287020e119405f87d90b8a008c00887fd06ba276c80d88fb0cae1b0c33e868104ca413414f40c1817e0a1c060846111f5030605f8465020e24cc14383e501821734152850111f51736045808903be173417bc53d03d90a9604580870b460bdc3d981ad034607b2060c107017e11944998287004a006425b80c10a96168c17b85d3153e2b5c56188a70ec21e4c1a68acf15be15741528ac715a603cc313886a8ba7168c04580870a021ecc0d189d685ef168c04580870ba614043d981a305ed174e54f8ad7135a1e4c06a8ade85ef168c3d989af0ba625c44af80d50d950306044808b03be237c14385cd0a7a02fc23280210022236c47f88fb0a02038c06088d6817f0a1c0458089017e16ec2d1853d03be0f940f682f711bd07b646d81ed11bd12660458089010e375c6dc81b91b410bde24c8efa817f041c4998913050e02fc1a9834d05ee279a3b0c64d165d0bde47b821511ad02fe2078465050e041c0108019002212dc17b84eb0ec21f443fe80e320360f940f4820d00fa23fc47788df11b61b8405f80ef022a20043ea88c10e22189482747d1850e0bdc2758465020e24cc04580870fa21ecc2e981a312e21b2c397855d0f06291c3e947d1850e0bdc08387d10fb120e632389e28fb324cc40847d18b5e103c00c872f0f061f4c198833706721a6482384b50da21d6c353883905451d8614382f709d6235a286c44d004a008c37e896b0eb51276046808b0bb90bde2078465020e24cc28682870116021c4d282f68933022c0448e2b061f06e475142f7820e1194499840f0a1a0a1c17b821507c90bde2078019004a102423281071266143414384b705ee2a9c4b88aa30dc20c3c24e8ab30e220fcc46087d510ea119c0458089139e12644d4854b0416077a187c08b010e191c13b8d5f13be2aba17bc40f003200942048465020e24cc2868287096e1e4c41d88b711721f643e8889f10ce21b41878af91622264c4e386e108ce082c17b847a861f103c00c8025081200842258471011a0224397830f01aa0a944ce895f136212743b089bb0eb60fcc13786f90c1a17544dc486d90da103c00c8025081212dc49f897912fa264c4e782a507e6261a41dc83b0e5e0a9424e87110db61b7c370875b0cfa2baa24ec625165e127241dcaf90dc21c443128633107524fe0458087096e21b449f8af91622273c1f98b3d0c8e2cbc59989df8c663ee476581751bf924fe436840f0032009420484b7054a23fc481890f07e6273a3b0c72f002200942268023004219f42ef849d0ec21f4c2d785d30db21bf407447618d4e3d9a152c6470d320a92232c10712660a1c25b86fb09ee14e427984df0ec207a42e289df08c9127631686331651119648988fb1206235c485835301e218cc36f8711116e23043ec87d510da200408c8115017a1244232849d07e6105448786471f451d8614385390df6041c49f85cd0ec224cc489891b0f26279e1f288f6927f0a1c29c86fb20ee041c14384df1266112c2b99089127d204647b8811122524fe489891b0f2624fc47b49e384ee187a4efc67d0c9a1b0a4edc021002204a407149d78ba6236a4e9c5531f25273e0798467093926be04580870b4616bc3d989ae93970d9484149af8ba6068c4c549a58422069a328c6510e4126862198462932f12942b6496b8db219f42ef496988660a8a4adc47f0db120e600c8011026201f2187c3d10d3a09cc1874287820e0a1c41c894f8caa0dba41cc10710720a1c08383570dfa0c7c1258321011602342ee844b065e0f941f0812906720f142b7895b01be066c4a786d50ebd256e83a896912b636b43c8838f143525a654987911511256e513838f1315253e288850b0cae12d4216904e850f041c143893386ca1bc4499491f8df2355a143c287020e20e617689131072241a143c287020e008c008832f06ba0f941f08337123e083c2888657209e0a7c21986c30cfa24963408264923f022c04685dd124a247a197c32f20850a1e083808b010e008c00c80110df60a1c29f875f0bfe06a439780d912b6253c197835d0cfa1a0413283e1066e0a7c14e865700f9256e4a58106929f022c04685dd152629b43408389144d0a1e37d8107050e244c4a5c36512671954390491f952629b41c5898a850f1bec143891f124b36b44928a610f2229d2492c08b011a1774492879107162a6a492c08b011a177474d491f820e0bb61ae882e850f0a1c530879d14a10a1e045808d0bba0a1c544838115550a1e045808d0bba37c46a54107820e0a1c41c82ec850f0a1c1f2486b8dc21e9c388883d9e4a21b2143c28705db0bb44834287820e0a1c41cc79d11ed0cbe7728a78850f0a1c104820f026620c41768107089620e46d69081078e1cbc272832f0a861d7a41cc28710620bb408388392102373241cc92f050e082410788310252406c176844b09ca150c2ff8839011627ac4f189d3132e282c4eb48398116021c01180110cfa1a041318a1f162a05bc0c2883783123712418c2ed020e39bc1438d6906be20be1e383e08ba70bdc56d432f8896)) (q (ReplayFast.packedGroup 6 0x3db40fc84b7094a23dc3ea85d30d0e1a943da8d5f1216246c47989130dbe1cb43b9834d0d961c3a3eac8f703f212dc0fb81e90182267415282f71eda022c044844b03be15ac08181dd07960eac2a586250e36246c47989130e5a0d343b787130d973c9446545d3811607a404480c103be112c0fb82a50ad607e4252810303ba0cdc31081e9018207dc143891b11d6243c253c6891ed5102e22d8f8a865f231c45441f983ee030415281e90116022422581df0ad6040c4ce890711ee07e40fd88db10d6235a17bc789065e02fc81042a5820e245c060808b03d202240ef899d03ee0a9417b87bb1ed90bde3c4902110210a962d680bf1ed90a1e045808d01121f52060c1f7050e0a9447b8f6d020e112c060896b0ae6246c3c981f11226245c27581e2818307a44e389c30f2603044df81e303e10a961438f6d03ee112c2b7896b136a26a43ca89c6850f07dc225883f03d2022c043897d03da169c0d341f7820e07a4045808903ee1e943d78abb164207d41438d45138507de0fb84a703d228bc0f888f683ef3db40838917017e07a40fb8a2f020e237c48b896b137215740f182f7054a244a17bc1e905ee1742152c4611206130c47d41f79eda1d9c08381e903ee165c3658abb081602fc4dc89a883ef1b2c55541e386ce4082083c1f703c620c455586cb03c607dc4188aab03d2174c08387430896022c012801901122c94439878f03be267407b81dd1eda15ac19b82a4906307a4083808b011220c43d88b3910e7078c0fb844b136a15bc4b54831820e0d7c0f4887283c7041c0f481e310620d7c439c3e7078e273a418c1e9020e078c7b6879b0f1a102c2cb81f70e86112c4d4893f12d641e44dc440b8116022407b883b03ba0f4c55f41e3820e174c0fb874303d2112c0458025003202240f181df133a03dc0ee83370ef20f142b582a58f9213c435886b9027e1c9436886cf09621874214840a83c7237c0fb844b03ea25ac2b787b111ed041e0fb8107106221cc15287b11242041c0fb883110e60a941e381e303d23db41f387970b2e0d844dc89be924307dc4834831820e078c2e981f70e8607a4045808d011224841e981dd06760c14495894715fa290449b8aab135a20ec3d68831098e2c7249bc1f70d96041a495c107124207a40f185d303ee1d0c4c989430d96023404483d30116077419d8305125624dc4d6883b0f5a20c425f89529327248408381e30ba607dc3a181e903f6264c4d688310b2e135c2608f6d16121eb45534831811a022441849ad933a022c04481df0eee3db441d893f0d5e1c9a4c9c08d01120f4c04581dd06760c14475492183ee112c2b6897c820f078c0fb81e90896022c04481070ad6077c4b589b1136a24844e384c10a9a3dfa083c10703ee07a42258465107f15bc4be48319e6e38e417a8f8288cb022c04483c502060772083c1e30ba607dc3a181e90896022c04380110042022415281df133a15ac08181070f921ae439286f50dee150407389af107d041e01280191eda0cbc08387270da212c421386430815078e0fb874303d2112c0458087002200840f182a5133a11944188f6d020e0cbc37a86f70a82039c4d781a313021e344c948318e86112c23281f703c60a940f4808b0112077c2b585d30f9213b4231446583ee078c25342a588ca2aac152894688cb20c42328936906307ec82f44a78d9623da0f1c1e903ee1d0c4be81e30f6226b47b6835d1061078e225808b011215bc2b584a703c5273e0fb81e908963db441d856f12d626d43c689c6935b0f1c3d883e68ba707dc48385d3135a277c46b49ad92fa174c0fb89070e86112c4d689cf09ca150447f85271ec5273e2258d47078e15aa4d6c97d139e174c0fb81e913ae26b24bec1e9011602240ef897c93bf07a40f988df133a276e1e283de93af0d7c4dd80d90275273e0fb87430896236c2a289ae937700940118011003203ec60149ad83ee241c3a1844b0a8223fc2938f7d0b2a3dda2e9c1f7011207a448387430896022c47b879b0d96174c0fd81f91eda1f240ef899d11ae236c2b580f709e221ae435813a83ef26b40fb88f69373022c0448e39035e3ada4d6c9ad03d20f924d6c1f7135a23da4d7c08b010e26964d28dbb03023ae24d6c9ad03d2022c04388df12d6169c0d3892f11b60e4c47949ad83ee26b43e388f6935b07a40fb883b11ed2676045808912af0cd419881dc9077022c044883a83ef26744ab81e90116021c46f89ad11ae07dc0d388da935b022c0f4808901ee07741e5838711e526960b3816b1bd5233646688ca933b255c1ea81e90116021c0d681a703d9255e0128023002200644ab899d0b46169c7b681f10f1e1e6448d89130aba0d9c81f89030e46195432486430ca61bdc47182631216102c48788fb11de08d41f98f1a933b255c4bec8df12d7022c044896b1d7606bc71d496b811602240d881b51c45255e0f4808b011228bc0ef85a71eda1e3c48d493f9ad22ada390c3650e41227e0dc814890db084c1f24107865e1c8c3908655020d21ae045808901ee035c0ee88ef07960f14479838111ed20ee1e283e7066a0772419c6592089200608187d988d212c23eac3cf060a1f4619d81dc8f67215445a87ea8ec3027c00381488d9707a404580250046004400c80890ba6077c2b483d303ba300c48381fb11ad174e46f81f5120d) (ReplayFast.packedGroup 6 0x9cc1834dbb85820b1413983c9061936e601e80949b5b0b9402280929b431fdc4044d9f8dee0d6c39143f7892e0fda6cdc1b901453636070870301c535a639a8a609abb073c4b545c18b8215121fbc60907ed356e32f865d0db1355e07080e30e060c7a6aac7010649352e058816d113d352612e82610bf60c826a3c2cd158d351624b83f8958f088c5634d43915e1b6432f844e9a8318cc6144d3d894611c269dc52306ea057a551c02704c103ae551832081cb03ac00980e49807145c28c837a97f71d4436c4b498a421b62450c8a110fe179a544c7590ea222bc54486d88be317d42f888af0a8a150c3a8895a968307e40344b3d8372027a59cc70306412cce1e6873b0f0d2cbe17a90289653029c02c833c964b089c1624b2187920dea58ec8510fb52c5602b807c8eef1ddc2b54a938b8e2a4a588c0b102e20522584c73f14c12c1607e810100592c06809809e95fb202c3f6809e95f302c40a44aef8fd2027a575d02b01492b7e11182ac95b712942034ad78fb621441fc4ad380a601ea567c18d14d12b2e36a84b0958f0bd41564ac3844a00b2093c047024d2afe058814c957718241fd4ab787f62ace3468aaf910e2162534c0b302b5286e0928a689193012c04f48c780ba02b2462c0b301c5185630a8282917b06e444f8007013d184e3099046916b0ab400480a49167017405348ad811a248244dc16d1a91226638190409123135c5fd484f811a286a410c84f1041200e4278802909322f444c482d909220b2407c849101d1fee42487fa8fe321243f8400d918e003240dc8c7103521d64488874912f22cc44d487f9192225a420c8c9108121e645688788f9b22d43e64877916a21da42ac8b510a91f2e462887e801b1f2c00647cd8f9a0032555c08b0112077a49dc18f0129232e23688ca8ca30d9432846418c8224ea176c7b105d91816045860482bb022c0ae4159811605620afc08b02bd05860458160858b023416242bf811a0afa206c3eb0819101e1f58406815b022405642c3811a0b0a163c08d058d0b0604682c082b7022c0ad447187da11c204cc0870131024e043809288130fac20445df87de177a055c0890155029e04480a6812b021c04a49ef811a27ba499c7b5126502fe3c480be87d313941f44a9f85c24062455c08720951a3e34785591156221645688848573022c01382b902bd049e19e8127062e0382457c517153d221e44388ae954f1da43474aa3808e0982542c7dd0fd201a404f8109035a085a029c05300aa0cf24a3c08d128d24fe043893e8fc700cc08780688607021c0ce803d0129021642487e28107020c007808485330134542426785320cf212fc267002a097a054c08900b60c0c0544a9f8a2a1b6254dc82b10192a4e38d8510900f231c4034a8f86ba0f7a4f7c66913dd1f9646387e495130fb42274a85822210640344a81955a2b043c88ab894f3144c2a14a7594ea38440bb8dc694eb05cc0c58ed694db1ce43c142fd85fa0cf2534c03f00f529062a285430e6a1bec52049e78112279a519c35f146604da530c3cb06f526964d28a61031605dc6dc4a619baa05cc7534a5d97822edc3c88bbc94b311a427084b093cf029c055801f13cd29563a48c6694a316446884a4d87da12c2523c66b0db1284e10d821706be0f82402c5a3090e150a0ffc805142607fa520c48306f2286c36c47f581ee243a038c7dd00df231c3fa400180e200040374a3386720f7a517c56b020612c23fbc8b50fed289e45d888c90e322f44384a23811215b4053846909c201642584a1f844e098a50dc3ef0cd2113a50bc8051427231440a4a0f80a240ea17bc51305ed282e028803d00fd219e33286630db11ffe3ff8866940f02c406349fd8336150a4f9c5bf08c527be11682c68efb1df42b749eb8d9e1b4c3b149e78d2e113a04dc087008a0b7c04d49df8e6a0de24ebc44f139f0fbc36c49c78cce113a4e1c22704b90ea61b683a8937f0d7c1ef49b9824a01f24dac40f08c526c616f9054935f04940714819915a2062451c8a3117a23424d6c0891286003c05349a98a2615ba4cec5130eee169c2b749938df61d724a9c08712a525f604580b30c0925ae044895380a2029a4a3c667058d250e044893f833a0252405c8ad101524de113826087bb0f6c1ee833c8b1324dc49f857d0b123fd249fc9371fc215d47f249378afe164c2c58fdc92570084009809a92431984227490f80fe01f41b1813a839b07240e6833c920711242b646958d2a113a465c0ff095d22a61e6908690e71cd43ae486b86420c7c1bb8047048a02cc016483f86ca0a8a41dc0d710670d6419048318116023415247fd96821ff455d878b157d1ff63c9879916910bce17983ae8fcf027c3efc0690fab1f9c46287da8ee724fc6b490651639174e045808908cb0cd419881e685ef16a42a242a587960dda143c4ff106507e645a87de83df07bc4b6839112c907be1c983a5140d041e008801906be0d7403d40c1820e245c06081e907ca07bc06081e90f5207dc4be41ef820e245c0f780c103d21efc41d88de83df03040f4896b03f2236c0f789af120e169c1f241f992d6030408381f903d207dc48b87a907c907e606081070ffa245a0fbc44b0ade11942b540c1820e245c06081e90116022422581df03ee0a942b5810303ba0f2c1d58337050e152c4ce844d05ee)))) (q (q (q (ReplayFast.packedGroup 6 0x457636886d50eb9456e2e2846280e301b403880c6a2b32c740365157835e052a8aac03d2069454e6eb85870ed206d43f688850ab1081e026841b040e2c7455d5151901a20ac157514f86da05dc0a6514d832e36e28a5c4511f75417e0d7905f0401070605b81c102b545261ab831c90c717ec2f986d88d1f029c81d81ad05e21a3a348c86310ba221c3e585590aaa06b424a80ad081a0bc43038690a28f0d1c18a460d8baa18328a2c1b500d52c961708b24a12743a4027909310b5450e2d58462a28310cc01e90c721c543e60b58148a14305fc04842aba022208c0a582ab035a4282873c8512026013c873809f092a43e289fc5b7227b109423143fb809a0fea89dc5a508c50afe11382bea273029c10e805900b60f7284dc4df095d243e03e840901f6243a65bc1cf11651b1e28985a7213511f628988ac88ef11f4363847686530d1465b411b81e61e9a089c11b0652044a89bc3470e1d38e602f8e38a167065c8595131884a44c289ace3b040144ce754828a943f0bac50f82eea2631294283447988ce11e2897c08508bd44b61f5844e97db0c4c5f6512b80ba1022894c0fb096135160268d44a24f21fc45c4e9b801e3a6a892c2b7089d36666cc8314a2472dc42658b6aa2433a6c03d511f8162227a88ec1b91191446e0c282d7012144660ce80989eb3134c370870e9e7f140c0f145618ac20f4c3c24ccd80f2195c2204ccb896e12bc4484b01844a1114225804100aa00b2035c04b160201aa664c2d105ba3d62663c2d105ba3cfa662ccc519a233241c08ccc998b3314665838d198d33161c383991989445e20f84191f1944567c784151f3921be2a7886ea22739e40b78eb0a22310647ca510f81f203d401647df80961f7c05042ff8d36411a17dc2fb05fe0cf2886c5fd05c21802885c24b0e0922f68089013117944267b281b91c65441e07f802ca20b11547d04fa588b611547d251038a9a1e9a880c8cd111543fe35884389f9f1ef410f43af84d60eba748ce9108a611546ff4e919f4a116c6fa4de788aa379a052c04f0149362e6c58d7f08363e326c5c413084235f26c4cd27196534ae025806a9a53011c0704d279a4e34a420b841b1b2134a66938fcf08463622693c413084210746c5425984b20502692c1b91d212ffe807889e91232ffc4488d25098212f46944d259a4e1334695489189a622442638d24a1fb014c04050fb895e12d41ff8510a1f306b42b650f780ba229a87ac03d00f943ce02783fa938f02344e350f186e60dd43c050ef820203dc03e47f580fa01fc3fa827313ad42de0af90b702b543b63b48558a1d7064430250e9892e439e02783f8a1cb147c0e3856ca1c710a423150e183a2087286fc1c3014d43760e1896a89e713cc21c50db8216059405880c90fe6404c83050d9801e006c0438519032e113c0af8605012615141e582bb13bd435e136862b0519301612e82610c920dba32cc65909f2301286ac6df0e15224e08c859f1006224a3b6c51f02b91cc63988733089d0ef61de876ca1a7189c7fc4613885e015c30950d1833a150a867c6e30e2143361e0837aa197017481d50c98e561db2863c057081213ac03e4f318f4a0f4434e8d669a431b8426981151e621c3a68fc4cb0e1d347637e883a996f030c08a4cb582a22982659cd1d196e32d43138cb29a3b347c31a862f1a39347e690862b1a3d43163978782a187144c227463b8c761f3c42c50c18e6a0b1285fc3d30f0d42f62dc909aa177065c04c50b9920615ac1e98780a0eb41d453450b78796277a85ac191216714642a150b18892150a857c5a70eed42b6021819f012501a60198068a157147c0c98a68a15314640af41218266048419e4b0196021f6a853c18d038e29a2852c1cf014d428e36b866ca1430bc4055509f821e0322432c7f110c90036058800c810b0214432509d8a2615aa84dc7570a8108ee111823aa133058c8284fdd9fba113a848c70121212b5e20c8ad683b307640535097885a01f2402c513033e2012849c7f11bad424612b831ea0970444825508d92a60f3c507508b83b6254a844c05707d610b445350878fd2201c0a450818bb6103283fc5450a861bec39886d8a0f30fac21588a69e4702c479150778e760f343c050758796057a839c2f520e3409c563506f832e0252727c1b50af6393a835c04d0066106c55d8b1d00d14196019804b00d21f6c8098e188feb1fd403e5061835e232282fce3b0145412e0258e5c95df2154404400d809e06bc0068aeea087168c2a05041820612ca4ebc13502460cf2441c5130b46150c2a2848508fe1d446ad89d690fb059c0d885571102220c40388550292001c1fc47fb8ff621f2815c4831ab50bf617c82fca04b07640ed833ca04711b42585019832a3f86059815e95af0a64026849715ad3f760af873d06f13e4e28985409f0712ac2384f77849200b2795c0af02913c9619881e09e4706c40a44ee58b72150276bc4a9067921be233849b08f20ed44374ebb879a1cec1bc4e9d942e07f257ec1af15fa052274dc01d04c539be17a8d471cdb40340514e6587d640b272ec1b50b02393e6eb8e4d83fa38ee40c87ec918b06544624e3980c20cf2711c139169938660d7809e9be302c40644dd7836a027a6e6c03f090e04b40714dc7894211c26e0c65b01164092116c22d0bbd01a608580689b7f) (ReplayFast.packedGroup 6 0x2bf2511c8b31445127617a849c9a430d4c69050c7885a431a8abc16b22ad1cb681b872ca26316d48c651178b5644c2850c0312141445688b9114a223108c88851038972440a86dc03321b5347e3708d1e9e6f0b8479b4de38972378a1bfc3b906fd451e3719146a19f0d1c8674dc78a36371a79fc171157d2c960ed83d101591ede3308b248cd31edc79f422d8cd208b2328c6f30ca12f065f38bc10f322fa2075c0eb04bd466628c912ca32f14640c88544a32b0f0c18651938af243b2453c3eb114d464621489f2a28300f40495137883e1f8a4bec19512f943be2db8462a087144c8214a418b4a2902853c581092e155a4dcc03f13713d664b58a0f1ea30f3c1834f3780820a6c11385f704c13c8e09884389e171654782c10d03f9243e01e8057085245044874f0385c6024a542c04b15093b8e069802c9dab012c6eb4ed187963f72762c44f139f0fb44e7414fa06a109402e90cb029e22cc8238279079e0acc34d83068577065c28c8087012a026400980170c0a057c22781d505763f72736c1651e45398617286849be3042c0b28df09caf1bd438f4e498a3e429a584c6610581055e0ab8b089c8b11a42564e31841601f2716c41b157538a615a83c913bd3886059815895870fac0308ac28d431a842274e1d8116023458c4de38a9e046a06ec70301ba20ca6e9c0d71da107de22581f7041215ba6e1c6df0c6a36c61a8870c9b4b0d4c7ac4b39890e0c820f8c3b903e12bd636e870e9377121c2a049878206079a32cc6f50cb125c632a904492db0d541f1495f81ae068248dc08b011a0224714836d1c4123ae371913691c70f443c248318e561dba396c0230022367c8228262893b39b456343af8c5e261a01bc087006e37da1bfc72d0edd0d3e0da8ed486470d5c380825306450bce22a8f7483e31cb42a8876e82eb1bdc0ba418186b60c820bac35b0e4905361ad86f7063d00de0a68037011a02240ba8e3105a20db447388f303e20604471417582ea023479b41f1810e023412582e682eb05d40a6418191ae0d3c045808d06fe24bc24e883106ee0f2448d88f7122e07c446f88eb0f1e03bc1d74175806e0db4479892f093a23dc48b88d70696022c046838711e60dfc41883770792246c0f888df11d61e3c07782f282db1c0c06f8e74829b022c762403782ea00dc0468087030100de0a68b39010e022c6e1803701ae0374225836d02ee23cc704849d0a8d053601b80d702da05d4045814c87c71bf418f41819bc611547a84175806e035c06e808b010e02240ba83e31b8636c40ef8ea512be3b4c0c088da87c705d401b80d701ba021c0118011003200844b68b391376374c1f1820b1c1223fc294882e92db00dc06b896d02ce236a4b6c0871bd1257e22585a50a8505d601b80d7010e022470e897102ea36940d7816912bd05d64b88db11c3a05d401b80d7011246440b390ef12be391c2d285b11c8a39244b68af492e336c470e80871ba605cc6d88e1d02ea00dc06b808912be391c2d285b11e063c2c4b88af58e92263a4b8c08d1dc625b601b80d712d905d601b80d701ba112c043808d0a8625c46e98ee31e0605d44c08af512db12741b6896c92e3112c2a18087011225c46d28e09035e05ac4af49718896150c044816721de26044af8e4503ea164457a8e4712e239243d4856e9c3b022c0438dc31b623a9401b80d702fe236a6d8c03701ae0374045808707c636c46e18ed30316236a6d8c03701ba035c1f18087137638240bb8b39806e035c46d49bb806e035c0b643e3889607b62df854282db05cc46d40379376022c0f68e5702da3b446d8803707c63b4c0c388da9377022c0f68e5702da3b446d8820b11b6061c59c8ed287c7112c2df85452036086a0f6cdb102e63b4446d416d9da236c41ac813b01ee3c140f690ef1cc205b446d41ed806e36c4768835902760ce407b8f0501123874716816d03da257c72389bb0b620f8a8c8c08d01123b8c71890ef82ce06bc4af4f058116395c752817911b53b4604580871da1391e7828e2d0362391a782c1b9035e3c126d8c0870116370c0468de31b620d6419086cd06da05bc1be896d1da3068410890ef035100de1ac808b010e023401b8de31b860c84366836d06fa23ca01bc08b006e053622a8ed0806f02341888109006e115474b4037806e02c40b680c70fe6404422a814d06da3d42877c0d708960d641908d1d0e06150257ad0ef0a5214ac57a50ef92f2149c4c74b3988960d6459c8542920f0fac1f69128905f2424483802c8f5b0d843d6882e8feb0f3c03e807f21de1fd409582730679463e1f28b968b9b00fc2e6518d8ef207442b7518b8866450a8adc43322b5020e81f9045010546263f88888a30f06e444f900f0149461681f807a9f8b10dc7e25183832e024a8c0c07d0cae01ea8bec51322f945fe8048570a2fb16942b744a98952186419e517b84460aba8bcc19320a145de022893ea29f38ec46442ab86da453c00582aaa2eb111c3525173808a025287bc3eb21ed45c62d9846295f3059457c482d839e26b2166c35906390ab611182cd0d1a20b4156469180ba1a428b7c4a5213945b602b807ea2d70db41575169809e2aea8b3c6f7107537fe7a582d11bfd459600e827b208d216642c88870d152ace55983fa91631a34416c82d1161458e214916180ae411a8afc46117b9)) (q (ReplayFast.packedGroup 6 0x10c487740b780be02dc20481030c094a4610b821b06be04f2947c357039938c64b580511c612abe8b4868d955e1a32884d1091d614a3634e83d10f014a2e009801b00fd4a2616e8f68a50f37e423a8daea50b0c241e482c4a5071b5c7fd5281879e0c3293fc3cf231949f63c587911a2149ee1ae91dea4f3178c78c456388ca158a782c5811e09393e0be8e4ea4ef0fac04381970a3216dc915844f21b241fc2ed9046a4eb06d43f34b1d883201346a28b1d0fc53c2e24385b70a3206542a1469f8d3e09fc9284a1783623c2c50b8e6c8b831d5c2e050938822424a8edc75723b549ce0c78db8a4e312d4285526f8a3e022c896526d838e43aa935c1d70add49a681a8015234d3f6e45984630abe44aa526c5a50a2607640448a0f24661a7434b856b149a430a048c03101210d162818d9e862b0d1406183149fab0b5c78c40f981ee03e405345779faa3fac2bb8fda9fe31e2c5df4fd7a4122f827eac5790b063f524cec5891fe23f5c2c78fe6900319742ef44e389c613e420447778a261ddc400899ca4cf219422f51cba0760f3c0534053808209841ab829700a6472a57ec04b035e2bf400187e6a4cb11b407f80baa4c7066c09480e5890e0392930c65b2185497e14f807a97432eb45d0838d17bd4976027925c9e17059478551af882a01a25cecb9d174e0e345df423d807608f2633c51f235d315e633838d18ad49760588afca4b7360420e8d82a4b3108420f8fae80030a240004ddd85b2377292bc81503f949561b68f42a4a7040c25752518bb61872915c4a324551e863a483d70f412b7e1658adea49f11446fc42998b2a44bc14c48598c1238b43b48858a49b1144747517b844645ea925c8510fe548ae05c922aa35b0d648d644a18b46128485c52499176204a716c04d1c5915660d885591cd9491e24b8d450ed2155642b88850aa945ee058836d0f9a209c8bd516b859645aa921c0352485491622c8f9ea4870a24103463b88ae3be21fdc60908360a242f1863b07f5456620d804d0512456455d524188b6115c6fc523f86a20a2a91ec4571f5548ee37e8324901f203c736514b88a6452a7c6c4531ed1379e6f38f8ca377115c7dc480fa376203c44443f7882e0fda458cadf0c1222c291cc45b1bed48de5028235144148d601d817b0626031a906c0fb096545460b78abf86da088c1659151157d08f6189823c8d1b18243464a9b85a6483240eca9b028d156640388810ab11d963b2881c9aaf03dc6ab5233886643ba72cc1730316396285ec487217948662c29218a46305840d440b5890602d4071522f87ae165c1004ed982e6062c76c522d809601a2093c19b024d13762c584dc98ef308463b862f18f148ae23f8470a453144c4cb522796b618ac5b7522590aa209a911c05708521022910c33b066604ea90fc0b9091d26e602b84291371487602b842d01021c84288521ba182469a90cc5991fe1485e378875ea2d7088c8b55215892e34b62bf87691a593b461f5808b016640640ca85191da1484e11582c69da33b444be4a798b4a29e2876c1b921d940c60da9030a4230d9c281813aa41f0f2c0f2516d885245b211dc289047548361b682af0016051a905c0f7026d48263b38a5d0f261e545ee4f2380f63c8c03f513386a244ca903c4d30e2148162df85448fcf012c3f34acf8b7e066c2a241278a3207040cd80470116146456780b3024d12a620484a9208d40f637a84fd2079212e092884aa40715044adc48512b546f601f87f580a2283c3fa896a937716dc4dd4a47832a46f24f7c2c713de291a7c9c5a51f2548062d489a8a3ff0f2415a8306a3fb16ec2438548a3f7066c2a451f987de08a401651f7834215228fac4b50a0d47ce37c8602a3e31dbc880859c8cd719ac16051ef86aa0cf28f4c59908bd405602090149ea3432c13f8f5082e347a449d40c9821e05c406451ed8b52144c3be4d2181de34828f5c2e9223147a600790dea3cf089c16351e585de0b028f1c7a91acd46b606e83210dfa1522097c041025e46b28f0c273053d477e1e183e0940f05a40858313140d3a5e088810b1d2d47763e383e4a3b716e42a251d5878e1e12240c48123a90aae0bb82aaa3b31cf41be51d78c3210328d8c16906da46c28eac0b51b8d474e1b6814aa3a312843bb4937808a0b7c49b4fe18ef61d02450c1931fc1182e2ea88a10c150c5e2159046825704ac18b51cf86720cec18351cd8dae17f28e5c0b70059472628084fb0a8145261259148852f0a5c148833ca38f0c0481d51c581ee0cf218bc3171a51470e2b487c8a3830f441e187c8a35f075c8d7816084cf0a4c13351bf832e46f628c8546a37706c42ab51b9832e14640ae4f5191663d4486551b78a8a152424288aea033146480c507d8b223a9e1eb82009137014402e843e830f226c83e8179030e3a9a83ec89b20fa39627bbc25b1eed2a8e0098aa2a34306ac8d081a683b301640ec4e6382fe398a8dac3eb087a23f2731c18b030a398a8d9c4e308d2122a84dc469213546c60d8814a838706440e18605235f006c05351ad852e01ea8d5c5ab0add46a602889b8a34f0b1459082c0838b11243424127838a2b0c09344dd8e1213728d2c1cf01552ace3048ab2a347005c015825ca34302cc0b0519f8e020c7a8cec6cd0da618028cdd18d08192ca60e68b28a31b040c19e4afd82d6) (ReplayFast.packedGroup 6 0x18c466042fb997e18e469b422b98ba31843c88c64827b323c62f8391186d014e1ac892f0782014c18f86cd23de43341bc822b027a1894166835905f6035c0a6919f07be08541048129024a29a415084451dc60a0421f84631b1104f649783c100a60b341ac831f23de1b341bc822b05f6433436880d701a6036c0a6919f01ba0f7c1f081e9042a082409481251c921e2449d8a69225211142248ee3255209f416082ef0d522ccc35b86b3087a232c5e38bcf17922f0c5c68bc5179615346e184cb02790bee1ac83eb1c723b8a029c3c106b2014c1ef42838a5a14ac5e9418ba47e1b740c5422d8d12182a0c5ce9f0e15014e1ac83c1256a0854104820f00a6036c069812903160bec60c8c7f050630448f780dd042a0824580820f078224bc11690cd06ee1cd404d8e110622185413f431193063224771874b04fa2a7c70a42fb878224bc1d38ac323dd0a0e1e091ef1832062c06e82150412014c58081250252034c06d820f06b20f0495a892f158608b486683770e6a026c141866b04e609f41308ee314260ad417d86b70bee46d488a8d3e856b38247018c811c210a0e04d82e1056a0a0c17d8da71c12380c7088dc50372125c5bf42fb82ee0bec6e4422d863629a4222873f0a421fe477192490db2095c140822c8317037410a820900a62c0409480d301b6083c1ac83c1256a24bc047818b13be2b0c1d3831114ea29a422287f916923b8a1d3ce4922fe2b2c8664311925e014c06d80d301ba08541048129024a2c040c589df15860dac1ea810906223b6422c83a71fa6365c7f38847083201340188b40a2ff39248bf4ed986b20824107805313be0f0495a892f05921fe453490cd06ee19ac13e88dd1dc51fe622284491dc6492413e87f893bf0f048f7418b81ba08541048053160204a4107835907824ad42a58c1918fe47bc608817303160c6c06980db078224bc5618ecf04fa277c5a48c9d074a2f7c5c2855117d12d2618d825716913b3e771844514d23b4c7678c81892e24125a4c3c105022d2439f8a6906ee0b8422d8ed896930f04866837914d208b45a44c7f8f6222a260cc053041e08241e092b723dd30466088c1918fe154c6454c198aa2153c6404c11982630442a68c1893bf277c39a8a9f0ec536d602d80a6960325f48fd87352199240e13f8b6b0c2b149c5b342fb8e9609fe5b98bd50a522f7a029c3c106b20c84366837900a6085410782e1013646b413f428380b602b213fd2411ed1099e14186150c323c8a09ec8b711824174447811b17022d64294859c80a7083c1e0835906421b341bc809b23de433438092b5125e09fc0148aa300a6099c13987f9153e4af41e0835906421b341bc8667027a08541048b0109de240c17d8c9d1ed2116c6fd4b0188c61af213fc209041e0d641908701078247bc36690cd06f2026c37b86d1203608548d692b501ba04240ad84491602147c34287f9027a0bec178827304fe0bf413e8261005e4ae4283840f1b6a4af69448de49c9737b416e8f889b6b327472592bb031606246da52bb986a30ec2938c329c97365c3ef8e4aa5733ffc82384b4a56f24bc06d80d3158612d436a846b14d2433295ac22506790bee1e083551d762ccc8f7822b05f6199c1604f779eee467a771c0db1dc54aa613a92a8819300cc23a80c8a1cf439c3ed509780ae04c484b5257835e22f492b52b3a022205478252b18d3a0c1a17fc05d05fe432a957c5a50a26073c8d2917d14463cc47c952ad8496335a955c46108714aa6138802ca13b1bf4190502d8e6e1dfa002c31300093a96139830c9c8f02248164b458eae15224cbc5a30a2612944538997213a017c5a24e278ef20f3c2b7434f9166029c02c84b2847f391c752834f1c4d08e633082c2800b08fc0028238a34f1cfc8d352a78b8644f294fc2f5155d4a5e1f5843e99f333e41c08d10a22300d411d4f5b8d9a1b4c30148cb9f5e44446c14405919600b4202810509653b6e76d836d1eb549fe31b82351e5949261bb83790166148c7ee429d866e0cc414e520f837201aa78ac4571e293b163a886790eb23b1266dc5b3039e07640558cd919b612c205bc97d2032065405b920ea01f0f141f04d4b9a96403c88e4fe9836a3c12675c4852085336e36a851b251a15ba66cc56d0ae2147494646ff8dfe124436b905a99af0d5c1f14ca184e649fa59ccd9f06b62ce20dec0f3097e06f4924870e993f1d1c3a48fe88b130e841c88cea8aef0dd44f742db8a9616242bb42d585b60b5264ecc9d19ae327c2a98cda993b336464e854d194133662a7855119b149f61c1839b072a33ba74ec1b11d39496e3c9927ca4b3496492d5245840a276a915c08b2331436600f90d8a0eb16a494f45f38be64a5a377c0b320e90c563778314a3fb148491551ed88aa49120e8c1d123d946ce0cd91fc862f017418b50238dea46ca07fc0ff204529062898a409fbb022c7ee4071806601c283fc44920fd4a9639b844e8fc3158447180aa8f9f1f3c3f04d4588323512951d163007a191c8b65159806a4562950c10b24e94a7e28990d08b9b10b42e6529d8496038274ece6d0b0a05940858e9ca537171489e5299884a43da80ac05720294a5e114861710014a5604382e30cc240d4227801502ae0b12949d21b0d094076036901d0475471e04491c70cce0c0400e801f089e02ac0ab89468c0b))) (q (q (ReplayFast.packedGroup 6 0x1b9c4af84b7027e2dfc4ef8075099e2f1a4efcc61192a0e4461c495f9076257c64a8c291855257e3c48c1a907730fc625839118591b9e37086e719291486107895e87bb02e418880dd010e0f74290820f1a3a20ec06b89df07ca1b4437b82cd200e01042dc90431dca11145c18c6f048a40d25c1c05700ea47d2290c3dd115614825a4c3511a3d0f761ac83dd1a3a0f8c6d687bd0bfd0f760fb8b0101ba0f741f28215041e2d245b7cb67096e367c8914b4987ca083c06e8b6707ca083c10a8b4916e6367c5b58b5f8a4e2b2c7f54b4982521482565c7970f1a325a30ecfab0e963ec2283c2c705d10f761ee861d0172141c8284aa39912305c2a88c98942731745658c88926f2d24509483796da2dc431a8b5a8efb1df431b8d408efb323431c8c248c3b02e41ee85070a4345cc166428d903e0a32283c0d7034902e68f783c51602014c06e8359017211240ae8161041e347441d80d713be004c1f2813b0d9a1b3c37b8701059a3b9441b8521154624dc172928b0cda10cc21b850109de1df43fc8b6f16bd08b66648dee817347bc1e28b0100a603741ac80b9041e347441d80d713be04ec36886cf0dee1c0416680410c3a319441b85210a0e3194020822d00ae10b403f422d845a13bc04b85710ff22dbe5b48fb70e963da25b4cbe317ca18d45c8450798ca141c219843709de15c43fc8b5f9fc611447f945078082141a5acc4571ed1187605c820f23b9148612590348a0f141c945807f02c2015c28f8ffc845b189430f82fa81730a0c8f783c503ee2c0405c81bd96d62d642a88b74817308b463f805323de0f140ae815900360d6471083210e021bdc36780b9059a479c28c801320361db40a181f7037a4ae42908c3316be2da435486b30c392da65b88b6b16e61e5c7e14b5f812a0baa5aecc8718ba322c311c70b0bbf1b2c1bf43a7874e31aa290c24b01261a142ef41bd86b20c8438086f70db6014c63f82cd23ce406c0fb91ef078a0eac58080dd0a0e04ec0f48521037a092c342422d98fe014c8f783c502b20d6471083210e021bdc36786db01720b348f3822f20361db40a181f716023ffc5ae866f0d0a092c5b483e5027604dc354842d0c462db45af8b7516b62dbc913826b04592da61e283ab03d2085460881bd96e22dac5b48b5916e62d6c3cb835103792d7602991ef078a056405c876d1ffe05741ac8e2106421bdc28c8013203607dc58080dd16ba148409b4b5d86b23884190870102b2004c03c809505d630ca290c3c5042a0f6c04a8b6716d62dcc17585208bbf392c5ae41f783ee0a0e10a91dc83ef058c8f783c500a603740fb83e5050638842ef8c7113492dfe18d80d301b63b8c8fc8445088e241c5a0417782ee3be40b48ec68bbf42641414177830605dc751428383ee0f948f783c518fe2c04029901b059a0d6409b804102c646b4141876d012a19aa141c2cd06b204dc0208163012a037413f835906421b3c3688163235a30dc0ac815d0036009c22482c7071e1acc354861d25721fe47318e1083ef058c8f783c500a603740fb901b235a09fc1418159002602542ef438f85d60e3a141c163235a0b348b9866a84ff058c141827e96fb061470f45df9d0206146f541f780a62c0463f91ef078a0f6c2ef81291b3e058c71080dd16fe07dc2b8890717062df45c38bd717b31cc45864bd782c62ec45ea827f17ca05142658ed2970f14ac1c98bab175e132c3cb8fea97072eb42b7851d161a2e0a5bfc12902c638845bf905114e92dfe3fc8ffb0da21b543af8b7f175a2e0e1c98bde96ff2df42a88bb307262fa25becb7d17062e1c26585290f223faa3fccbd717b22e1c2a68b7e8bbf058c06e83590a921bf41f185df04521fe22efc0dd015604942ef89fc97b3153c2a88bd88bbf0d640b180dd0a920f8c37e8c312162112c3998515115e3b8c3ae88630bbe018c20186110c2e118c3604c7f878647ba638c7bd0a9131be1ac8ee3005a0b340208136986b08241e281e084fb0f0c13e91ee86230d640698310933b1b4419042db85b626724bcc98b12f200da565c391186914862b88c110a42149c5654c6d8f223262634c78b1915316e03091d69303316c63084cb18b925e64bc84cb1301277e1ac89de98cb14642a04c3782c646b43354c339c42056455182cc986311142a14bd1899e130c5e84c2984d644ca613c26b247e0d443708ea8983f31a4637879718e12e567b482dd1bb92e4e6198c5b072231ea1c7cb9317620e3c5ca4b93874a0e4c5c9411b8aa6046a60ed2591f452f5e5f08bd70aa62e0260dcc1b0722318461f8c1f1839306e60d8c2d1872307e135818a98331d243a38fba97a7360c7ca84151f452f263e1836e978f31c462c839118612a5e7f58f551c1e0b4495d4a2b8a92247c28b85428c17182c3178b6e931f31dc2658c850c5e308a0f7c1ef14562a5c1c7898e96932d243168639184d2d2660f862f18d92d0623887410db12c061e391ee95971e5c7fa4a6980ea100c0558062942731bc61486311925277e107884781ae04da41bc0d703550b4e1698de08ff322bc2a1466b8cd61fe46d481771b651fe60b788368cd7061472c460b8c16185660e8c2b0722306a305c57114ea32741d2838f195d148661c839118c10e9e60f863518dd0bee17d8cb286230c8436880ba85f70bec31486370c66330a17dc2fb0c5a) (ReplayFast.packedGroup 6 0x36a0dec44d088e4aa20d9c96512ce4aa206dccc71bd502e6029835900c60cdc1ef82150412083c039827302b200dc19182cd0496094404980d306421b4406e854904ee09d41f0876d257210343d880b91f6d034e16682bf186e05740e2838e806f03742a4827104ea02f406d80d31c4204a40d981bd04fe07dc0168037105e244c26588fe83ef414422289070ada29d401283eb056a05cc76741bd92f24aa4483897b12c226444c1898d12fe1b9c29384cb01e621ba0d9c14d052605d20acc06306b20562039c35900c601cc0acc3370f7a0f8203ac2c705d501ce1ac8063066e0f843e1805300ea05645d88053175e01cc02981b3171106ee3958551077e47c20d9c35900c60cdc1ef821500a62eb4029835900c60cdc1f083df03d208242968b770f12132c5a488c1111e16742a8835900c60cdc1f080530f622eca0acc07307260d64031833707be08545ef835900c60cdc1ef8209170a01cc03a83b71722014c1ac8063066e0f7c104820f042a03742a481591c4204a45eb415980a60d64031833707be0824107821501ba15240f483e104d20b3419086db0e0205648b98c3682b314a43c481590026006c053809517c62f9431a8dc3027a0d4445b8ae303762df46d3407581ba2f54039805301ba01d203bc551077e20c203ac393175501ce1ac8063066e0f7c10780dd16ce0d64031833707be083c10a80750c9e01cc1f0820900a61ec403b413d89961c2c513859c80ef01dc5b540b99822152c1ac8239096a04a44ce407796e21d0c37380dd037901d6327807300c6014c1ac833707be08241f0820f042a03745b987a916d61874238407386b2018c19b83df0c4a01cc37b817502520c82039c07306b2018c19b83df041e20da039c62506b2018c19b83e10f120f7c1078209042a07a402980dd0e02467c124909104b60c840698125025205d44bc8ac30f621ef411c8b7f050224dc220845d0c2a31dc4ef8a13131e2d24513859e80c704f43128bc9027a02e41ee8521062207dc031862506b20a7c82b807700e601e4129824300ea04fc319898d131600b209fc985121600b203ac97512ee00b2031c13d01720f7429081f7106e02e41ee8521036603741418549027a189418881f723de0f1463f8b0100a60d64848813f04560e9c1d580750156018c200860b13bd0eae1ac87010642467c12d824901ba3ddc5bf91f9088a111c2778b40874f262c1d7896284571c046af85d720720fac20183ff0d263ddc2258b40827f0d643808321050606cc09e862501720f7429081f7126e299481c86a907ca0494094813f183e2dc431c8b5a836708ac80d813d01720f74290831103ee47bc1e28c7f01ba1ef41f281b3123e19f439985430bfd06ce06e812912f218941ac812505461df41d392970886036c1ac83e30dfa03743df8bd8827b0d6409e86fd20360eac0d980b907ba14840fb80dd0c3b2d9c3708b7087571ee430e41b3827a08ac0d980b907ba14840fb91ef078a2c0402980dd16d606f60de8b6107562d9a3dfc54308c6145c4578a2b0eba47e41148a69100108ae10a87bf07c906ce0fb80b907ba14845b8413d81ba014c58091ef078a07dc05c83dd0a420d6409e90910506193c0d98c5f182a324463a8c8d1906154437386228367193c14180b907ba14840fb91ef078a2c0402980dd0f8a06cc115883b036f2b2c6348c86836703740fb80b907ba148432787c5036e06ca3e2c6df0dd631e20dbc0dd00a62c048f783c503ee02e41ee85210506193c0db847196c206f45b38b710757188c5ba41b7896e31cc37581bd16b906ce32780dd00a62c0463f91ef07560f140fb80b907ba14841ac813d21220a0c0db8311027e1f142388125063e0bbc1f286db0d661adc14f81b31c1a11547ec41b38a92260441d89ef12be303c63e8c79036630824f7cc13190e308c0d98c8a92bf149c78785951fbd20ee64c883b18f51f1605c83dd0a420374141854903ee47bc1ac813b07b62dbc3e2483b954632243118c948f8b40bc707413f81720f7429080dd0a9207dc8f78359027e0f6c3e289031fd511c606e82450a4225e45bf812500ae11c41f247c581720f7429080dd03ee47bc1ac813f07b62dba238c31b048a148406e83c504721f142b88fbf0d660bac16389ef089211c23e2c3c522524834235856e8473152c9068c10836f31046068c3f189a312c6238c450dd615443c688310c46234462488711bc6310c27887c31b3d06ce13583511b6222dc4668ae3106206cc0db8ea0827b02e41ee852103ee47bc1e28c7f1602014c09e828301ba2e4c375883b0a92284c3e285271bd63ae411c8c0b187a30bc2a8836d0c463ce461c82bf029908e633982d11f0a08e479c47c586b2318c64c8aa31876188c1548c950dee053415f8ddf1e763cf466385710d6613c4391462389961e44311464f86b21bdc19087c30c3b0f940948722827b02e41ee852103ee47bc63f8b0100a603741ac813d17261c048cf8321057e187410a83db23f604a45098d9f13be132c5af8c6d152d18760298359233e1c041908253049203740fb80b907ba14845c991ef078a2c041f2895f0f8a1524509864f0c3a1c6c27885711822384c22c8ff28c3b03742a48359233e05d42fb861d16e5193e25b84c902ea193c5e3495f87ca08bc06e805303ee02e41ee8521172607bc63f8b0106b2)) (q (ReplayFast.packedGroup 6 0x2c5c3cb8b3082130e84084890d0c4e2452096c12d03ee2b42096c629171d042608b83a1172218941b2829f066e0cec8f089710e421bd4366893306de0a843038f6d002e00a436091750f06410c31886510212299c096898506862532096c131025a48440c38b16821318a452b8109127a04c40969211030e2b32084c017005204244c283428ca32b143148aec8c63189439086f520860dbc1508017005201e44c288d911e224041a1c0c3249a3a2a08bc3a10c4a0fac32886810e9a18ac317863116622cb4568836f07ba299c57683430dd22e4421c843d096e13b428280651606045c4a64b918d562eaa3a6c6250056005c00f89f10c52189c4f089f707ba0dbc13189d50e9a461494b474d93ca27ec2228017005213fc282854113da2614493852701863a3a328c3a10c4a00ac00b805304c219443a689f10c4e27dc1b7908313aa0d841ca89dc8e9b1894315862f165a0dbc53382311e311946510862b13990e86312867f07422e4458041178186045a1d0c65104a619f433f88e912320e8447846519756194433e867f0c0e3db42238017178e1a9493d874d17a740d45e4cfd51bc92f1e1768bb1923224543cc88f894732b6456e878b15c125d64ba8a3897570fac7b586091eb92e0e5c189fa96032c044724b93887a140403d4b9187de00ac00b8c050de618025c7c62715b10aa615486891e992dfe5bf8b3a970f28a4512862f13992e0e4ee879913ed2dfe59b879915692df65508ad90f322b720c3c1871f3e166477c4b77888a00a4101923096df44546be8d81082235fa5b5ca630f2a29da5afc06712b12d762db92029537201c4128a9a968312dc1f683eb122a135c25f88d922522412597c4330fe92c06317891495cf007c81d47b38f6640ca2b9c4450ade15cc27589068fbf00c43ef4ae38dfa098a565c4551bb12b0e00b809495472a8c506838914a52a8e1c1838114092a5e54b8a0907422a6254bc389071a28b253ec3eb01b7036c8da42f988c610c41f6801f07d640ec05390a503920be4200883f24e129d6304891094d3005c829893f091929965748af314570fb41f584d7097e25048948ae4944f1be42fe4a138976134c4a24255888a0fb4246848f0df648120f6c44503d90916122825500590c2e0788353098e0c2c38749ef98ae277e1c0839918c526fe04585191cc926a64578a7c8e6704a4243819b0e65267622c8fb6932f47b46fa4993a4b2263e6bf84231f39262e4ad8dc6930b0534073498185c640d2418c6810f6a17fa200c36308011e8e39786f10f461d72196c54d119a4174418832d220525e63de835523bd25de39a876292eb292c3cc8a4892cb1e946b347ff8a3e49aa23dc3c5078602aa233c6e1240d0ec607783b115c5045e23381170ffe11ea4b1c6dd0f2e1c3a485c53d1215257e36891cc928f1a5c865490b8f76280a481c53f07b1234e0a88d6890eb083c4df486f86aa0f7a423c5130a8920f671c840c836709bc0d9483b8bf21baa08ec11d006d20de230864b08711b164ab89da8bdf03dc61a45e98bd21b142f74835941e09cc7ac47d588ae3d8a3e2c2c922aa0b523dfc4571f211df622d8f688e9b1df43a6468d8ade12d2200c2730801188634683f684b716fc12d42818c424214140903a8f7334cc69a87991a251ea619a833103c90d661ac88468efb1df4668878b199d1df63c9878f19b91d366708cd30f32337a399c8af016a2fec2a3472387820f0c4a346eb86aa0d741314301802e40d2161c74d0ea6273a128c2e505c6053475d82511571055e1718661010e0c0458482c3003a00ac05681571241000621080008dcf1cc44c9464f866e0cc4151461d8b0e43b22b2c56524a50b3613786891ff1035e06b82cc81f703ec95c41bb899a06ea30cc4bd077518562d1899721b241e2064c0b10191182e0ad866a8baf065428c897d0dde07921c7c193071d163e88e81b90162421a238c4711a5515663048bda8aa7115477a452d900e052a290c51b089d140e8e5830689fb472c0f0406180c2186482344f985c62c22238c7d501411136171915483e70e1c5d4413ba21e04ea0ddc52703e61e340dd411b8dc212ec08d883d0e1d100e1e38a6c88030f3c8e243ff86b61bdc075814c87bb13e472b43bf89ea395a1b3c6f506ce13f43914329862a354c194411981e204621ddc553077e046c418887511a509261b3824883031bdc0c043b78dbe13643884105820a441a1d7d10f006d0eae11b86eb062a17ac44b8834874f1bd427a8722822f03c425e8116871f010c78142bf8afe106492342b5a29e07f2149c7690ab109fe10680a684eb16a40e789a884e3351c8068b2e84d306a410b425b886a118a128c78b158109262818722848720844618db084731a043c58abc8457178c5c741f78c5a2cb20e2cba307022ec20dec56907a6040c3c186d5096906ce1dd80ef15c5061e2c785911de905f65ee8bdf0f162f820acc7010c05034e0c380d31b8a36cc0b28dd481b7362c5e940d381a62b9c6d540d382fa05ac6d440b99e720b3c78f40738a32145405d40639fca115470b4053888e1a1201bc35901ba014c031833707be0854104820f00e609cc0ac8037059a0c8c12582510126034c481805306b2018c19b83df042a0824107807304e6056401b8323059a092c128809301a60afc06e854901720c440d981bd0d0a) (ReplayFast.packedGroup 6 0xa44ea832713da19a449380e7018639e2193c7951e6227fa154c239037e099c8108d9f06ca27544ba838113b106fe11c83151e620aa41338239062a07dc084866f1eda11141f7802507d61a9c3409003064e27dc5968a29166e2d1c32b85d50f2a2b6458f8ec5124a0fcc58581bf09d6137c4aa8af3075629bc586873507062a520dfcf6d0cde04240fb8267055208e434083ef062a0fac3539003064e27dc32b8ad9166e24941f98b0b14522cb41f681bf102621242f48395096208bc537833507c506fe7b6866f021207dc13382a904721a041f7831507d61a9c8018327168e1e5458f89f70cae2b641d98273166e1ad422283ed004a3b142e885cb124a07a42a583f3161612c42af80ed06722704186809d037d0c9e1f6834d0f2627fc59a8a31167e195c36f85d515c2179443f88b9072a0c9c3888a7712ba12dc267889915f50aa633e823884cf08e418a826703ee04247b689dd0caa3cc455c866f07de0fb41f58ac10f2219f432b8839155a2ac45508ab50dbe17542f2889510fe425445c82a9064e24e48948aa907e6130c7c7432786a60eda154c6df096e1c4419383530c1a24e41f984eb155109261f98aa884730c5413381f7021219bc7b683ef07d6092415486550d4e193432b883916fa2dfc4f08ab904722ac455e874d11c61b942ea87971356152c2f28aad112a157482e8aa907e603cc261849e93c33db40fb82490caa0aa44f0898513d32d1c3c78b4293c30c5412481f705521a9c35a83d11b7e274617189cb9ebe266622a8de4924b0fac7ae4249862a099c0fb81090cde3db41f783eb13ba27ec5c181870f361a8c4f689f50d4e194c94686490ac2238c4f086cd13e226642a5855d04921b942ea89e9124e17941f980f3098a225482e849e862b099c0fb8f6d003e0c544ee89d1124a28944fd81870f3627b43538561139528967b681f704ce0c544ee8925144a00ac340867d139a0ffc1ca89d4944b27444ee801f170627dc3ce879313da27fc06a86a7139702b43904925888e00ac16082c70d023db4492818692eb111c1f780250e6a2a2490b431583ee195418a844700560b1c160826703ee3db44ba892504732ae411c8ac092eb07dc18a844700560b047b68975130a2d1c3c78681168526163cc87930d022d2a4bac44700560b1c492d0090d4e43c23ebc3d31acd1d367b68abd15721e2c3cb8ac10ac22ab218ac26703ee3db418a86a70caa25d457387219ed61b0671982f51e65129e2228029032e056a18ac3151eda07dc13384a7002e1a0481a44a785ce2f2432a82a9141a28a466b879314623aec5518a08862b099c0fb84a70bee3db418a844707de00ac00b80250e6a2a245868924894f07dc1338f6d094e0c52328c36d146d18ce1eb8ee8894f1a0447c88e9070623d218ac6551761099e0fb8447005623941ae826705520f848ef83e507820b1c32b83150496246447a838d11e10c5600f82e7053a36e410790f485531934029426791ca0d740fb83e107860f1c1e083ef07d61a9c340883904ce289451884a71401099e223802b058e23b447a8911055224720fbc1091ecd045e3cc879b163d04261f783eb0c4a042408b81f70d0219f43288267062a18d43198ad513c62782328c3ef0056005c1f58b37165a28a44f189f704c20e861198f18862b07dc33e86810212189422383ef0056005c01283eb04ce18d418a872f15122c3413283a10c831a6430d43a1802e2f4c51243158cfa1a047b683a10f261e4418a864113ea2c6c328846122ea1b02328c35d0056005c4bc826523c119061f783eb0c3e18e6199904c87430fbc1f58b3f13c627fa18ac3ef07d62ad44f189dc84cf19f47b683ef07d62cac30d861f0d320ccc19b8b3507c21e4c55841f787d618941f78109022e07dc18a861b0d561a6434d861f050a3db41d08b43168e1e3c7ae8f5f1572104c1338ad887430fac31283ef0212045c0fb83150c361a6c30f833706661aac34c82851eda005c31c8a39087210f413383a10a022b4a318cde507cf11647b143a1a4b61ee45a5879b1581099e1f5843d066e0ccc0158017003e099c1f34315850a18947b68017003e0fac59b8b3b0c6a18e43cb8b2b15aa2c6c2308b93106d07de08b81090c4a3db448883ef07d6186c1f783eb13c61a644fb89fb0f1627fa08bc6251eda0fbc1f581170c36278c30f86990c820ccc19b90830e4e07dc1f08abd13ba2ac456086370f1a2a8427f8aac83ef18941b780170056098c7b6818703ee2cc478c823514e507de7b6879b0f1e2c9c59a84ff0c6e2f3a0c3c9fb0f1e27fa096c3991e322cc411a89fa822f2444084c6251eda00ac00b83a1022e0424096805304ca272c37e818703ee0c543138793166a18a639789ce862b0e8408b8625025a014c4e5891483ef2ae43138ab0830f045c3038343175504b608b83a10c0e18947b6868103ee1c1c3138187025a2cc423087990d820d0c55841f7922a0c5408b810904961a041d081f716620e6453341f7822e0c54084824b0d020e847b6802b002e007c014862903ee0a1c48c879b105d07de0fb85ed8732295a18ac607022e04243128b910d820d0c125822f07422ae455886290baa0c521a1d27b05da45d218ac66f088e1c844b886db0dea17b444e87d7062a1eb493d86a4862b294c5508aa5062a141449c41f7966218a456e41878c4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aaa1e1c025042a24541dbcf6d06bf0b6c3cc891886531e44560430587a21a7475243018ce23da2176c5d50bd50b6e0cc88f8841b3db40128c1904190a161f58f970e8a3e4213fc06720c508361068918842b0fbc3798602841b00942ff41ed8056005c37c8ae283d73ba475881651cf106fe0a281eb1d4506661f281ed004a005c0cc83610ca6190c0df80950f5a477c436917508c61afa0dfc1bf004a06641b0844700560f848ef828505d506fe01281ed03321954180802b002e30143218361088e2e543d691df15ce0b0450091750e4106660df8301004a3db41068ae703320f0c93d91df06aa468c5ca8a29143a1e4410a869d146108563c8879714622594516420d837e0c0401280170c7208341e1927b23be0c141aa89c304272e54474420d837e0c04012844700560b0413f41bf83da009400b8639037e17fc10682130d5e08548ca893f088e00ac00b82eb05de0b1c1e0887310760f8210ac5ff002e2b9c4a1846324f625e43258a1e8427009435f81ed037e17fc1068f6d0056005c00f8029127e0bac1778723122a20bc1f087910dd62474397891e841b07a400b83ed003e00a41f5890b050608342df85bb0a7216a449f91810876038c25682ef203608bc48a88d911e2238447e890117a203be0778328837f18e40f68025088e1114015801700520b6c35781bf041a084c0cc815b012a0bac8ca82c7078227e410a41bf8d5e18e47b684470056005c00f81bf078e1e048ea83e108c61cec852864b061a1bac28342db83da00947b684470056005c1f686bf076e06fc1e382ed0d3a0f844fc833506be0ffc04a9053031e24fc80482c705d2098c32585f9139e12443bd8ccb0a220b6c64f8b2287ff111c1f7802b002e0fb417582ef143e0b1c2fc9068876f005c10980951d21085622292051eda005c01485b3042a1e14070866b132226343c589948743005c01480e109ee03a213fc27f11d10b4e1f783eb0c8107b67b380250d760e8434e91df06c20edc1698017003e0d7c03d8355066a0fbc1f586390c3e1b0c1f28f6d07fe118c0df92970bfe07b482d849f143e09fc5c341ed888a0fb41f5850b03da0814346449f888e0fbc015801720b6256c50f90c087ff0f942228017005221b423085bf041a03843058936876f0f947b68017012a24fc43685ff037d0e861f783eb0c72187c01286bb05a6111c35287ad1ece0d0e580891085a70fbc1f589e306861aea142c3c1058d09fe6ff8cc705a509464fd8add166249fc53940db9e46036a0dfc1bf04a22c9c3c58b2284a31e443cb8b4a837f2d0c5a3878d163d066600f827e822f0f0c183410987de0fac34d900280a749547614025804a06fc0848f6d1ece045c14280530d4e1ad47af83a1045e066455e8ab1046a294c0a687490e9a3d8c22a8de505c609442538f3309be29ea0ccc1091ece045c14286b51ebe1a9c0298445005211546f282e31e660edc1e183c507822b9c0b08198876f045c142805302123d9c35a8f5f074206fc22a8de505c61a9c4fc83e106660c1c5738721148a08d451a43a1822e0a142238f191cc237940848f670d6a0e0a142c117004a06fc1db868115620a14015801704c20e8450643b7822e06fc142802b002e1a041308f1912da0eae91b82310466299a0ccc7210ca23ac208bc67d02123d9c1f58f5d004a06fc7b6811703322af435a86490c7e3d7c55c8b7f082a104436e826d1db906660df828502123d9c0cc83e4822f04247b385f51eda0fbc1f6811715ba192433f8a39142241a41c88a7e822f04243258f66804b06fc14281091eda0f540128f670756045c096819983321ad47af419987d63d7420a84111ae206647b0412d8c9619245be411782123d9c01284470d6a3d7c08b8e611331045e7b6802500a604247b386a7037e0a142228029025a045c1db814d07fe2d0c59189850ac2127c7998ebb1532058426fc36d1d61127e012805302123d9c35a89d087ff3db43cc838713d241dc54a43b79eda29cc3c7838714ee41dc52741178f36045c0a68a72875718cc7b6438388aa3d7a18acb5f15b90aa60f18b4b0f2a2c8a0f1c79b0f1e2c9a08bc79b0f3a2d0a075c11716861e74591402582123d9c7b680eb004a1bf44e7872f0e6a078c1c18a950f262a720f1c1e30d0228a20f1c793130a28c20ccc017003e41ea012c1bf050a0aa40758f6d088e0fbc01286331e322a247b181e3033239e41898a6f0f3a1e4c5318a770b5e1a9c3e94199802e00a409480e10332099a0f1cf6307da3d842c581e3062a0c9e37d848a862b005c1f6802907d6039c074912904222c7c532823989762bfa0f1cf611ec6123411c8e7881d706fc142844707de005c1f6802500521bc40758d9f03c60aa4544848b01ce3d8c7b08e791e3208e623a831314b503ae37881bf050a00ac38e8239029a17dc34080ea84cf11646f242398de206fc1428f6d002e00a413382a9047213fc28280e7139e1cbc5b58e7906263c6211cc1bf050a0aa41338925002e007c01482390cd2039c04086b51ebe35c473c8f19082a0c4c52b42a98056005c2fb826284731bc411c8f6c84cf1bc47b684f50473273c4ba872f03ef2dac0fb879507022a720fbc381151506fe7b681f7062a08e413381bf05520eac27a8655064e27b21d5c3b7075619544f243b7805605342fb86550d020ffa1d5c655002e) (ReplayFast.packedGroup 6 0x46f20a2c035140d04b60c1907c81d30eac4f889d5046e273206ac0d512ce0e4c50440d5874a0e444b740c5849e0502056c3ed018902061f5846109e501d61a583ef07d60ec40d9826b122220e447240259eda00940cc807502c602b406a808101d204b410681451ed2061c5a587451d1e078c27a848c830f3db409682db00ea02043c781f6828b0aa45608abd0f1a2ab2096c0ad0de203a403a8163004a111400b80290eba1cd40af8095025a06140b78dbc825b394c0b98dae81d30204056807502c6005c01480e88103009404085ff015a1bdc03a8163088a005c01481811672038c1a28542810305147b680d5025a02b44a7818706de190c3298d9f002e007c1f58b4b15ba2cec3ca8b23068a13a4040831520c62c3a0a2c20b025b03540cc8f6d15822af43c6812d15590356056807502c606640128f6d088a0fbc1f6802907d6085406a8abd04a21bdc1b7906902be29ec0968aad0a8a14ac1428ec7028a194c32189ab15422ad40de824884a302b403a8163002e00a412880e981d20d9c07042518332085406a8abd015a01d40b180251eda083460c4215815a1bc431440d584160352106c44507da15142a386f509ea123a105c39d00e9035603a80d503ef0e5c53940d5815a01d40b180251eda11141f7801707da007c01483eb0dee0dbc6cf906902be04b42a2894f0c86194c10580d5010219ac071902303ee25645878add13f609fc59d420b80ea058c2228545015a00947b683eb06ce13c40fb8b0f15ee2b745918b3b07e614a47c841f78f360a1457f8acd07e62c6a096c0ad06b601d40b1801700520d141d380e30301035606a807481d7094454040c589ee2262056cf6d015a06645d840ad825a031405640d582c62b0a062c02501d601d40cc8f6d11f21bf43148793070a2a72056c07502c606647b68017005202b407486fb018a14e406a862904a1035655687910c522b02062c07502c6005c01480e90df606640128f6d07da122c3ad83a10e5e09441948aac815b066401281f714a617fc7b6819900ea058c00b80d515821e445568539154a03141cf838b141a29ec7148735015a082c72f817f012a36ba105c029088a056c1f683eb0b76082c0e084b114263a32056c01f1ca629840b489ab015a397c70d85a91a4903563978163088a00a44e786fb0a8603540ad838b201229ea0fbcf6d07de0fb43c981f70df6123c248853904a21cbc4ad41f7804a17fc03a81631eda11142a181f707ae0e5c1c28e5f14ee293c2d488a883ef058c222802903c603540ad9009070a293c0628a8283c72bec0628a76825b01d40cc8ab9025a0e5c537412d80ea066455c802501d60e1454a40eb8dfa21ca03ac199004a3db422384450056005c46e820d05b607dc0f18215051603ac29e853f04a21cbc798891f00ea0992075c625045e00ac00b80eb0a7609bc5c18263025a18fc5bf826d122a1e6457b86e1099e44ca137c62507de0fac326865710722df45bf828d10fe22e4176826f14dd0bb63cc8af714e6133c867428d851a1e6457b8b310baa1b842f5428d965a2d0c37282ec8517078c0128f6d07de0a2c2fe86f91ed20a343a38b42851b00947b6828b07de17f437c835e851708540f181f705b6083446e81991eda0fbc015801707d6098c4f1828b0f320c045bf828d16610c063ce83ef07d6278c29e849f16360a363138f66851708540fb802b002e09940f182db041a23740128f6d088e1114145853d0a7e0944397928d00eb18cc85a90d1201201d2145c21503c629bc16d826f87322d0a10ac0251eda078c46e820d042a0b6a0f1c1f7041a237401283ef0056005c137828704c61bdc6cf818103c62ce40cf87a313523a42143c3ef0de60a1a0f1c1e31eda237401581f704de005c602890b123200943a38f6883c700ac0fb826f002e08bc16d820d0a4a23740128f6d03c6246429f86f10516098c1b78d9f0302459c31286530c8612dc05e828d0f2a2472146cae913da0d244a48acd163611dc033826d051a21a2145c3ef050f19242fe426f85b608347b684451266252c4b886f50a8216ec31941f783ee05340fb82db041a23740128f6d042b24543cc89191eda14f437e88a504a107de012821503ee09bc143830116850a1e1db826f9eda0b6c0fb88dd041a14f429f8215004a09bc3ce8a6f050e08dc51482ef033a18ca143c25107ae0e0476f8a95216a4022137cf6d04a21cbc4e786db1e62298c5748b1f148609bc4f682350c6a30a425b84d3097625244838afe84df3cc4521872f139e1b6c01283ef07d620e458d862704de0a1c14586af1ecd0a2e7988a43088e00ac00f89650fa60f3459282c70e410a1e1f783eb10722c6c3138341050e22dc84a90d30d0e1afa143c3eb0e22119c25b84cf12923334566425184a22c9c3c98b1e84a31e743ca8b4683ef094446e820d0a7a0b6c0128f6d0de2273c3d1873503ed094610a85e105b6129c53983410dda0a1c56e83c313f6094411a86370c862cec13685d50bd62274410828a87870f0c1064287841a11141ee89fb050e19642a043dd841a08d41ee86531e590f76222862507ba0ffc2a044a7842a009418043c3804a111432a897112961bd42a085b70d85085616d820d11ba00947b683c307de14f410a91f3093f2c5c3ce8b2c842b085458b87950f462cd21e1c3c312190ffe1f5865309fe)) (q (ReplayFast.packedGroup 6 0x2304466905d111e126c2cf86c916362c9c14a8a42818707a4012808108ba0fbc1f6821f043a030c3e48341120a03b42a587750db21b6c65a80250f120cb41738119122a1c3c460888f0b3e2422076c08108ba009435880c30f9208741a0890508c61adc0f883ef166642fc36685fd01da0cb408c81150dba1b94596411986a60d2c55c4115865a0b9c0158447058e00943c481150e1e245208ac2e701e208741a081e9004a1e2400b83ed07d62304836888f0232045403280bd087e142c2488525127e16841758aad07362872076c0250d62087485f86cd166609cc18282ab039a4a3c19f821301da24e449883811269084e37486dd14dd03b60f482e701e20c4408a80bd07da118c1f5811900ca10fc17c84910a4a1174012878901da084c2d08aac85cf131c2608b1e842703c40f4846308ba00943c483ed07d60c4408c811500ca02f421f82f90922149407685a102270e6453140ed804a1e2444688bb0e1e084a061c08108c600940f88447088a0fbc1f683eb06ca19643d5854101861d0436c87150dee03b419c913109620e2c480802b002e007c0148349123a0d1441740ed88c64a5c10e80250d6e117422380ed053e4784089921324e61f14148c2e711d103b6032821d03d200943c48291052e4634076833c87172aa41afc39914bd0d2625e84b912910d162a685271fcd0cf60158017003e00a447c891d11b220bc4808905069613342a68892822711141f6801f07d60a7c8f0833b207612c42b581e68187087410f83cb02a232d41b28463088a1b34392843309da0a8c2b5833b06450206012878903e20fac0158017003e00a40898767068a0d7c21c84b7010207a42e387c90cb213b44178901120a15340614323803e0cf40f3830b84e640ea061c527050a222c2ce408183e20d7c1a483eb08720d140898767004a11140158017003e00a404087c9105e07ec32c84ed0a822404482856b0a4e1534786408182260d1447c83b303e20d7c1a488d907d610f40328439004a1e2422387c109ce020448a890512021b746d2830b116e02f406188cd11e243248a483230d0e1a1435e435f822607c41f783eb10720d7a1b3c30907921eda1afc767088e005c00f83eb122223f453e807d06be100435288ed0d123f1c7cc84131f4d0d7e488876707da007c1f588e10ae603ec48283f313a50d16089872b004a1e240f883ef07d620e40158017003e00a43e187c7068a29f403e891111fa245441786dd0c5a2d0438588b7119a01dc14a88e1080223b21adc01710ea02521a2c0250f8e1f0c1ae81130e561e240f883ef07d620e40158017003e00a421e84390692019425b8911122a20bc46c835312c622dc46088cd20da01dc14a88e111da0f146508905023207a41ef429d8dba00943c483ef053a234445d870b11d6189c498894d04a61c04300429d8e5600943c4807712460a54496829d19421a1c4a2854d0ed50a5634483bc8227009414a802503e20fbc1f58839022624743d587af03f60d141a4c3eb069107ee0158017003e00a40fd434980f210f2089c91d004a07c41f587ab0f5e0d2421e80790872019425b802b002e007c014891511f220bc46c834d12c60e6c1cc88c111d223c4836824b06ae0c7405e8112869300943d581f107de0fac41c8345922223f448a862d1ecd07ee47c882f03f62362196c939070e24d2188c0250f12200c4618af504272ae41c38a9483e3084c0f88025052b1ec448e41f18426246401286ad0f1207c41e0864d0c4a0fbc1f588390e560a547528911121a23b4166868911460ef214ac21303e20f041ae801f207609cc59483de83e3195c109835d0c9a195431283ef07d620e401287890f8e1ec448e829516762b745a18b3115322c8c26a90d5116e425446682cd06fe07c4525854d138a328458742958c4a195c32a864d04260d7401287c70f6224743c4872b07de0fac41c802b002e007c014891111fa245448688f5105e13541dc90d5116e425446682cd0ede01dc476854d11c232844824213802e0094359832d052a40d41094295804a1ab400f88f9052a40ec13991ff12320e1c47a429d84e64a0214ac65711fa249447c83ef07d620e44888025065a1ab435987890c9a195431283f312322454486890506220d3414a83410e1a0a7447088b711863a9484a884d11da0b34802891d0f5e24221a0c02507da0fac08184b1096a16b48e14295804a19541f783eb1072005c1f6801f23020a5448380fb13ae13ac3bc87c8865b0cb412588f912320e64478432d845e193432a862507de0fac41c832b804a1e2448c8911122a243447c88e90dba0d3433985d50e1a449c2f343298a0a01e494b426b804a1e241f783eb065609ac136832911da244448e90030d0e4322119c3eb08762dbc47e4231845e08c411988f1233e2432194c3ef07d609ac13688ed0d46244218ac4b709f613bc48089050a4e378c23c88e1017a482a188c3ef0db61b9436e860316590c0600b801f20cd0bb64d3838d134506ce28a81b285b7112485c425184a21fd2155c3d125610aa625b8a64851b132c515428b872e277a142c78d065909fe1f6852084df021c49042519c62118a124c39b0b1101de3c6807681eb03d418842158b4648a2106c46b0ac9082e1e391e283ef109493b41e3859645ea0ded011055506ce36a84a08333169c3bb4187a352) (ReplayFast.packedGroup 6 0xd4438988b711862334426826b03160564417815f0f62247403b88e101e223d41bf81138a96153409e890481e308bc03c81bb01e2044c7ad8cb483770f1400b802906aa0c7c18e83df248a1c0c08e80e282bf00ac0148017003e20bc117807911ca24541a88919004a1e2447c87c9200a23841c388f5073623a400b873b196a02541774159804a16e48a58f5e815b095c056411980f2239208ac6e30189044e48c88f107462372081c3c106f103c647288f1046a2432076c55111c102b61f78158810338dc17a8f3480f324640f883ef07d620e41f68025010201e423087c10b8616c425680ad122a244447e862d1f5d02b601287c101da03c448a80250f8e040c5508ac909762b1405685ec8207130c2678aa915ca02b41af40f1802e007c1f5807d12a2255449e862d119503b60768ad9098a2c2a076c4c709b22b22061c33506760a8a03cc0250102118c03c80c3096e03c407687ab16822422079c2a901e6134c2668b1e81e712dc4a4828d12a903c6078865901e625141a4894081e703cc1a484c115d103ce57f84cd15c903c607882e715fe135c58540f19292255425f894481db11141f683eb095a12c4081856e818701e401280810d6e07c407680f1004a01e407981fb0f620d74061808108c6111400f802908660f7c1e291cb078215bc0b0823f11c103ce061808108c603cc2198ef681e703b403c8081004a1adc0f880f1804a1e241f783eb1072244447c88d906ba1f0c3d882a30232245448e827306a61c3c395829511d903b603c80c30102118c01286b103e20fbc1f58839088a00ac00b801f00520f540fd80f10866193c07686590f5613b441f856b067609cc81d81e5123a2364417890103762382078c3eb1e0e3c2453a8f0081db0f540f883ef07d620e4150822f07322444478891504a6092c4868627065501e6061808108c6009435b81f107d60d8c194807902320a8421f9057045e12dc19d8137017a03b427d80250f1200ac00b801f005220bc48080f1122a0d3468f40f1916e22e482e83b5062903b60128789122a0314478803711f103161a38d9911d5030e0408463004a1ac435b845d03e20fac22280c306c60ca403c81190c9e10fc25b91c909de13ec09480c50f9207a42228017005203b4101809501e225cc335815f21ca2cca078c39d11b903b6222856d16661e1c366832105da0e2c012878901e603542a7859f01da22345798aa511760d3438740ed804a1e243d38871111a167c06ac113155903160128789088a00a43d88209041e0d6c0ad866b132a25ec4b083bb12fd030e0f8808108c6030c1ae8445004a1ec406a856f022a1ac41ed801f014e3a9410b80ed0d6e1f0c08c81e908ba0fbc1f58839039a03c418280c5143103c60158447058e0464012835d03d211743c482ab052205b411682eb01e229a2116ca97140907360158447058e005c1648cc7072240d46f68935053a2a1a08ac3ed07d60c4206ac0c306ba009407680810d621adc00b9245012a0d74012924507b6045406a413d87da0fac08184b4822b111c01582eb058e09cc0e68ea481db07c401280810d6e030c3e1811907b61ec41ae84630d621e241f783eb1072111c015801701da095409e837b06f224ec09f82c123ca093c125822d160e2c4c4a28aff161628fc39584d7022a0a563658294845b0fbc1f683eb095a1b642708704827b020401286b101860d741ed825501da1ec43e184630d6e07c41f783eb107200ac00b83ed0d9a17f409e893b0aee04fc18882eb160e2c2c50c8b030c4e08b209fc445038e15ba09ec1f1004a020435b80c30f8604643d8835d03d2118c3c483ef07d620e4222802b002e007c01482f90a9615ac2b781cb248a296404a854501c619ac4c18989131a25ec09f85270c4e04f217cc02501860f6c1bb80810d620d7412a80ed0f621f0c23186b703e20fbc1f5883907da0be41828311896a12b419d8968860b2c1c5898aff161628fc58189b30d12189c2a88ff685f3111c01582c1003e40ec1ae8445002e00a49228987012a15144bf91e5253a19aa12ac01f1d4a029c86f90a504a903b60f8802501021adc06187c302320f6c3d8835d0d62111400f84950ad603b475280a721be09560e4832282330fbc36d86dd0dca17f459640ed803e40ec222802501861ec424a856b0f860d740f480810d6e11740f883ef07d620e41f682ab0522046486686cd0e5203b425b8c07159e123a076c0250f1209540768b37168e2c7c524859f22020a52148c4450a82142c4488fe70e963fba08cc445004a030c3d884950ad60fbc1f58839010211740f4835d0f860aac35b80171276392c3c483ed023205b43818545063e122c48a824b096e03b44944119804a020435b844501861ec424a856b07de0fac41c845d03d20d743e182ab002e24ec7258447005604648f2829085570a744ae854d12910a7614e80250f120b9c08a88b71182233444782ab16362c9c521872b05290aae01287890a9a153c2d089c90a5649144ca429d968e153458f41198102007c81d802501861ec43e1835d03d211743c481f107de0fac41c811903220634078848c84ab25444ae8949053a255208cc01f2076009406187b10f860d740f4808108ba1e240f883ef07d620e40148d2904aa03c625b891501da25444ae829d129103b607880ed022b0d4c38740ed916e))) (q (q (ReplayFast.packedGroup 6 0x247447a80791202243448886df0c4e188a03fc07f02be03ac7b68037018a046403b844707de00ac00b801f015a1bf468e818b043a01ec46982c501b6098433e85fd0d72192c0ac40db806e1bf47b687a50f6a0fbc1f6812305861b6416a8729145227345188a1d1442050c6e140ad80fe00dc1f7802b002e097405680e90df20452056c119018a03ac0af807f015a03c4015801704ba3db401b87a50f6a01dc22383ed003e06a406d813f0d9a1be43a980f3196a087409482c1021203ec09a92891bb504d65148a31142a266c50c811b869a046a094c37905aa0f2451489cd1442285450081750c6a309a06dc119018a03ac03f80ad01e200ac00b825d1eda00dc3d287b5003e0fac0d4813f01e625dc35986b701b503ce08c81a9018a11140148b7702c203cc09e850b1e5103c603f80eb1eda031408c8037088e00ac00b802907d60634073921b0bba04a409281ab01db118c35c843e815b3db401b87b500ee1bec07680d901e202f41b484b70159048e1f781158cfa180a056c91511d223c44728231022901fe0af80eb1eda00dc3da80c502320fbc00b801f0d020bbc175822f02461be488680ad049e25dc31286b90c9604d403f834d0356069c07680f1017a12dc38988b9211e451c47841ab96ee04a411941a781d63db40628159952608ca091c03702321a0417782eb02be03ac7b687a50f6a111c0158017024607b413189770ec60b1c3948109031624541a68909034e05640a1891c834f2cd44f88aed02862d220c5c0df01d905666e1815913e9050e1d988b7119a01e43b74123806e057c0758f6d0f4a1ed41f783eb10724ab40918b1f164e2c5c5318b1b069a189c0ac88b70702425454582cd1c52290a091c037255a0fbc1f5883902321a04177822f02be03ac7b687a50f6a031403b81230e6a32d44bb8e2907b2087436d8915003e0fb4222856f01f60d340ba870f116e2334482891d069a0ecc2a681430ee22bc43448a3c8287153408d8771137a1a244cf4123826a048c5338381151904d653783811529048e0918a6b07022a42091c6df069a189c2ea8159117e225c92085e681d701dc07588f9026a2422075c0370de2048a062c0c501d6048e0a8890881d73db407580370f6a2452075c0c5023201dc01b8447005603ac7b6818b0c52069c0d581bb0246050c05e8a1d155a2c9c340834d076625dc3b182ef05d62a2c394822f054e0b1c1b8810910862c6c28688bb228e056453180ad162d048e06280eb1eda062c01b81bb11d204640d581a702860314075818b006e18a409184450d0225dc3b182eb23421ca415381cd108223d41d68370839b0d3446788b91a3e073454e83b30ede152c2a6813d150d07364678381039a01e41bf41cd94ee037c57d4123806e18a47b68077088a2b040d381430376283434089770ec60bac8d08a7b0e520a9c1dc83711082233c1bf854b027a048a0ddcdcf05860b7477740eb8e0e03aa0c5c037023201dc0fd8d1d121223e401b81f511e22384469838111e905d625b82a9120e062a062c0370de2031448a89091eda01dc3ce88f8818b00dc37e86f10df6046400b80290356039c0ba80c5096e0aa4483818b163e12e4585418b899608e20bac0370dfa23c2062c03703561bc448a80bd006e1d4c3c486f90db601dc062822f05de05d45108395156105d611b88e882bf01dc47c41598dbe189c38640eb80ee00dc31480ea82a301dc47c80370f2a18a448e41358f3a245208cc077006e11140148119216e34ec47c88dd026a0e5c4784135806e0fbc1f686fd0db1046608c8077006e086c6b488f511f20e1446e4123955215345604119934a2372078c3ed064d036606c80f082271ef41f240f18df603b61f6853f09210356378891480f3044c0764077806e1ef4012403780f2239403c807701aa005c00f807f00f613ec480807900ee03541808017003e01ec03f85010a0a009401b87c905a613ec2228ee51232046429383431f7100de03c8017003e01dc03d807f01aa13bc09181350262141428084b7123200943c487b1006e084c0ac80f1088a15ac1a8870f116e057c0a88a5f050a29da0afcaff164e0eec4ed89b682a30e8c1c68151150e25fc1e0887482a341746f1828513922a744ca81510bdd056603c8017003e01dc03d807f01aa13ec480411980f201dc06a8017003e01ec03f8501121103c603c8017003e01dc03d807f01aa141448a40d59232009403c8017003e01dc03d807f120e03c408c87c10f86194c0ba815901aa12e4482415980f2005c00f807700f601fc08c8653207a240208cc119122903c608c8079002e007c03b807f01e2194c48a40f19f5e05640128079002e007c03b807f02be03c20acc079002e007c03b807f004a0734488411980f2005c00f807700fe00940e6807b120e24643c480650dba056408c81bb03163d820e6c3ef07d6191487f861a83770d44136862f04860a3a0c5cb1b097e2c1a0afc3eb0d661adc21c415980f2005c00f8077004a01fc1f587c708c220dc21c86250c8a046447c80250f12246436e8db1117e207c1a88079002e007c03b807b00ca2434488839d0732435c46e88f1045e035a03bc3ef07d6009403b86b90d6e1ac430d89111ece03c603c88e50c562c04143890c80ef2464012878900f223940158017003e00a41198a7d096e1894359871b122a) (ReplayFast.packedGroup 6 0x146422e83f10b823db40f88625054210f4135885d2026214404f90f3035a181c0ad892b0d0219fc2a28547077e0bea0f8c1e31f1a058412a8f650052065c28c82331ae23d9c73c8b1d1ec216ec2a185450be21bec23f81f084d7117c12ec5831ec90956014825d1f1907c63a890b70db2009c0f84201832e091207fd26d0b52071c3b680ff1d7615c202ac0550619078e75884531ed2025c0f1820102d208cc73c8f19089a2afc799420183c609547b482331cf200a40438d7120d608040af8f6a84ab078c0f483f1011e093c03441e39dd2078c014819d1b5a3da20f1cee904aa078c7b4802904bb0b8c88c41e380523ccc1818d7103c63c6212ac2331cf1093e04b8f68848b0b8c04c41e3806601340f14243807a069404a40f7809e03da11ec58308bd08d66eb858524cd08ce4558028845b0b8c330901f252507d6144806a83cb147408d40858a3a199408d40699bca00a40428453046601a477481e51ec2424c11e8fbe83cb08cc0348ee9045a3d9c11a823d03ea1a9c0f28e42847b1a9c7e042359f621a9c7d7423388a6021c0af8f6880d3114c03442019cf23ac474e8f6480d33ba403488ab04023a4c797804f04663f0481887e90fd6201c0fc8e6d235e3b348a68d84846700ec0438513027a168c0a186630cca3d2c4ad8223216600347664201810e057c3538fbf20621fb440c86a9036a161473c823902f60802104c58524ce40c2034c069046636147e2820884671a9c72080e91b0501a64558f691dd21a9c043815f1f7e1614034422d9e5a1a9c797408588a63da4012c029004a3ba40428f6b045a013c78c8d71007a3d842ca841101aa3ccc171918308be08d4758422d882a0194774845d115604e421d8e79045a3d82042c025010a08cc78c423590ca40ca119cf671dd21acc11982e31ae200f48a0918302c608e47b68eb10b3240cc0d7913484673dac027809d06121c8480b87ef110e3db42cc8aa707ca08e467185a301aa3d1a042cee9115608cc04241e583ca0ba47d88d851156453406d8e931d9a285c7e041e5a2aa3612012cf691dd200940f282e3215a08d4359823d00d245546c14069882a44bc034423d8b2a16140a68fec846b3ba422e8235047a165420882e3215a113409c8d4f0876053408685cf17f108f62268d80846b0b8c8568ee908ba019420a81391ec21654088843b17f205342e741e5804a3c6411a8243047a38cc8a6813b03c9090e7748415006a0a647b0423d8d66360a11acee908ba0f9411a8e330276173c11c8bb70b2a486211cc3d71ed908d611a8d70827700f4043908b1156014450783071b7e0ccc13c813b00f508d611a8ee8845b04345a941e592a6283c84691cf03c1009677481e5045a1acc012844d1b05009617186b3215a10540a6806903f22184012845e80d3013420a80691d0908b62268d7105c642b47748085809a105404241e59e3208cc1168ee9046a07942cc85851f8507967b68d711ece3d9479983e50c6622ac8a6843704462ed473c81e51d6108de01d81e2846b105402688ab010908b611682338d663d9a116c22d04631d64675422d8a26021c109c11b0366356a042cf6d1cf201a404291e883cb00ec0f24209807a1fd4721400b801608f20fdc0b3026b1bbc09a41f5806a2b5a0f8c60f100107b692e8eca83cb39b4058880f10120fd43e6412da06606bc71d812c839b05a41d44115809e045200bc017048906ee00b86e68357005c58241a9802e0eba082c017020904ee00b813a834f005c137418d802e391a0c5c017080905d600b929482c3005c6e0415f802e49820acc0171a85054600b86a0829b005c23e4143802e271a09fc0170e6104f600b90c2826b005c7ee4129802e1a52091c0170925046e00b844e81a3005c068402d802e00b208cc3d30ace00da08ac2f5156d04261658ac682030bd445840fb852e2b4a07bcbff1679035e192814d01ae121428840f3879e1f4418640f1a34e0b12075c81d055d03a600b914d211a014401e89530152021c04b926103c20cd407c86a724bd038639f837c81b7005c8aa80870a26449450740038fee000a06cc16f0b1d03561659072819f043c72f40cb8a2642ba062c017115902b60cf90ad010e146400b80b3008622840ad86ef03ca1ea407b8b050202363407082b910d501fe7b08f6308ea39e203cc78f0f262f92001c0cf0006032a03bc7a91aae079203ac01720ee49844544037802e29b495287828057005c04685a5089e213c83f402988a23d8a012c5851f7d007e8ce86b31eb5005e01280170f7600da00bc07711f200ac00b801f005220bc03a803702a21e7406a40759eda00dc03a874f0eaa273a03ac037002e01fc81a809500ee111401583ed003e00a41f588f9105e1a044188a03122a2d043c487a5015a23c403c88eb0e6a234c71488b7120623842b788ed20ba24046f18075120a23647ff8ffc815b01fc01b8017012a40d450187a5123a01dc47c8831122a1e24340802b0052007c41786fd1a3a062c3b188d912021ca40a18da480ff03ac7b680c5023200dc1f783eb0f6a1e940af807f107202b403b8037088a0fb400f807911a608742b780d901f6245448e88e11202046c48240798056005c00f8029105e24545a0891d11ea01e447885df11d502b603b80370dfa347466b818b043a094c469802b002e007c014882f122a)) (q (ReplayFast.packedGroup 6 0x30c19e8073089614544578a6d151212bc3828273088614c4895856280e701a417089bf06ee01ca126c06100d20c0412482e1052a26fc1bb80fd0eb2110c0f382c303e5079e3688335063212bc195418d88861cb43fe828f11f503f603482950be622bc039ce6511e623dc1c38681122d0186034830104920a5435489bf0cb616ec039824b018609341209263031a158c0f3827300c208748628a6d239101ce14a85bb060201a412482e1137e0ddc18f8759090a46cc2a083211c72112c0e2801700e603d407e821c86431c6418c8704863f16ec03485f3115e399400880230e66098c19088330ba60872124c069052a196c35485f30d0a092454480110046098432790c5063d0c0633f80690bf60a542f988af1cca0314043830111cd0d264ad80211a79097e12f8e3f1df606bc764425f84f238ac0d88e24825712ac28d856d225a15ac00c812a84930dbc19e825e80c30184124434794ba48247eb879d17cd0d166e581851cb509ce32780c30546402c13986a48587103c030840f058609244c78c1c868749647458e3d1bea35fc7d08d4b1d85092671c8248852b01a404b8294831b022402e821903190d0647988ef071a245a16ec0a723960b72091c0570d324584206842d02450cf641f904518b613b4030432d84960712195ce9b08110ca63ce8797177d0c9e5d68bb7070e2f7a191d26500590a3e7d4828f1f910c7e82788111ed90c765d78be5070e2ef218acf6d00f32f0403c8ff117790c4646f891311fe235c4088d20843f085c807821e85532d6c5b68b6116e22dcc5ba863505510c3e5b08b73070e2d8a182c3d3006d0c0679982d11bc90be647b88f3070e245a177c0e103890bb628e8fe082571a6409541b7836e2dca175c7b924b634c43c78d0e85cf0b547b642dda19602a434d919a85ab48245e042d385a60b541c68d0717ea12f468442d597e233c425e8cf285a733ec5f984bd19f9097612e8f6c859b0b3467c8d02859b0b341cc838d19fd0b36676838719e907165ce81c5070e0e645cd41f3976a07cc5e642c793de314462a8387189d0b0e71c840f09524962124ced7081108f611e8cc5049233dc1c48d00851f10846c3423d87aa49f466241f9809611c2034cf5f0d4e01a20abc92b21d501a6161826b1e4e0b0c034826b1afa09ac4e580290586021c0af803502ae07e47b9828908423dc4759920f1c6907e613582c31396021c014815f02ae00d428c81971ee60a242108f711c6a45146958ee903f21704430823d1ed9055e034826b139600a416182a1051e06340ab80e1058e0a2421082cd087a3d041b68cac859b00a414782c304d63b02163c26b1ee60b0e3538f1900d235c41618f671396021c32d80292456057c2108289006a38cc884806a8587272c0438e650cb600a4915815701c201a41508f6705123ccc758836d17110b0639f83788573103c4539258855f042c0258e4e85570b8c93442a98f163b6a049c0430326024a14fceab223a38ba0bfc1b502fe0a1a14cc6d9131612ac2218408825715a4206406980d23d7a074c051015204ac148406980d226640748028852313f4053406980d23d7a08ac817102a201c809876080d338cc14c80690c260a5c0148ee91ece021c0af89bf00ae0a44207841d081212547b291091d623d842c28115101e05a44408e79100e067c7958dcc8523021c0af89bf1eca3ac40b4829123d21aa47b6429190ba22f47584115836a16142ab406988aa368c22a829905220aa4844829f137e152c6de8df700d206bc0b4836d0a5a205c917811485530a64148829f137e0aa40b48dbc855326fc6de8dfb035e22f440a828702290a7e22a82971ba10a7602b85cc853711646f9429984d63d7214bc9cb060600a47af42959332265a148c455249d04ae02891cb066a03e414f8ad281f7066c09280410a3202cc0e086ef025603ea147c51903190a1614284b318a50a3692580cc850f161c7534285864a1c0c3ac854681d30c0c0744279836a0c3a137c18502e63952136c41908363f6200ac4f9002a3c0a135c0251ebd09566d08b10846708e47754219805a11bc05d42099afe3dec1448f1c8403140c81d41f1891240aa0f2c47f0d8d078e32d81618116146408d415d8906066c4d7415b8cbe079208ac6a91c0101a66fd80691bc1040e28c814281ff121c2dc8b44813f004c85b4069811a057a012c999005208cc04783f1004a103c20a84131ece35c473c83031dd201a414d817b013e282c71984531ed21acc6d68f371eda08e40cb87210b32417c758409f804a104c7b386a71f19009601481e3229a027c01481e3032e08cc04783f11f1a36b401281711dd201a473c8d7120d63daa012c0251c65027e012802903c614647c6818d1c6501d60cb85190a8a19ec49590b6804b00a40f1819707e23e343378dad013e01d401e83031e0600947b58609022a3cca03ac09f0052078c0cb8f8d1b5a19bc119845d07e201d4774815b004901d61f8802903c63e3410081970a3217047b681611eca065c28c85c1010e16a417b9075038e03fc3a8815d00ea040c2b884e50431058604f858308be013c04e885d0143404c39080a0813f078c7c681611eca00a404f830304123ba204fc02903c6065c7c68dad0466023c22e83f1013e3ba4034815b8c4a39e421e817b16c9027e7c681e3005205840cb8dad009e) (ReplayFast.packedGroup 6 0xac479941ab88a63d7a0d4c10b02223a320d0c1970a3242cc2a28755243e42da0c6c9eb144d05f610c811a82db0ccc186415da0820d3a098c255019101e66938d9300f23f42097c17b17d904ae0868e971b21048e21790148017002c91a401d92a64554846914d003a078208ec1b51daa38ec1434119a05a1dfc39c811a820b160c3b4869081fb012c11b40f9a23a03d68c490ec804b00947ae40f186ce3a92077c2c106ee022c08d40e38b5a474206fc5910f4100ae289802a81bb059c92b40c3a2b62cba030c42b00c101e620a826c80eb198403a4069889203c2031c08702521ac434e81190155018687b8614804732dc66d40218d9e1b4c3af401180d2025c008401d80a2029c8e5808900820cd407c81ab04822b4a008c26b0022379a00bc105096900463538295002e057c03480110ea21d6401085130be6196c36c8f830a7204aa008c6a9052a005c0af8069010e007448b801121120f9439688f712261e6411982391595007614a8069002e00440a68057137e04bc35481d107c2030a00bc01100d2010414a85f30cb6005c00e87590eae1d4454486d907ca0084011867d0d02099473a811d033601e200ec017003a1aa41f2401d8d5201a4008804100ae0a5400b801d1cca24bc030828310da01ec0f7824b0681018649785450a8205b41a0401d802e004402b806900820a542f9865b0a2e145445788630d0a425c824801d050614c4885807a803b01a414a8011002e015c28a8041212e412409783e1067212bc1e2840306061fe4031801d02f9005e14a89bf002e023403087570bba037455588f711e6237c11c891b04f22c6206ec011052a01843ac80690be61d4436c801700460084020867d0d020994130835702ba427203cc48301c50186354806080e73d842be8f6480c3005c225808700d2196c03980610d0a01e412588f7122e0e64477407980d20a540088017010e112c03980610046015c020826300f6374c06e854680e701cc14a406180d217ec00b8011052a018433f80690bf61c7c011801100ae0a544df807904a608f4804831480f304bc0208a1b1a91018602b80410b7604c490e84e30ee63db200bc01100d20a544df85f30cb62a2489686a90246005c28b851510c61a1417080e11cc222bc0208061065a145c28a88631cc21a1417080e101be01e418d81c480c3431c14e81a1236d005e14a865b0022015c03485f3151244b428b851510c61a1435488af008226fc84b812f0e4e0184125801701ea01ea030c295137e01a432d868505c2038473086a90e0a14d42988489058e0b34030834502e605bc6db406180c209bc702857f1c0d01862c980ee803b018400e40df8a2e1454431868505c2038473080df1ed903be2c184551c15037e28a8727066a12bc81f8e5706de00741698061059a14cc163828b070a0e7467740618afe164c7bc401d85e637a2008c0df052a00740af80190046004401080690be6196c030892f05da0a642fd86a90dd60f940e883e081bf1aa414a89bf003a05340af8061018623dc00c823301be08c415c844311f5037e14a801d02be01a40308019004205344df85f30cb60a64176877b054a08540c640c382be07441bb82f880c30a5400e815f0032008403485f30eb21d4414c401d8d5200741f286a9003a0a544df80690be6196c0308a89011a2aac2ee88df11ee23cc11c891b1d4606e470e406180d20a544df801d0be6196c03082491cc20b8403988af01c2030c2e781c506361c0c8fb40c380d20a542f9801d0cb601847308073115e145c4ad83210186017416e40c380d20a5400e8061137e17cc32d8e6100e622bc28b895b0642092417080e103be030c18d81810496068403c8a6d067204dc06f823916f22e9c5b181bf16a1037e751830f02e605bc6d54079834201e4154834502e605bc0b48daa818701a414a801d00c226fc32d8e6100e6092417082ee80e726fc7328aab122e23dc46f82391d4612640b98399070e236c47788f303420dbc6e980df201202f4188406180d217cc2fd88af1cca245c47b8399073623bc12b88e6803b0c041248681052a0c04354806101864124034904f04920b944df80730da21b3482c844303ce0f848ef8339078a231c2578409001e006400e8e9b03520c6c3818343179e2dec5e68bcb17862f145a9878b0c3101ce1808295018601a43548061209e09242f988af00e639940cd80190d06110c2a3854513f2102419c909a818701a414a865b0be6030c3ac8751151222bc1a486d881870a542dd830100d2196c3548061209e092417082e5137e07a42f9822f236646dc107820500e61b44366848506fa416419083e123be0ce435280c321f6142a061c4b7030203bc07e84ed0ff22e84061806281fb2e84061828f173e0e345d440ef970a2e8c5ab80ef17a9030e3c68ba5071a2eca039c8af1cea1a0c732406180d20c0412482e1052a26fc03087590bba03f2030c06106620a5418086a900e61c9c034833904920b844df80c30da21b34257837d0886101c0f9869900f20a3a061c069052a26fc2f988af01fa399480487fd1ed901ce14a806906020184327824905c226fc35485bb063e1b343ac837d236601cc0c08327063a0ca47b6407380d20c041248295137e0184327831f0eb20b84366837d03890186034830104920a544df865b0d5217cc030824d0496)))) (q (q (q (ReplayFast.packedGroup 6 0x4e46b88e79035205ec5f5427b84b242b416482df04bb3ac40048f3284b339e46b8827b1d6108ae4d883090e422d3a0a0c0f500e641941394035808a021c3438035136209747b38f610d8201d60f78f5c806b025c12c400b9c66002c7b38f610412050478c80871ae2044401a842324ea1f9c7b281af0b4a04f403a8eb082833c640a082a11ae23da4144822a84130a841048443171a01be4c98c1c8017021c343803d001609ac12e89811ece3c647b08f5d047a214c41281091e65002e01e80870d0e09ac12e88ab1ec23d9c78c800b10a608f47ae400b9ed2206c03785e3001639e213dc42320c909de3d9823c81a310a402b9163244607a434384ab018203420c5c27b005a062c23680d18b4a144c13d811b24a2176c199833704ee41fc87e80d12441082e1058df2801305a400442838b4a211a13ad2832001097691191630852459489d818a847b105c8b4420b882e4a7c6f0400382f60c4c001810880170b6400541bb9ec6004e0098ee88277169453c81bb108d004e009840f13e609aa095c2f51bbd009e81381088027009c6f2826b0d6a38cc0ce911922e60ba4829819d04161a1c0958095002616fc11a90a9027642cc1ba86fb0d721d7211acf6104373d9473c8eb1222608f47ae401585e2005404041bf84ba15b2095c20b0a261ae435a812b037d082e21389f2825716fc90287d70416086a000c00102550826000820884670004119408180020202029c00100a5081e0008e9683f300042cd41f380023e720f3c0011d31076e0008d5081eb000473e407980023e9a039c0011d6901b60008f1c804f3d8c77480271bca414c03681da805f15fc07a402780023e7c136802720a607ea013c00103f63dec0ce868703e6000471e80010606263c0008303041206740178259046a00043438e7d1eea01cc08780331ef21f9c0fc81ad03ce0bc404090eb004e13e2017c0010d0e110403c802f03e736b435e402f80020a8410481f3000208247bd800104b209cc781802f040e3dba0f9c0010d0e07ca139c0011ae9096634386bc83e70c240408caa8397021c01e8057085249cc0f94071821e012c03841b780023e7a036c0870d0e464449f9119033a16fc4f9804500da01cc35b82730d0204647b685491cae444c0db406d881e0b240178259054239e47198f671ae23d8478c8f690096043c2f18289039601b465e8bef0fba12fc265881b197632e4888846907d200ac799427381161464762919684df41dc530920084db000477a426b80023d7a130c0011e85041e35b85bf0a260bdc10f81071d8909763eb856a846b00041818d7e81e3010454f822705c203c20fdc0011be9076e181843f13e5072e14485e300da1f3c31e41bf8b4a144c8be856b03961f64258915d1f2500a677b83031bed009617a81ee800300a400080251331000678c89991f1a000422688ab229a3ccc73c91511d6106661788a9f0e4105d6912810882db16bc870415998323db209dc5190275002e086800a8277065c2a240db81b604ea0abc51f023504168e7829081e303c41b3816d1a9103fe33082e30d0901ce0438513023619740ad819d0b52170403982da81f3075c45940eb8a3206540fd400986da06bc29687e91c32002400380ea813f14640cb906f013e1512071c17b050d032e0ce82f720ea1bec2898087027a06ec43380cb01c6066206ac7090ed21e7a000cd7108ba00040088f8c8197021c09e8663033a41d42d482f720fe06ec25580ca80e712ac83f400193320004012c453049d00060128f1901aa11447b1899908a63da403981db1eca3dac0ab8ee90b0a03e47b384210002117c08581051cf23db40cf80fe81f3076c7b28ee90b0a3dac04383170856184489584a302b21acc36687590e2e3db43bf81050ed218cc1f291e90c8e32c4175806709d62fda039c0d508a23d8c4cc8f61083e03e403981571dd204440008f671eca107c7b5845f020a1acc7b6415782e2414c4d68eb11cf205d48a88f3281f33d8420f80d508a23d8c4cc882d1dd216540a68f330446117c42f882501f2075c0df40f9a2d63ac206ac99908a23d8c01284531ed2035404b8f1881ab114c7b4826104ca38cc0258f6b01aa3d9401a8f691c66012c17180f91ece1084144823500d63ba40d69109033a055a07ccf6905c63d943598f6d04ba03e485d8eb084cb021c441819d00c109862298f691c66012c7b0841f04c205341718073215a39e4897913684c338cc0258f6b01ab035479941dd844e0b843db80c500d20dcc60141518112144c8d2815104e901860ee806084ab0b2c24e40cd816200ec189816f113e20243fb80cd09a2031a125c087027a02142d1866312b642ca10ac169035e386454d87e883bb065c8fe84a50b4649bc86c908120fd018604384a50a26085412580610236255c1e9883d03ba0cec9284253835e3934830424d806a00cc73541e582d2412a038c28900e1076e044851304620854125815b0236356c0ed81e50f01092e2d1916e800344bc000424984f22322038c0b102de0c4c0384241879203be1bc873d01dd04d628f81348007000c413423d816243a4577889e846f39bc799421988d21502107c7bb1f9d03d607a8d9a840b40fc6cf9045206e44820f9c40922ca0c8a0f7c417155d079e71b81b91d6907460bd8f04837f021c28c811b118e46e4178836b057a) (ReplayFast.packedGroup 6 0xbc04980c905ca3c62017c13900fe00ba05ac26b08463d9c35a80b481931a1c04e8093071e0b2439090711e6502d603e811100ca004c34384b7013a3da405a80251ec602dc09c822a816f067c856809b059203ac12e40259ed209ac0888065002612dc292858d004a3ac40c1874b20960ad47b281ad215604e4246807f18022ff42d885fe816b00d402b87d480fb00d46f24057896e0274292800080ab115c0db403580263ba41f3809d00621a1c088803524ea1f7c7b281310e4100d61f3826b013a004c207913b083204447ae8f650b02412c06e81791d6202dc73c402f891a2d52012c16b04a5004e0178459002601f404b8de4802709ac017807d03d20274343801320a603ec012818f0a4a12dc246868700fe0c2439081251cf1009601781230aea09ac0f4809d0026414c29284b7091a1a1c03e80fb061200d4012807f00aa0bd467285c91eda1da43a48ce90fa6339a02ace73016a3ab201ac07d006a025c69f803500fa09ac04b80c9013a009434384b700ae1ad402a8106819300d40128dfb1a7e00bc2ba8525096e0274246928700fa09ac012868701e20c240958a3b19ca172408c8e010ed233a201ac26b005e01f40f4809d0d0e004c82980fb061200d4064818f1ada0bd429284b7091a353c23a812583123102064c0350d0e027403e826b03d2004c07d90531aca35346b591511ab100d6343809d04d607a40099053019249cc01284b7006903ee33082e3203e026458482c50d6a063c942837b00734674116402f896e07a404e81bb01f609ac09180391ec61a1c04e807d03d2023c00981991ae240a43f588551a8a1a1c04e807d03d2004c0cc8f5d0d6e049c7b6802f1d6100e6135807d0d6a1a1c04e807d03d212dc0dd808f002603ec0cc8d711ece39e4211803881f707a404e84b70376023c009807d004a0a5c0c2809d01f5015633082e10f6e2a7c1138dbb0792015450d40fb824a3d8c07d85bf0336085c35b8465043d061603e82970d6a1a1c25b809d004a01f40f481bb011e004c0918297096e015c04e8f671ec63d7473c85bf092e105c0c2821b01e2064485a83090e4239146214123804a3d92064d2a30395015e020812300ad01f67b484570191015e21480572446458c8b6827500f903260f4809d096e116c0dd40538cc20aaa012c09d096e07a4029808f0376082c13586b71eda1d242c586b522e2103c01281c11ae2071c23a810f031214bc064887b1d7a21dc26e41c780a6414c73c40c988ea03243fd852e8383414c2d981c70a3e063c0e0929084173da4029809d096e07a404784570375014e13581e9013a004c6f2802500a61ad4103c77d1bc9025604b8b58804b009404a82970b6626c48719171081e10d4102cf331eba4a7c7b34095804a00f418184b7052e16cc8719053012a24ec8b88163081e10d478c807f1eba39e47b38eb122d200ec18980b10519076e019909e83170104102406f82e6474a008c6ab0021014e22c868700a635c47b38f630a2601bc73c8e490336081c758920506121c84799845b1ed21adc3a8826f06da05cc61f406f88461a1c01c82f10e422a7c3be4053896e110c0378273036e062c07a8e49033601cc22d8f69029a0bdc02985dd02e631620c5c03905e20bd41308a9f1f4900966f2802508b20a5c21a89f31ec500966f284591bca0a5c0ed818b1ece3d740128f32840f066c01541dba3223d8a0c5cf63026305343be4107841637f205ac1b90261004e00986308073043c3ef401383b600e435a84b70a4a1df4009402b94f2120c015403980723ba2035c0572446458c214818a8073076c01c84b70a4a004c05a877d1e3209c47b380310512108c0358f33035a05344be9108816b1df46b885bf033612dc343803f024a26e442580b50d6e041c25691d5040e3db211ec1ad12fa09e20edc4b70a4a0e0c009417b852e09ca01cce79096e1494009826b007205ec0ed82711e66023422d8f69029a19847b28d4b163a3ac48cc8f5c83b71ad40ed417b896e1494009826b02f600e422d86b51b0906a635a877c82f712dc2928013007206a412d86b502f5081e7b292151eb906a614b8552807312dc2928013035200e47968e851af209c479e808d081619840a68f87163a352c7b991991d7900e60d484b70a4a004c01c82071a9e00c42118e6904e2490c1448e731cf601ac0468661029a44b4741851903723942103c45b1d0d00e625b852500261df4103804b0846043c3f187df0fba1f6c17a87e5202600e478b814d018a3c8428c829e840f06a46b840398072446a0edc45b1e5d06a625b852500263c6477481a91ece1df47ae84b7047a214c73c8825030a0c4c0848f33029a00d47b285190322070424b82848353464414b417b88b63bfa066cf61000306ec6f2808703d201d4000817b032e146406680ad11421bbc52040cd83d204e478c8e79032e076c066417b801601d4000817b1d6204440b482530b2e1ae47b6417b80ea35c20a0c1e91d6207ac08890650352436a000c1411156065c0f4813900022d340bd80f483b70c9437e8703237d0506455800101ea09cc0a0807321b605940d4c4c904a50006103800103b504be0bd904a819b04340974075801609ac9518435229a22ac89d80359d6208d478c8e79019a3d92005c00b1c663d9c01a8f6104f6065c04d868706121c8403a8ed103d2)) (q (ReplayFast.packedGroup 6 0x2ca036c26b22b6116422d8f69016a3ba40da808b02ce045435b817f1ed9011e036804700ee02d422c808b9d6239e47858f6280db3d9422d8f691ae244743f488070fca06e40b9809100de052c1b58f190f6e3cca023cd71220a011c88e87e90fca0244045806c81230b5c0b98090808f011c039408b811644140238d711f4a2a7c3db82f106d640a43f4880700e606e40b9814a8117011c03991051ae244740dc87e9100e01bc130404780ee02748f680d101ba121c4be85d7032a022c3d4811f008e03941f18a4681bb02d407a40d180ee02d407a85bb0a32121c4fe40b580023d8405a826b227e0f9a060c587052502d606080b51dd103061f3801901a23db40608f6b1eba013c8a98f64818300047b080c10a26046c06881b301961df2068c26b0d6e1df2065c2311ab5032600c8078816b09ac22c8f63019601dc8a18f65035201dc2e280d1216a11fc2428019016a3dac7b3877d1ab648ac7ae841b0191034605a8d4b1d61032e3be80b900ee10c4212840f0193006405a809d1ece3d748b4924310b63c643f88199205102e600c8f6a816f00647d940b582f635c48ad8076816700047d9407f8c121da42bc8d2e8033004400080191f6248e400c800100fe3ec2051c0011bed01fe03f923c811b00447b44019803200443be408b918a047c2eb407184f23c4a014cd6108363bf200cc0290032414c6f2402980223ba47b4826b0052379400c88050b563d8c3a586b100ad00a61358de51dd2027401481df04be01c203fc8ab0031015e2ff83e51eda08e452840558b5644f2014d179003300447b48e7908b6006402b8de501961f5200cc0011ec200a402b8065013a379402a85ab0d5e006403f863b011602347ae841b20ca3ac2046cfb903da3e52045c7bf0a3e021420d91ba810b439c916407f80aa1abc289814304963ac4774816520ca3d740d7903308361fa454d8f4880ab012c13680550a26168c03f814300e6085413040579cf2015c03bc0011ec1015e7b2845b0faa021413585c5005200cc02b807722ee27cc207808b0206023404e8f19221207d2046c0d91d95022e88c82c913e6103c8bb819d00663d9c542881b1e663c642f1823a80ef01dc06c8dbc810b00a4000826b010a3bdc7d68ed5036a1fb440c86b101c63ed2042c45b1eca00a413580850faa00a413585b700fe09243f488071dd239b475840858066374404292a10b6e26d2042cdfb1ba20abc6fc405f9dde0abc7c44019884a229c02f801915b6185c25285ab010a1a64349857124de09fc4ab86d9026e142437a850e80ef16dc0459197216a058409f8076805300a46b8407f82c242cc33280778cc6256a014cf6908b601dc1358001005248f4000802922b618ea014d233005101de22d826b000202346fb923d03d2000404e914d00ee08fc03f408d84d648cc3ea407f83be07a4038c6b107ca08e45bc402580e2243a000c00100223da422b802480e300f46dc808d0422438a012c0a304d6081c03f86671ec60094829830302c21abc4f9840f1e3239e47588d7100e23d9a03fc0a304d6081c01286b120a612dc8f5848d0bfe02e4174815900fe3352051c025040e028c13540ada3b2038408d40a3a0a6011449f84b7091a1ac42ff815900fe2f52050c5e305120b3c80e4093a2be348a03bc5a5010e057c289890f0d6204a403b856b22ba11a47c94025804a3ba2047cdb9033e243a012c025000300047b5402580220092046c4291629020604e872080fb1abc21f913a80ef16942898a2f22f900960008f6b004a015e357826a804b01ac103805700ee22ac060802504b23d9a012c513028612dc0cb807d0b4a009203ed173041101de103806b00ee027405680571ae23d940f28eb080ef015c6b88f65025e39e202bc06b040e12dc13586af22aa3d9c02b85130b4a1ac40a18f6d07ca08e417485970e12062c687405780d6081c1358db9033e243c357914d1ece12dc02b823480eb0c4c6534013892e004a035cb591ec5015e20b8f5c808304f4349916280270fe442b887909b5000600080131dd100fe119918e804b068409d40038102028a000c041007e023c0128001096e35c473c9155021a0b941718f1900ae3ccc03f8002808300fc13580250002004c34384b7013a35c47b48e79121e45546dc8f5d02c61f54005914d00ea10d475882df227602c439091871ec900fe04e84b704ce3794135820700021a1c6b88f63007e3d940a687211e661ad47b381ef1eba458c068860700820ab478c403f813a099c6f280251cf205e40868f63040e1a1c2c081b501ba3fa472e8eb1102a013c28c90131eba028c0178720806b064c059838f026900be0468661225900ae22d8de4804b0004012802b1ae245546dc82e505c6064c0cf8f191e663ac47b1810906da20a44059156805700940008b591ae23d8c0cf8db8804b030400080130d0e12dc04e820704ce09ac6b88f63007e00940cc86b51ece07bc01540258002081c13384b71bca09ac6b8803f1ec6030400986870d6a3d9c012802f1d61009678c809d12fa00940d68236805f09dc015c06b1eb900964be9019016606541b9802b00ed00060098ee900fa00d425b809d004a3d8c00080b7096e009401a809d1ec6000403e80b500961a1c73c81410fc6065c3ed809b0141009603e80b50222012c0328013096e149457e80251d62) (ReplayFast.packedGroup 6 0x9a01fc20100b2078418380aa8077021c08d82e3203e0b140298155013100e673c810b22b23c62013cf5108190096044813c804339b40d8858703fd007e9598e6c803304cc13440159ec60054000c0011c650056128803d040e061c23185bd1eda27cc89d8a0f24661a1c35a8083002a3e047768e7f1efe030475b851902c2031433b869f106a0bea00ad23308c616f435a808304a200f40c3868722761f847b689f300a2472c5078f670d0e1c247b28e791bca3ba43b48179021a302464b92210a660314183400d839e008c2d99171234a36d466c8307022e13bc0b6400988c2346a001ca0f12d601446dc9155007a021c86e90530406072403d883505660adc0be4001800600047b24003801a01dc2d1851304d601b400c805f2316000c4028e791dd235c4042840f0011002e065811a8007000c0d5806d00ee003400c809d00be01847ae4009a2760032000c06d00ee000400580bd00060064010801520a600340cf90ad090e16dc11e82c90a9223243a187e90fda0cbc4428ee901163dac30e8f6d0d723d9c0048f330cea0b7c93c40158356000a000c00b0042000400a8f7d0146067c6dc8d76802b0054005800d033e36e46b840158042011c6fc80b3008e48cc69f400b80da0034005914d1ae201b4135800d0172002c0cb800300023d840fb8f5d002a3d9c1fd841b1e32026c102401584d61ae400f400b80da09ac00a8db902c639e4006800b22b610cc04e854b03be09e400f86b91d62447c4048855101a221c05880250b7a00647b58f5d1ece013c30491870d160ff4390854d1362035c03a8f18802b3ac400a8d70801709ac006801f00da024435c800a803f01dc00f800d04d616dc05c83e51dd2152c001801904723db43b487470b0e344c3e98d10803f003413580190002007c7d980390006006433786ba803f07a4135809d0042011c0dd929b003e00347b68f5d10b200e47b3401f84d601b40068303003e07a40138d83007310c44f94027803200840238001013a06ec6ca401f8006006433786250d75001616c8004802b036473c4003816a08bc03680031ed2003435a8039003200540f4809d06121adc11c83e501022e5a00acee9002a009c17a80b504460a9c0068003004202741178047019a16dc0368687003e017c88c8d71013e0b24025910915d5009e036800d1ed2000c05a822f0d6a00e47994015803e00347b4800300da02d41178027002a00642db88ab0d6a00e47738d6f013e39dc02f8eaf01b23d5a01cc2e30cc2407c04c84f9058a065c01c8b20802b00640138f6900da000c05a822f0002027478480151ea5009e00080b7001a000c2db806d00320a9c00f80b5115644fc04f802700be3afc744816f016203f46c780f71b39009e6b18e6701fa3a8a00fc00d1ed201b400883031de20034001806d0606023c8aa82c91ed2453422680b5045e0084023809d019a462c35a8ef31dc22b1c41587ef05ea040403880a4802b004407d400d80423d8a001c0b3016a3da40018021036d000e0068245003201e4001800d013a00540bd82610096009a001cee9001a006411780030a3201e404e81e900320c240108047019a00548ed803e800701cc0b488ab0005003605f8197033e058c00680730007098400c81af0006095405881e6801b067c07a819700e60c4c01d822f033e034433082e3017e065c0ce809d035e003464d801f194a08cc1cd87571951003600081f30032027407981df09f20994110800d1eb9007e1f286c50eae1a14654801f0722433465140d19aaa48ec07f40bf833a3ba2001c1af00320db40a3880b0fda01e404e8002816b3c64127806c80170084023809d001606ea02fc5130b5645c40ce90750506138427d820f037d015e35b8b58806b450c21886ba804302fc0f48525016a09ac03b805f0b56015c036826b00ee017c2d580bf016a3db42c8801903d2021c29286b502b6034401a823907ca1d246888e710ebe29c401086f11a16445c687861b1a1a189c7b9812d1d790346068826b00be01b404380770b5602fc05a8f6d0b2207a4292823907ca06943a481570cf23442068c0b51eda02fc0f4806d01321a0411c83e50306295205ac457016a3da202fcf6500be3ccc135806d01a24554164809d00ee006402f8309017e06d42bd80b905ea2e642e18f6d2326220444488250fe222d2068c0dd0a9602fc0f4806d013a45e46b881df01a1037607080be80bf02fc03680dd08ae017c4c0804301c335c41578e7881bb01b42268b5880bf152c05f81e900da02746bd805f01a23a1c8bc81de81a302fc0c181b50af601dc135811d1702170c7b6405782b2015a065c2db0ad6147439b811a81931b5c336827e817f01dc05f8ee901922d646b8806d04d64a6c00c809d012e03ec7b58f331eba3c640ba8e2c81932d6413586b51ecd02fe135915b1dd102d635b826a8147011c05140b3808e07ea036cde5008f1164064807704d602d43be806d008e1ad40599143081e10940658513217a26ec06880bf1e9e3e6c94f8fc881a3144c76240cb84d601dc212840f01921df435a80b31e8a3ee494f8f90819311643be806d008e05347b140b5816a39e2059c01908b6024405a806d008e032422c8e9509023f2c7de84870a2642f40658f931f9a02fc08d406d80ee09ac0369233134216ac4ce406d800201b47b040918032))) (q (q (ReplayFast.packedGroup 6 0x3d94023826b0b8a01cc7b580491eba115c7b486b50d6e3d9c0518f6d006e01fa024d29b04d5011e1338b5904d6211401d80971e663c6416580471eca003435b80611dd23db475883d70e920732023cf6111aa09ac2ba86b70d6a00447b68f671ed61d2406a403f81920bc441184591bca00ec04b8f3315be3c62014c4291eb9005e04b8001115601aa000c045019e45cc0b189b1012e019401480d121de16dc2078ee9000202fc29b8113002e02d4070803f0d7601dc33687a50176036c2b591ab009212540d6804b1ed23d747998eb11ed6011c716404b9f163dcc75e8f3d07f2011e54d8852807f02d401f80bf00e21ac403186930eba08e43788347174e2ee45dd8bbd0c4e3b6a000c9b10052034403885b700021ac403183e5008e3db2000c02921de26c40688071008a16dc2929055012e12dc35d80590f12012c000854b01da144c82180770172138405d856b0e6e1ec433685d901b6016c06e833f038a4524193831d03f2223445d871312c62da2025c029136203440388181010d011e16a81810389000635d804b013e016c0004017817e45cc04b89030a6e16dc0688045019e26c400b81811a3a427419a8091017a017a00bc09722e614dc05a803f017e240c2db80d11362005c33680a9017a1a5c04880b305463a6a00bc045019e1b5c114801704c6026c04582a2807f176451340299362011404b905522e601ec01f806704ae06340d28085019e257c25a86ff00ca00a40278047010f0714075836107bd011e0328047146603c41f24067808a033c032803f005245cc0d2808500f6025c07980670c9e2a3c04d883f008d019e032807b22e6069404280f3008a033c01f80291362025c03380470302027474d80a70166054c34b80b4808f011c01b808705aa02642308bcf02b2024a033c9b1008a03ac1f2886f0d62027201fd05522e626c40d2804f010a01ec03280e501e603d401f81812292019c075886e80cf011c01b806708c20b9a01fc065010a03cc4d8804f007e193c54781c4807f26c4022809d0d6200fa07ac1a5010a01941ac8a33038903ce02280cf1362025c05f83d90bfe1d8c2e186b10e2a1b4437e84b5013a142c04d905681cb41548b989b1034a013c03d8045019e025c032824704ae1bfc4af801701ca28cc0c681c4808f170c35880470f91039602780e50bfa289c379803f01e3170c28540e5809e17644f580b5007e054c35880e50156045c0e24047808e1cdc29180b4807f0f940e24001807e0002025c04b0001011e0238000804f009c0004035806a0002077c947000101d603a80008007000c00040ad82ba0002038c071015903b6038813c803b0074000406380c6000200bc071002d03a607480008187030c00040eb88f60002073c2ff000103966da800081c7471c00040e183b2000206ed0250001036e03891f881b3094400040d791360002069c1c30001034615d8000819f053c00040cd941e0002065c171000103268658000818b06f400040c18d1e000205fc071027d02a60548000817b279c00040b99446000205bc96b0001016e02d8000816b01c408d402d80e200b2055c0ab0001029e0538000816740ec00040a583ae000202ec05d0001019e11c8b51176a019c5c540a38502000204fc00108f647043e483d30155027600082631d360894100405980020cec02c82008137000402d830a806f01c40008305006e02aa04cc0990f2e1e443ce8d18813302643ca879b1a71026668a878d1a2d00a60148ef2801701c42d285130015024e04987931a09017e000807100be1504285813f214612d2002c2890bc605143b2800481230cd4792408f91660002045c36306ca142a027c04f0001022620d8ab2810f3c5478840098ed2106424b80092429004e0268012810b000402c81d3014d020e000800d0082036a040c001084e3f6a03dc08122e501e603c807b001a0184121407980f200346b88111019d01e6030808100f200340bb408180c200340d24079801a01e203dc00d00c2068c06983e7096e12349438b6680c301840004079896e388a012c0f90001006e0008071004a19740ad851300350066000807103b244ec2d28513084e1ae40058019096101de03886d501910106000807100822932038c089000101a616890a080bf022408d401b80361d5c5ae404f81de07541e480aa807719840d3803b0a46069c171901f00d100d62148fda804709ac00092990536008c00085ab13424a64312800d012e1adc15083e5006a013c779403585123c6a011c0010b56268494c8d72801b0034000401b8462144c1094019a2ba0862006c1cf00ee01e413585b300be429403881d9234a006c00780350046003417e81330032087413e807a801b09ac03c80770019008e1358079004501ee073826b234a07642d98cb700f2073c2318a5919b100d613590a5001e01e403b9035004600d4171800c80f309ac0e785b5196e07648d2913900f6389c1e880790ae101ee2da81cf1b6a44e409085b5196e357407640798a36118c27784b080ef0544008806a803f06c400f407581123b142a0406d8ed201b2039c457011901c663390770ffd01b624b855507ed018604481d718ce055c05582bd0481017e95789f280a745dc8f540519ed63d846b882bf1eb900de1e88036809f08e45c5404b820a40ea023d0bf0f0e0f44055402780ba) (ReplayFast.packedGroup 5 0x3c77485bf0022007a007cf6d00163d940038f6303d2003c11c8de51156034473c81eb1d620434010400b800a09ac0038f630b4a144c00d801101c21adc03a87d90015006e008801a803f125c6968f6a801f00147ae80071ec609ac24b85810d6a1adc7b38f6d082e01b443e8f6b03c63ac2002c00f000e3d8c45580050022081a002c0071ec609ac89f8f61000a3d9402e8f6b003e1adc7b6857f0ed2030200fc0071ec6003c4558206801f09ac003800f1ae210a407380151ed5003e13580071ec6003c0698ee9000a3d9489f8f611cf2023c0d680d11bca14640e8845b102e3da43f2802f00d23cca007ceb11cf202c488980071ec609ac89f808f1ec206b40a488090fee003c8c885bf1ae200cc08781db018e11cc1898f1922ee379422d8f69011a01d40ee820d004d003e13580071ec644fc7b08eb11cf200147b28ee903d6007a002c08f001e0294758826b000e3d8c01a8d7100aa3d840068ee90a2603b42d2805d0fe6008c6f288ab0102032473c8f6701de1a7c0198df1081a11cc25592651f2601d405f8f690d7600143aa8f190db2011406d4023902a1fcc0528eb1035a00347748111000e3d8c076803102ce07f422d85971ed23db4363847303e237c473c400f814a3ac40d680071ec60034774901115f239e44558de50262029475881ad2022003477480071ec62be473c88ab1bca01bc799400784d6149401190110052003477480071eba017404780c900aa00940d68f611d6201e40b590f9029602bc22c8de5008640d4016836d0071001e014800d1dd2008c808800f035a0294758816b0296115c7b480070ab602d4330803a800f09ac0118029001e0294758803f1ed6115c7b49011001a3ba40d690f9000e2144231840f0d6a2aec7b3403f80464044014800d1dd206b40528eb102d6052c071803b86da3cca007c0a7001e00a401184591bca018481a8eb10592031401d402984ce00a477480232022414c0658e791d623cfc1b6803a805300a47b2403985663cca014c02310a200e47b080291ae235147ae803f16b100a601c8f6108b2379401187cb04d602dc01e81ad01b2429c014403988b237941358047007200f4061404788b23794011901122f23ac48d8803b9e6600ec5ac40399ae209ac22c8de5008e3db49538038808f011c01187cb232601cc7b5404788b237940d680ab05e2011c04a8f18808f11646f280231046115c56f8f6900763cca01ccf5d04d607a435c86b11ece000401c8f6a804709ac01180571ed9008e5ac80491dd216440398f6b008e09ac35a8f6700963d942d580550046028c2ac404b80e63dac0248ee911aa1da406f4049801a)) (q (ReplayFast.packedGroup 4 0x47998f19049a0282008c00b040d003e13580071ec600349198d7100063ba40058f69021639e4455802a801b3d9c13580090d623db40018ee9000a3d747b084170e12003c6b881110019003e0078de51ece09ac0038f6300121ac47b68f6100063ba42cb80051eba105c06680411eca125c43e8eb10d2e0582007cf6704d6001c7b180090d623db47b08709000a3d7420b80031dd222ac73c810d001a35c4020801d007a4534074400d80063ba413580071ec600243588f6d1ec2165c0028f5d00ca004c03e8f648013000c0058f69000a3d7413580071ec63dac0068d71001e37940048f6701120fec35d82f11e3216f4059801701ae118a004c0071ec609ac7b5800b0c0a006413580071ec61ae47b686051ec200346b880051eba3d9405680370011003e005877c801b002c7b480051eba001c7b1826b019a48cc00a843505e23d847b386211eca020c015400380163da4135800d0d621ae47b58f67001e35c4001802a801f001c7b1800b1ed200147ae83fb005645dc78c400d800e3d8c0058f69001a038c029802a801b3db40068f6504d6001c7b189f30016001435d84350c0a0142005c0051eba09ac0038f6300163d9400792330d6a35c47b386b700223db442c8f6a801f3d840058f65000a3d7413580071ec61adc0568f6d006e) (ReplayFast.packedGroup 1 0x13580090d5e0024001800b1ed200147ae826b000e3d8c7b3800d246643bc6b8840f009a003c00888ab01c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29287 : (runProg 6 (evenMask 217) (s29287,get4 s29287 0) p29287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h24 h34 h38 h72 h88 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u59 := (R (R (R (R Z6455 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u30 := (R (R (R (R (R Z7633 u24 24) u34 34) u88 88) u94 94) u98 98)
  have good : Claims4 f s29287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z801 u8 8),Z4316,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1800,Z5027,Z1800,Z1800⟩,⟨(R Z2591 u98 98),(R (R Z7000 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z191,Z3752,Z191,Z191⟩,⟨(R u91 Z982 91),Z4478,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2147,Z5171,Z2147,Z2147⟩,⟨(R u120 Z2794 120),(R (R Z7232 u24 24) u88 88),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4016 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1190,Z4626,Z1190,Z1190⟩,⟨Z2267,Z5661,Z2267,Z2267⟩,⟨(R u121 Z2981 121),Z7454,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z686,Z4162,Z686,Z686⟩,⟨(R u30 Z1501 30),(R (R Z4777 u8 8) u72 72),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2442,(R (R Z6841 u34 34) u98 98),Z2442,Z2442⟩,⟨(R Z3259 u123 123),(R (R Z7669 u24 24) u88 88),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3515,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z830,Z4348,Z830,Z830⟩,⟨Z1837,Z5079,Z1837,Z1837⟩,⟨(R Z2645 u123 123),Z7053,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3786,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1038 u88 88),Z4516,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2197,Z5221,Z2197,Z2197⟩,⟨Z2847,(R (R Z7295 u24 24) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z598,Z4054,Z598,Z598⟩,⟨(R (R Z1356 u89 89) u94 94),Z4666,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u101 Z2320 101),Z5780,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3100 u123 123),(R (R Z7507 u24 24) u88 88),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z718 u94 94),Z4202,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1518 30),(R (R Z4831 u8 8) u72 72),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2461,Z6886,Z2461,Z2461⟩,⟨(R Z3288 u56 56),(R (R Z7743 u34 34) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z4394,Z910,Z910⟩,⟨Z1869,Z5106,Z1869,Z1869⟩,⟨Z2675,(R (R Z7133 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,⟨Z1091,Z4552,Z1091,Z1091⟩,⟨Z2230,Z5405,Z2230,Z2230⟩,⟨(R u120 (R Z2910 u88 88) 120),(R (R Z7353 u34 34) u98 98),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z617,Z4088,Z617,Z617⟩,⟨(R u27 Z1395 27),Z4722,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),Z6725,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3155,(R (R Z7588 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z751,Z4244,Z751,Z751⟩,⟨(R u91 Z1580 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z6924,Z2477,Z2477⟩,⟨(R u120 Z3307 120),(R (R Z7760 u34 34) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,Z4442,Z932,Z932⟩,⟨(R u120 Z2054 120),Z5135,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u101 Z2736 101),Z7195,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z506,(R (R Z3984 u8 8) u72 72),Z506,Z506⟩,⟨Z1128,Z4588,Z1128,Z1128⟩,⟨Z2251,Z5508,Z2251,Z2251⟩,⟨(R u57 Z2949 57),(R (R Z7413 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z670,Z4124,Z670,Z670⟩,⟨(R u91 Z1427 91),(R (R Z4756 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z6783 u34 34) u98 98),Z2418,Z2418⟩,⟨(R Z3208 u94 94),(R (R (R (R Z7645 u24 24) u34 34) u88 88) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z773,Z4276,Z773,Z773⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z4888 u8 8) u72 72),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2541,(R (R Z6961 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3357,Z7807,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z809,Z4324,Z809,Z809⟩,⟨(R Z1813 u103 103),Z5055,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2600,Z7016,Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3757,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1005,Z4486,Z1005,Z1005⟩,⟨Z2162,Z5176,Z2162,Z2162⟩,⟨Z2824,(R (R Z7236 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨Z565,(R (R Z4024 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1197 u88 88),Z4638,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2271,Z5730,Z2271,Z2271⟩,⟨Z3069,Z7472,Z3069,Z3069⟩⟩,⟨⟨(R u30 Z690 30),Z4172,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1505 30),(R (R Z4787 u8 8) u72 72),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2446,Z6848,Z2446,Z2446⟩,⟨Z3264,(R (R Z7679 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4360,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1851,Z5085,Z1851,Z1851⟩,⟨Z2650,Z7069,Z2650,Z2650⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3811,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1044,Z4524,Z1044,Z1044⟩,⟨Z2205,Z5245,Z2205,Z2205⟩,⟨(R u120 Z2887 120),Z7302,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z604,Z4064,Z604,Z604⟩,⟨(R u27 Z1365 27),Z4674,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2342,Z5799,Z2342,Z2342⟩,⟨Z3105,(R (R Z7524 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z722 u94 94),Z4210,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1524 30),(R (R Z4839 u8 8) u72 72),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2465,Z6901,Z2465,Z2465⟩,⟨Z3294,(R (R Z7747 u34 34) u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z918,Z4412,Z918,Z918⟩,⟨(R u101 Z1901 101),Z5112,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2684 120),Z7157,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,⟨Z1095,Z4560,Z1095,Z1095⟩,⟨Z2234,Z5441,Z2234,Z2234⟩,⟨(R u57 Z2924 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4096,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1399 27),Z4730,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2381 u102 102),Z6749,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u30 Z3174 30),(R (R Z7593 u34 34) u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z755,Z4252,Z755,Z755⟩,⟨(R u91 Z1590 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2481,Z6929,Z2481,Z2481⟩,⟨Z3313,(R (R Z7765 u34 34) u98 98),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3712,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨(R u121 Z2093 121),Z5150,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2745 101),(R (R Z7203 u24 24) u88 88),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z510,(R (R Z3992 u8 8) u72 72),Z510,Z510⟩,⟨(R (R Z1143 u88 88) u94 94),Z4596,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2255,Z5558,Z2255,Z2255⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7424 u24 24) u34 34) u88 88) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z674 30),Z4134,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1446,(R (R Z4760 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2427,Z6802,Z2427,Z2427⟩,⟨Z3219,(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z777,Z4284,Z777,Z777⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R Z4903 u8 8) u72 72),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R Z2564 u34 34),(R (R Z6975 u24 24) u88 88),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3384,Z7820,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z816,Z4332,Z816,Z816⟩,⟨Z1823,Z5065,Z1823,Z1823⟩,⟨Z2623,Z7022,Z2623,Z2623⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3763,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨(R Z2168 u98 98),Z5182,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z7252 u34 34) u98 98),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z583,(R (R Z4032 u8 8) u72 72),Z583,Z583⟩,⟨Z1307,Z4646,Z1307,Z1307⟩,⟨Z2275,Z5736,Z2275,Z2275⟩,⟨(R Z3076 u59 59),Z7478,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z701,Z4184,Z701,Z701⟩,⟨(R u30 Z1509 30),(R (R Z4797 u8 8) u72 72),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2451,Z6856,Z2451,Z2451⟩,⟨Z3270,(R (R Z7735 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z4368,Z894,Z894⟩,⟨Z1861,Z5092,Z1861,Z1861⟩,⟨Z2657,Z7100,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z411 1),Z3825,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4532,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z2220 u123 123),Z5372,(R Z2220 u123 123),(R Z2220 u123 123)⟩,⟨(R u120 Z2893 120),(R (R (R (R Z7333 u24 24) u34 34) u88 88) u98 98),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z609,Z4072,Z609,Z609⟩,⟨(R u91 Z1379 91),Z4688,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,Z5850,Z2356,Z2356⟩,⟨(R u121 Z3136 121),Z7553,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z728,Z4222,Z728,Z728⟩,⟨(R u27 Z1559 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2469,Z6910,Z2469,Z2469⟩,⟨(R u120 Z3299 120),(R (R Z7751 u34 34) u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,Z4426,Z923,Z923⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5116,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2688,(R (R Z7176 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨(R u30 Z1103 30),Z4568,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2238,Z5462,Z2238,Z2238⟩,⟨(R u121 Z2933 121),Z7370,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,⟨(R u27 Z1403 27),(R (R Z4740 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z6756,Z2392,Z2392⟩,⟨Z3192,Z7605,Z3192,Z3192⟩⟩,⟨⟨Z760,Z4260,Z760,Z760⟩,⟨(R u91 Z1597 91),(R (R Z4868 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2487,(R (R Z6936 u34 34) u98 98),Z2487,Z2487⟩,⟨Z3331,Z7772,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3719,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z964 91),Z4462,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2112,Z5155,Z2112,Z2112⟩,⟨(R u38 Z2770 38),Z7211,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4000 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨Z2259,Z5599,Z2259,Z2259⟩,⟨(R u121 Z2973 121),(R (R Z7432 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z678,Z4146,Z678,Z678⟩,⟨(R Z1473 u25 25),(R (R Z4765 u8 8) u72 72),(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨(R Z2433 u103 103),(R (R (R (R Z6819 u24 24) u34 34) u88 88) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3236 u59 59),(R (R Z7655 u24 24) u88 88),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z783,Z4292,Z783,Z783⟩,⟨Z1765,Z4980,Z1765,Z1765⟩,⟨Z2568,(R (R Z6979 u24 24) u88 88),Z2568,Z2568⟩,⟨Z3390,Z7826,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z826,Z4340,Z826,Z826⟩,⟨Z1827,Z5072,Z1827,Z1827⟩,⟨Z2639,Z7038,Z2639,Z2639⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3778,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1030,Z4508,Z1030,Z1030⟩,⟨(R Z2191 u59 59),Z5192,(R Z2191 u59 59),(R Z2191 u59 59)⟩,⟨(R u120 Z2837 120),Z7270,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z590,(R (R Z4044 u8 8) u72 72),Z590,Z590⟩,⟨Z1348,Z4654,Z1348,Z1348⟩,⟨(R u101 Z2311 101),Z5752,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3094,(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z708,Z4192,Z708,Z708⟩,⟨(R u30 Z1513 30),(R (R Z4819 u8 8) u72 72),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2455,Z6870,Z2455,Z2455⟩,⟨Z3277,(R (R Z7739 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,Z4380,Z905,Z905⟩,⟨(R Z1865 u98 98),Z5099,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2667,(R (R Z7111 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1073,Z4544,Z1073,Z1073⟩,⟨Z2224,Z5384,Z2224,Z2224⟩,⟨(R u120 Z2902 120),(R (R Z7337 u24 24) u88 88),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z613,Z4080,Z613,Z613⟩,⟨(R u91 Z1388 91),Z4702,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,Z5872,Z2367,Z2367⟩,⟨(R u121 Z3143 121),(R (R Z7572 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4230,Z739,Z739⟩,⟨(R u27 Z1566 27),(R (R Z4853 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2473,Z6917,Z2473,Z2473⟩,⟨Z3303,(R (R Z7755 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z928,Z4434,Z928,Z928⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5128,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2693,Z7182,Z2693,Z2693⟩⟩,⟨⟨Z498,(R (R Z3976 u8 8) u72 72),Z498,Z498⟩,⟨(R u30 Z1113 30),Z4580,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2243,Z5487,Z2243,Z2243⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7385,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z665,Z4116,Z665,Z665⟩,⟨(R u91 Z1423 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6767 u24 24) u88 88),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3201,Z7627,Z3201,Z3201⟩⟩,⟨⟨Z768,Z4268,Z768,Z768⟩,⟨(R Z1631 u24 24),(R (R Z4882 u8 8) u72 72),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u121 Z2519 121),Z6945,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,Z7799,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z187,Z3729,Z187,Z187⟩,⟨(R u91 Z973 91),Z4470,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2140,Z5162,Z2140,Z2140⟩,⟨(R u120 Z2781 120),(R (R (R (R Z7228 u24 24) u34 34) u88 88) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4008 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1186,Z4618,Z1186,Z1186⟩,⟨Z2263,Z5636,Z2263,Z2263⟩,⟨(R u121 Z2977 121),(R (R Z7447 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z682,Z4154,Z682,Z682⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z4773 u8 8) u72 72),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2438,(R (R Z6825 u24 24) u88 88),Z2438,Z2438⟩,⟨Z3247,(R (R Z7662 u24 24) u88 88),Z3247,Z3247⟩⟩,⟨⟨Z793,Z4306,Z793,Z793⟩,⟨(R (R Z1787 u33 33) u39 39),Z5014,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2582,(R (R Z6995 u34 34) u98 98),Z2582,Z2582⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z4318,Z804,Z804⟩,⟨Z1801,Z5029,Z1801,Z1801⟩,⟨(R Z2592 u98 98),Z7003,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z192 u72 72),Z3753,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z985,Z4480,Z985,Z985⟩,⟨Z2150,Z5172,Z2150,Z2150⟩,⟨Z2797,(R (R Z7233 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4018 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1193,Z4628,Z1193,Z1193⟩,⟨Z2268,Z5691,Z2268,Z2268⟩,⟨(R u121 Z2982 121),Z7468,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4164,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1502 30),(R (R Z4781 u8 8) u72 72),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2443,(R (R Z6844 u34 34) u98 98),Z2443,Z2443⟩,⟨(R Z3260 u123 123),(R (R Z7671 u24 24) u88 88),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z836 1),Z4350,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1838,Z5081,Z1838,Z1838⟩,⟨(R Z2646 u123 123),(R (R Z7056 u24 24) u88 88),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3787,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1040 u88 88),Z4518,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2198,Z5235,Z2198,Z2198⟩,⟨Z2850,(R (R Z7297 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z600,Z4056,Z600,Z600⟩,⟨(R Z1357 u89 89),Z4668,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2322 101),Z5786,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u123 123),(R (R Z7508 u24 24) u88 88),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z719,Z4204,Z719,Z719⟩,⟨(R u30 Z1519 30),(R (R Z4836 u8 8) u72 72),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2462,(R (R Z6891 u34 34) u98 98),Z2462,Z2462⟩,⟨Z3291,(R (R Z7744 u34 34) u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,Z4396,Z911,Z911⟩,⟨(R Z1870 u98 98),Z5107,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2678 120),(R (R Z7134 u34 34) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨Z1092,Z4554,Z1092,Z1092⟩,⟨Z2231,Z5409,Z2231,Z2231⟩,⟨(R u120 (R Z2911 u88 88) 120),(R (R Z7354 u34 34) u98 98),(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,⟨(R u27 Z1396 27),Z4724,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),Z6731,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3158,(R (R Z7589 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z752,Z4246,Z752,Z752⟩,⟨(R u91 Z1584 91),(R (R Z4859 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2478,Z6925,Z2478,Z2478⟩,⟨(R u120 Z3308 120),(R (R Z7762 u34 34) u98 98),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z139,Z3694,Z139,Z139⟩,⟨Z933,Z4444,Z933,Z933⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5136,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u101 Z2738 101),Z7196,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z507,(R (R Z3986 u8 8) u72 72),Z507,Z507⟩,⟨Z1131,Z4590,Z1131,Z1131⟩,⟨Z2252,Z5535,Z2252,Z2252⟩,⟨(R u57 Z2950 57),Z7416,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,⟨(R u91 Z1428 91),(R (R Z4757 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z6791,Z2420,Z2420⟩,⟨(R Z3209 u94 94),(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z774,Z4278,Z774,Z774⟩,⟨(R Z1655 u94 94),(R (R Z4892 u8 8) u72 72),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2554,Z6964,Z2554,Z2554⟩,⟨Z3359,Z7808,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z810,Z4326,Z810,Z810⟩,⟨(R Z1814 u103 103),Z5058,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2616 u59 59),Z7017,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3758,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1011 u24 24),Z4488,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z2164 u98 98),Z5177,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z7249 u34 34) u98 98),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z576,(R (R Z4026 u8 8) u72 72),Z576,Z576⟩,⟨(R Z1198 u88 88),Z4640,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2272,Z5732,Z2272,Z2272⟩,⟨(R Z3073 u59 59),Z7473,(R Z3073 u59 59),(R Z3073 u59 59)⟩⟩,⟨⟨(R u30 Z691 30),Z4178,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1506 30),(R (R Z4788 u8 8) u72 72),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2447,Z6849,Z2447,Z2447⟩,⟨Z3265,(R (R Z7682 u24 24) u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z868 65),Z4362,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1852,Z5086,Z1852,Z1852⟩,⟨Z2651,(R (R Z7072 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3822,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1063 u5 5),Z4526,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2207,Z5330,Z2207,Z2207⟩,⟨(R u120 Z2888 120),(R (R Z7308 u24 24) u88 88),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z605,Z4066,Z605,Z605⟩,⟨(R u27 Z1371 27),Z4676,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2345,Z5820,Z2345,Z2345⟩,⟨(R u57 Z3106 57),(R (R Z7525 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4212,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1553,(R (R Z4840 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2466,Z6902,Z2466,Z2466⟩,⟨(R u120 Z3295 120),(R (R Z7748 u34 34) u98 98),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z4416,Z920,Z920⟩,⟨(R u101 Z1902 101),Z5113,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2685 120),Z7158,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z482,Z3880,Z482,Z482⟩,⟨(R u30 Z1100 30),Z4562,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2235,Z5443,Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4098,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1400 27),Z4732,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z6750,Z2382,Z2382⟩,⟨(R u30 Z3178 30),(R (R Z7594 u34 34) u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z757,Z4254,Z757,Z757⟩,⟨(R u91 Z1591 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2482,Z6931,Z2482,Z2482⟩,⟨Z3319,(R (R Z7766 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z941 27),Z4452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2102 121),Z5151,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2746 101),(R (R Z7205 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z511,(R (R Z3994 u8 8) u72 72),Z511,Z511⟩,⟨(R (R Z1145 u88 88) u94 94),Z4598,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2256,Z5587,Z2256,Z2256⟩,⟨(R u57 Z2954 57),(R (R Z7426 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z675,Z4138,Z675,Z675⟩,⟨Z1447,(R (R Z4761 u8 8) u72 72),Z1447,Z1447⟩,⟨(R Z2429 u103 103),(R (R Z6806 u24 24) u88 88),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3232 u59 59),(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z778,Z4286,Z778,Z778⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4907,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2565 u34 34),(R (R Z6976 u24 24) u88 88),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3385,Z7822,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z819,Z4334,Z819,Z819⟩,⟨Z1824,Z5066,Z1824,Z1824⟩,⟨Z2626,Z7027,Z2626,Z2626⟩⟩,⟨⟨(R Z294 u72 72),Z3764,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1019,Z4502,Z1019,Z1019⟩,⟨(R Z2169 u98 98),Z5184,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 Z2833 120),(R (R Z7254 u34 34) u98 98),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z587,(R (R Z4038 u8 8) u72 72),Z587,Z587⟩,⟨(R u30 Z1324 30),Z4648,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2304 101),Z5737,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3077 u59 59),Z7479,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z702,Z4186,Z702,Z702⟩,⟨(R u30 Z1510 30),(R (R Z4801 u8 8) u72 72),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2452,Z6859,Z2452,Z2452⟩,⟨Z3271,(R (R Z7736 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z896,Z4370,Z896,Z896⟩,⟨Z1862,Z5093,Z1862,Z1862⟩,⟨Z2661,(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1069,Z4534,Z1069,Z1069⟩,⟨(R Z2221 u123 123),Z5376,(R Z2221 u123 123),(R Z2221 u123 123)⟩,⟨(R u120 Z2896 120),(R (R Z7334 u24 24) u88 88),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z610,Z4074,Z610,Z610⟩,⟨(R u91 Z1380 91),Z4690,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2359,Z5851,Z2359,Z2359⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7568 u24 24) u34 34) u88 88) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z731,Z4224,Z731,Z731⟩,⟨(R u27 Z1560 27),(R (R Z4848 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2470,Z6911,Z2470,Z2470⟩,⟨Z3300,(R (R Z7752 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z4428,Z924,Z924⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5119,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u120 Z2690 120),(R (R Z7178 u34 34) u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z488,Z3885,Z488,Z488⟩,⟨(R u30 Z1104 30),Z4570,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2239,Z5463,Z2239,Z2239⟩,⟨(R u121 Z2939 121),Z7377,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z648,Z4110,Z648,Z648⟩,⟨(R u27 Z1404 27),(R (R Z4741 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,Z6758,Z2401,Z2401⟩,⟨Z3195,Z7616,Z3195,Z3195⟩⟩,⟨⟨Z761,Z4262,Z761,Z761⟩,⟨(R u91 Z1598 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,Z6939,Z2488,Z2488⟩,⟨Z3333,Z7782,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z175,Z3721,Z175,Z175⟩,⟨(R u91 Z967 91),Z4464,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2117,Z5158,Z2117,Z2117⟩,⟨Z2771,(R (R Z7215 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4002 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1160,Z4612,Z1160,Z1160⟩,⟨Z2260,Z5600,Z2260,Z2260⟩,⟨(R u121 Z2974 121),(R (R Z7444 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4148,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1487,(R (R Z4766 u8 8) u72 72),Z1487,Z1487⟩,⟨(R Z2434 u103 103),(R (R Z6820 u24 24) u88 88),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3237 u59 59),(R (R Z7656 u24 24) u88 88),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z784,Z4294,Z784,Z784⟩,⟨Z1773,Z4991,Z1773,Z1773⟩,⟨Z2574,(R (R Z6992 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3412,Z7833,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u72 72),Z4342,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1828,Z5073,Z1828,Z1828⟩,⟨(R Z2641 u123 123),(R (R Z7043 u34 34) u98 98),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R Z298 u102 102),Z3780,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1031,Z4510,Z1031,Z1031⟩,⟨(R Z2193 u59 59),Z5209,(R Z2193 u59 59),(R Z2193 u59 59)⟩,⟨(R u120 Z2839 120),Z7279,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z591,(R (R Z4046 u8 8) u72 72),Z591,Z591⟩,⟨Z1353,Z4656,Z1353,Z1353⟩,⟨(R u101 Z2313 101),Z5767,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3095,(R (R Z7503 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z710,Z4196,Z710,Z710⟩,⟨(R u30 Z1515 30),(R (R Z4826 u8 8) u72 72),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2456,Z6874,Z2456,Z2456⟩,⟨Z3280,(R (R Z7740 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,Z4386,Z906,Z906⟩,⟨(R Z1866 u98 98),Z5100,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2670 u56 56),(R (R Z7113 u24 24) u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z455 u89 89),Z3860,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1077,Z4546,Z1077,Z1077⟩,⟨Z2226,Z5391,Z2226,Z2226⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z7338 u24 24) u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z614,Z4082,Z614,Z614⟩,⟨(R u91 Z1390 91),Z4704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z6714,Z2368,Z2368⟩,⟨(R u121 Z3144 121),(R (R Z7573 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z742,Z4234,Z742,Z742⟩,⟨(R u27 Z1570 27),(R (R Z4854 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2474,(R (R Z6920 u24 24) u88 88),Z2474,Z2474⟩,⟨(R u120 Z3304 120),(R (R Z7756 u34 34) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,Z4436,Z929,Z929⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5129,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u101 Z2729 101),Z7187,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z499,(R (R Z3978 u8 8) u72 72),Z499,Z499⟩,⟨Z1114,Z4582,Z1114,Z1114⟩,⟨Z2248,Z5493,Z2248,Z2248⟩,⟨Z2946,Z7394,Z2946,Z2946⟩⟩,⟨⟨Z666,Z4118,Z666,Z666⟩,⟨(R u91 Z1424 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,(R (R Z6769 u34 34) u98 98),Z2412,Z2412⟩,⟨Z3205,Z7629,Z3205,Z3205⟩⟩,⟨⟨Z770,Z4270,Z770,Z770⟩,⟨Z1642,(R (R Z4884 u8 8) u72 72),Z1642,Z1642⟩,⟨(R u121 Z2525 121),(R (R Z6947 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3351,Z7802,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3745,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z977 91),Z4472,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2141 u34 34),Z5163,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2788,(R (R Z7229 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4010 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1187,Z4620,Z1187,Z1187⟩,⟨Z2264,Z5654,Z2264,Z2264⟩,⟨(R u121 Z2978 121),(R (R Z7448 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4156,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z4774 u8 8) u72 72),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2439,(R (R Z6826 u24 24) u88 88),Z2439,Z2439⟩,⟨Z3251,(R (R Z7663 u24 24) u88 88),Z3251,Z3251⟩⟩,⟨⟨Z796,Z4308,Z796,Z796⟩,⟨(R (R Z1788 u33 33) u39 39),Z5021,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2585,(R (R Z6996 u34 34) u98 98),Z2585,Z2585⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z806,Z4320,Z806,Z806⟩,⟨Z1811,Z5033,Z1811,Z1811⟩,⟨(R Z2593 u98 98),Z7009,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3754,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z989,Z4482,Z989,Z989⟩,⟨Z2155,Z5173,Z2155,Z2155⟩,⟨(R Z2804 u102 102),(R (R Z7234 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4020 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1195 u88 88),Z4630,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2269,Z5715,Z2269,Z2269⟩,⟨Z2998,Z7469,Z2998,Z2998⟩⟩,⟨⟨(R u30 Z688 30),Z4168,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1503 30),(R (R Z4782 u8 8) u72 72),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2444,(R (R Z6845 u34 34) u98 98),Z2444,Z2444⟩,⟨(R Z3262 u123 123),(R (R Z7675 u24 24) u88 88),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z859 65),Z4352,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1849,Z5082,Z1849,Z1849⟩,⟨Z2647,(R (R Z7058 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3789,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1041 u88 88),Z4520,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2201,Z5236,Z2201,Z2201⟩,⟨(R Z2858 u103 103),Z7300,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,⟨(R (R Z1358 u89 89) u94 94),Z4670,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2329,Z5789,Z2329,Z2329⟩,⟨(R Z3102 u123 123),(R (R Z7509 u24 24) u88 88),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R Z720 u94 94),Z4206,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1520 30),(R (R Z4837 u8 8) u72 72),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,⟨(R u120 Z3292 120),(R (R Z7745 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,Z4400,Z914,Z914⟩,⟨(R u101 Z1898 101),Z5108,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2679 120),Z7152,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨Z1093,Z4556,Z1093,Z1093⟩,⟨Z2232,Z5431,Z2232,Z2232⟩,⟨(R u57 Z2916 57),(R (R Z7355 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨(R u27 Z1397 27),Z4726,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2379 u102 102),Z6744,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3172,(R (R Z7591 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z753,Z4248,Z753,Z753⟩,⟨(R u91 Z1585 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2479,Z6926,Z2479,Z2479⟩,⟨Z3309,(R (R Z7763 u34 34) u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z934,Z4446,Z934,Z934⟩,⟨Z2064,Z5137,Z2064,Z2064⟩,⟨(R u101 Z2740 101),Z7197,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z508,(R (R Z3988 u8 8) u72 72),Z508,Z508⟩,⟨Z1140,Z4592,Z1140,Z1140⟩,⟨Z2253,Z5552,Z2253,Z2253⟩,⟨(R u57 Z2951 57),Z7418,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z672,Z4130,Z672,Z672⟩,⟨(R u91 Z1429 91),(R (R Z4758 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,(R (R Z6794 u24 24) u88 88),Z2421,Z2421⟩,⟨(R Z3210 u94 94),(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z775,Z4280,Z775,Z775⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z4901 u8 8) u72 72),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2562 u34 34),(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3373,Z7811,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3447,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z813,Z4328,Z813,Z813⟩,⟨(R Z1817 u103 103),Z5059,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2618 u59 59),Z7018,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3760,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1013,Z4492,Z1013,Z1013⟩,⟨(R Z2165 u98 98),Z5180,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z7250 u34 34) u98 98),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z578,(R (R Z4028 u8 8) u72 72),Z578,Z578⟩,⟨(R Z1199 u88 88),Z4642,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2273,Z5733,Z2273,Z2273⟩,⟨(R Z3074 u59 59),Z7474,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z698,Z4180,Z698,Z698⟩,⟨(R u30 Z1507 30),(R (R Z4789 u8 8) u72 72),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2448,Z6852,Z2448,Z2448⟩,⟨Z3267,(R (R Z7733 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z875 65),Z4364,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1853,Z5088,Z1853,Z1853⟩,⟨Z2655,Z7075,Z2655,Z2655⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4528,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2217 u123 123),Z5353,(R Z2217 u123 123),(R Z2217 u123 123)⟩,⟨(R u120 Z2890 120),(R (R Z7320 u24 24) u88 88),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z606,Z4068,Z606,Z606⟩,⟨(R u27 Z1372 27),Z4684,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2348,Z5822,Z2348,Z2348⟩,⟨(R u57 Z3118 57),(R (R Z7527 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,Z4214,Z724,Z724⟩,⟨(R u27 Z1554 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2467,Z6903,Z2467,Z2467⟩,⟨Z3297,(R (R Z7749 u34 34) u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,Z4422,Z921,Z921⟩,⟨(R u101 Z1903 101),Z5114,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2686 120),Z7173,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨Z1101,Z4564,Z1101,Z1101⟩,⟨Z2236,Z5452,Z2236,Z2236⟩,⟨(R u121 Z2931 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4100,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1401 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R (R Z6752 u24 24) u88 88),Z2388,Z2388⟩,⟨Z3186,(R (R Z7595 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z758,Z4256,Z758,Z758⟩,⟨(R u91 Z1592 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2485,Z6932,Z2485,Z2485⟩,⟨Z3321,(R (R Z7768 u34 34) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3716,Z165,Z165⟩,⟨(R u27 Z945 27),Z4458,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2106 121),Z5152,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2748,Z7209,Z2748,Z2748⟩⟩,⟨⟨Z512,(R (R Z3996 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1146 u94 94),Z4600,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2257,Z5591,Z2257,Z2257⟩,⟨(R u57 Z2955 57),(R (R Z7427 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z676,Z4142,Z676,Z676⟩,⟨(R u30 Z1455 30),(R (R Z4762 u8 8) u72 72),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2430 u103 103),(R (R Z6808 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3233 u59 59),(R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z780,Z4288,Z780,Z780⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4908,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2566 u34 34),(R (R Z6977 u24 24) u88 88),(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3386,Z7823,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,Z4336,Z822,Z822⟩,⟨Z1825,Z5067,Z1825,Z1825⟩,⟨Z2627,Z7028,Z2627,Z2627⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3775,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1025,Z4504,Z1025,Z1025⟩,⟨Z2170,Z5190,Z2170,Z2170⟩,⟨(R u120 Z2834 120),(R (R Z7255 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z588,(R (R Z4040 u8 8) u72 72),Z588,Z588⟩,⟨(R Z1331 u25 25),Z4650,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2307 101),Z5750,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3090,Z7487,Z3090,Z3090⟩⟩,⟨⟨Z704,Z4188,Z704,Z704⟩,⟨(R u30 Z1511 30),(R (R Z4811 u8 8) u72 72),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2453,Z6867,Z2453,Z2453⟩,⟨Z3274,(R (R Z7737 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,Z4372,Z898,Z898⟩,⟨Z1863,Z5095,Z1863,Z1863⟩,⟨Z2662,(R (R Z7109 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1070,Z4536,Z1070,Z1070⟩,⟨(R Z2222 u123 123),Z5377,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u120 Z2897 120),(R (R Z7335 u24 24) u88 88),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z611,Z4076,Z611,Z611⟩,⟨(R u91 Z1381 91),Z4692,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,Z5852,Z2362,Z2362⟩,⟨(R u121 Z3138 121),(R (R Z7570 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z733,Z4226,Z733,Z733⟩,⟨(R u27 Z1564 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2471,Z6912,Z2471,Z2471⟩,⟨(R u120 Z3301 120),(R (R Z7753 u34 34) u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4430,Z926,Z926⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5125,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u120 Z2691 120),Z7180,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z496,Z3887,Z496,Z496⟩,⟨Z1105,Z4572,Z1105,Z1105⟩,⟨Z2240,Z5479,Z2240,Z2240⟩,⟨(R u121 Z2940 121),Z7378,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,⟨(R u91 Z1421 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6759,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3196,Z7617,Z3196,Z3196⟩⟩,⟨⟨Z764,Z4264,Z764,Z764⟩,⟨Z1606,(R (R Z4874 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u57 Z2490 57),Z6940,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z176,Z3722,Z176,Z176⟩,⟨(R u91 Z970 91),Z4466,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2130,Z5159,Z2130,Z2130⟩,⟨(R (R Z2775 u53 53) u56 56),Z7221,(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4004 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1164,Z4614,Z1164,Z1164⟩,⟨Z2261,Z5601,Z2261,Z2261⟩,⟨(R u121 Z2975 121),(R (R Z7445 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z680,Z4150,Z680,Z680⟩,⟨Z1493,(R (R Z4767 u8 8) u72 72),Z1493,Z1493⟩,⟨Z2436,(R (R Z6821 u24 24) u88 88),Z2436,Z2436⟩,⟨Z3240,(R (R Z7660 u24 24) u88 88),Z3240,Z3240⟩⟩,⟨⟨Z787,Z4296,Z787,Z787⟩,⟨Z1774,Z5010,Z1774,Z1774⟩,⟨Z2578,(R (R Z6993 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3413,Z7836,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z828 u72 72),Z4344,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1835,Z5076,Z1835,Z1835⟩,⟨(R Z2642 u123 123),Z7046,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z300,Z3783,Z300,Z300⟩,⟨(R Z1036 u88 88),Z4512,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2194 u59 59),Z5214,(R Z2194 u59 59),(R Z2194 u59 59)⟩,⟨(R u120 Z2841 120),Z7283,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z592,(R (R Z4048 u8 8) u72 72),Z592,Z592⟩,⟨(R (R Z1354 u89 89) u94 94),Z4662,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u101 Z2316 101),Z5774,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3098,(R (R Z7504 u24 24) u88 88),Z3098,Z3098⟩⟩,⟨⟨Z712,Z4198,Z712,Z712⟩,⟨(R u30 Z1516 30),(R (R Z4827 u8 8) u72 72),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2458,Z6876,Z2458,Z2458⟩,⟨Z3283,(R (R Z7741 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z4388,Z908,Z908⟩,⟨(R Z1867 u98 98),Z5101,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2673 u56 56),(R (R Z7129 u34 34) u98 98),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1083,Z4548,Z1083,Z1083⟩,⟨Z2227,Z5397,Z2227,Z2227⟩,⟨(R u120 (R Z2908 u88 88) 120),(R (R Z7339 u24 24) u88 88),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z615,Z4084,Z615,Z615⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4706,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2371,Z6715,Z2371,Z2371⟩,⟨(R u121 Z3149 121),(R (R Z7574 u24 24) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z747,Z4236,Z747,Z747⟩,⟨(R u27 Z1571 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2475,(R (R Z6922 u34 34) u98 98),Z2475,Z2475⟩,⟨(R u120 Z3305 120),(R (R Z7757 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,Z4438,Z930,Z930⟩,⟨Z2011,Z5131,Z2011,Z2011⟩,⟨(R u101 Z2732 101),(R (R Z7190 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,(R (R Z3980 u8 8) u72 72),Z501,Z501⟩,⟨(R u30 Z1115 30),Z4584,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2249,Z5506,Z2249,Z2249⟩,⟨(R u57 Z2947 57),Z7398,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4120,Z668,Z668⟩,⟨(R u91 Z1425 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,Z6773,Z2414,Z2414⟩,⟨(R Z3206 u94 94),(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z771,Z4272,Z771,Z771⟩,⟨Z1651,(R (R Z4886 u8 8) u72 72),Z1651,Z1651⟩,⟨(R u121 Z2529 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3352,Z7803,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3749,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z979 91),Z4474,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2143 u34 34),Z5164,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u120 Z2790 120),(R (R Z7230 u24 24) u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4012 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1188,Z4622,Z1188,Z1188⟩,⟨Z2265,Z5655,Z2265,Z2265⟩,⟨(R u121 Z2979 121),(R (R Z7449 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z684,Z4158,Z684,Z684⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R Z4775 u8 8) u72 72),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2440,(R (R Z6839 u34 34) u98 98),Z2440,Z2440⟩,⟨Z3257,(R (R Z7667 u24 24) u88 88),Z3257,Z3257⟩⟩,⟨⟨(R Z799 u8 8),Z4310,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5022,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2588 u98 98),(R (R Z6997 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,Z4322,Z807,Z807⟩,⟨(R Z1812 u103 103),Z5039,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2594,Z7011,Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z999,Z4484,Z999,Z999⟩,⟨Z2156,Z5175,Z2156,Z2156⟩,⟨Z2806,(R (R Z7235 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z560,(R (R Z4022 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1196 u88 88),Z4632,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2270,Z5723,Z2270,Z2270⟩,⟨Z3052,Z7470,Z3052,Z3052⟩⟩,⟨⟨Z689,Z4170,Z689,Z689⟩,⟨(R u30 Z1504 30),(R (R Z4783 u8 8) u72 72),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2445,(R (R Z6847 u34 34) u98 98),Z2445,Z2445⟩,⟨(R Z3263 u123 123),(R (R Z7678 u24 24) u88 88),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z862 65),Z4358,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1850,Z5083,Z1850,Z1850⟩,⟨Z2649,Z7061,Z2649,Z2649⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3799,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1042,Z4522,Z1042,Z1042⟩,⟨Z2203,Z5240,Z2203,Z2203⟩,⟨(R u120 Z2886 120),Z7301,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z603,Z4060,Z603,Z603⟩,⟨(R u27 Z1364 27),Z4672,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2341,Z5793,Z2341,Z2341⟩,⟨(R Z3103 u123 123),(R (R Z7522 u34 34) u98 98),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z721 u94 94),Z4208,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1521 30),(R (R Z4838 u8 8) u72 72),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2464,Z6895,Z2464,Z2464⟩,⟨Z3293,(R (R Z7746 u34 34) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,Z4402,Z916,Z916⟩,⟨(R u101 Z1899 101),Z5109,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2680 120),Z7153,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,⟨Z1094,Z4558,Z1094,Z1094⟩,⟨Z2233,Z5432,Z2233,Z2233⟩,⟨(R u57 Z2917 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4094,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1398 27),Z4728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),Z6748,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u30 Z3173 30),(R (R Z7592 u34 34) u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z754,Z4250,Z754,Z754⟩,⟨(R u91 Z1586 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2480,Z6927,Z2480,Z2480⟩,⟨(R u120 Z3310 120),(R (R Z7764 u34 34) u98 98),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨Z935,Z4448,Z935,Z935⟩,⟨(R u57 Z2067 57),Z5146,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2742 101),Z7200,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z509,(R (R Z3990 u8 8) u72 72),Z509,Z509⟩,⟨(R (R Z1142 u88 88) u94 94),Z4594,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2254,Z5557,Z2254,Z2254⟩,⟨(R u57 Z2952 57),Z7421,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z673,Z4132,Z673,Z673⟩,⟨(R u91 Z1430 91),(R (R Z4759 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,(R (R Z6796 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3211,(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z776,Z4282,Z776,Z776⟩,⟨(R Z1657 u88 88),(R (R Z4902 u8 8) u72 72),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2563,(R (R Z6973 u24 24) u88 88),Z2563,Z2563⟩,⟨Z3382,Z7818,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4330,Z815,Z815⟩,⟨Z1818,Z5064,Z1818,Z1818⟩,⟨Z2621,Z7021,Z2621,Z2621⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R Z1014 u24 24),Z4494,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2167 u98 98),Z5181,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z7251 u34 34) u98 98),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z580,(R (R Z4030 u8 8) u72 72),Z580,Z580⟩,⟨Z1200,Z4644,Z1200,Z1200⟩,⟨Z2274,Z5735,Z2274,Z2274⟩,⟨(R Z3075 u59 59),Z7475,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z699,Z4182,Z699,Z699⟩,⟨(R u30 Z1508 30),(R (R Z4793 u8 8) u72 72),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2449,Z6854,Z2449,Z2449⟩,⟨Z3268,(R (R Z7734 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z883,Z4366,Z883,Z883⟩,⟨Z1854,Z5090,Z1854,Z1854⟩,⟨Z2656,(R (R Z7083 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨(R (R Z1067 u5 5) u53 53),Z4530,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2219 u123 123),Z5361,(R Z2219 u123 123),(R Z2219 u123 123)⟩,⟨(R u120 Z2891 120),Z7330,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z608,Z4070,Z608,Z608⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4686,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2352 u45 45),Z5846,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z3132 121),(R (R Z7528 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z726,Z4218,Z726,Z726⟩,⟨(R u27 Z1558 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2468,(R (R Z6907 u34 34) u98 98),Z2468,Z2468⟩,⟨(R u120 Z3298 120),(R (R Z7750 u34 34) u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z922,Z4424,Z922,Z922⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5115,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2687,Z7174,Z2687,Z2687⟩⟩,⟨⟨Z485,Z3882,Z485,Z485⟩,⟨Z1102,Z4566,Z1102,Z1102⟩,⟨Z2237,Z5461,Z2237,Z2237⟩,⟨(R u121 Z2932 121),Z7364,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,⟨(R u27 Z1402 27),(R (R Z4737 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R (R Z6754 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3187,(R (R Z7596 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z759,Z4258,Z759,Z759⟩,⟨(R u91 Z1596 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2486,(R (R Z6934 u24 24) u88 88),Z2486,Z2486⟩,⟨Z3326,Z7769,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z954 27),Z4460,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2109 121),Z5154,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2753,Z7210,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3998 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4602,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2258,Z5596,Z2258,Z2258⟩,⟨(R u57 Z2956 57),(R (R Z7431 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4144,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1461,(R (R Z4763 u8 8) u72 72),Z1461,Z1461⟩,⟨(R Z2432 u103 103),Z6816,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3234 u59 59),(R (R Z7652 u24 24) u88 88),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z781,Z4290,Z781,Z781⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4946,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2567 u34 34),(R (R Z6978 u24 24) u88 88),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3388,Z7824,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z825 u72 72),Z4338,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1826,Z5071,Z1826,Z1826⟩,⟨Z2632,Z7030,Z2632,Z2632⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3776,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1029,Z4506,Z1029,Z1029⟩,⟨Z2175,Z5191,Z2175,Z2175⟩,⟨(R u120 Z2836 120),Z7265,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z589,(R (R Z4042 u8 8) u72 72),Z589,Z589⟩,⟨Z1347,Z4652,Z1347,Z1347⟩,⟨(R u101 Z2310 101),Z5751,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3092,(R (R Z7489 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z706,Z4190,Z706,Z706⟩,⟨(R u30 Z1512 30),(R (R Z4815 u8 8) u72 72),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2454,Z6869,Z2454,Z2454⟩,⟨Z3276,(R (R Z7738 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z4376,Z901,Z901⟩,⟨Z1864,Z5096,Z1864,Z1864⟩,⟨Z2663,(R (R Z7110 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1072,Z4542,Z1072,Z1072⟩,⟨Z2223,Z5379,Z2223,Z2223⟩,⟨(R u120 Z2899 120),(R (R Z7336 u24 24) u88 88),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z612,Z4078,Z612,Z612⟩,⟨(R u91 Z1387 91),Z4700,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,Z5854,Z2365,Z2365⟩,⟨(R u121 Z3142 121),(R (R Z7571 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z737,Z4228,Z737,Z737⟩,⟨(R u27 Z1565 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2472,Z6916,Z2472,Z2472⟩,⟨Z3302,(R (R Z7754 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4432,Z927,Z927⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5127,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u120 Z2692 120),Z7181,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z497,(R (R Z3974 u8 8) u72 72),Z497,Z497⟩,⟨(R u30 Z1112 30),Z4578,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2242,Z5481,Z2242,Z2242⟩,⟨(R u121 Z2942 121),Z7383,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,Z4114,Z660,Z660⟩,⟨(R u91 Z1422 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6760,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3198,Z7625,Z3198,Z3198⟩⟩,⟨⟨Z765,Z4266,Z765,Z765⟩,⟨(R u30 Z1622 30),(R (R Z4876 u8 8) u72 72),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u121 Z2516 121),Z6941,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,Z7798,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z181,Z3727,Z181,Z181⟩,⟨(R u91 Z971 91),Z4468,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2139 u34 34),Z5160,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u120 Z2780 120),Z7225,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4006 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1167,Z4616,Z1167,Z1167⟩,⟨Z2262,Z5606,Z2262,Z2262⟩,⟨(R u121 Z2976 121),(R (R Z7446 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4152,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R (R Z1494 u89 89) u94 94),(R (R Z4772 u8 8) u72 72),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨Z2437,(R (R Z6822 u24 24) u88 88),Z2437,Z2437⟩,⟨Z3245,(R (R Z7661 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z789,Z4304,Z789,Z789⟩,⟨(R (R Z1786 u33 33) u39 39),Z5011,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2580,(R (R Z6994 u34 34) u98 98),Z2580,Z2580⟩,⟨Z3415,Z7844,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z829 u72 72),Z4346,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1836,Z5078,Z1836,Z1836⟩,⟨(R Z2644 u123 123),Z7047,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3784,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1037 u88 88),Z4514,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2195 u59 59),Z5215,(R Z2195 u59 59),(R Z2195 u59 59)⟩,⟨Z2845,Z7294,Z2845,Z2845⟩⟩,⟨⟨Z595,Z4050,Z595,Z595⟩,⟨(R (R Z1355 u89 89) u94 94),Z4664,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u101 Z2317 101),Z5776,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u123 123),(R (R Z7506 u24 24) u88 88),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z715,Z4200,Z715,Z715⟩,⟨(R u30 Z1517 30),(R (R Z4828 u8 8) u72 72),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2460,Z6885,Z2460,Z2460⟩,⟨(R Z3285 u56 56),(R (R Z7742 u34 34) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4392,Z909,Z909⟩,⟨(R Z1868 u98 98),Z5103,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2674 120),(R (R Z7132 u34 34) u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z471,Z3862,Z471,Z471⟩,⟨Z1089,Z4550,Z1089,Z1089⟩,⟨Z2229,Z5403,Z2229,Z2229⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z7341 u24 24) u88 88),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z616,Z4086,Z616,Z616⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨Z2374,(R (R Z6721 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u121 Z3150 121),(R (R Z7575 u24 24) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z749,Z4242,Z749,Z749⟩,⟨(R u27 Z1572 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2476,Z6923,Z2476,Z2476⟩,⟨Z3306,(R (R Z7759 u34 34) u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z931,Z4440,Z931,Z931⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z5132,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u101 Z2734 101),(R (R Z7192 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z504,(R (R Z3982 u8 8) u72 72),Z504,Z504⟩,⟨Z1127,Z4586,Z1127,Z1127⟩,⟨Z2250,Z5507,Z2250,Z2250⟩,⟨(R u57 Z2948 57),(R (R Z7401 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z669,Z4122,Z669,Z669⟩,⟨(R u91 Z1426 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,Z6775,Z2415,Z2415⟩,⟨(R Z3207 u94 94),(R (R (R (R Z7644 u24 24) u34 34) u88 88) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z772,Z4274,Z772,Z772⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z4887 u8 8) u72 72),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2537,(R (R Z6959 u24 24) u88 88),Z2537,Z2537⟩,⟨Z3353,Z7804,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3750,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z980 91),Z4476,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2144,Z5165,Z2144,Z2144⟩,⟨(R u120 Z2792 120),(R (R Z7231 u24 24) u88 88),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4014 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1189,Z4624,Z1189,Z1189⟩,⟨Z2266,Z5656,Z2266,Z2266⟩,⟨(R u121 Z2980 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4160,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R Z1499 u89 89),(R (R Z4776 u8 8) u72 72),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2441,(R (R Z6840 u34 34) u98 98),Z2441,Z2441⟩,⟨(R Z3258 u123 123),(R (R Z7668 u24 24) u88 88),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z800,Z4312,Z800,Z800⟩,⟨Z1799,Z5026,Z1799,Z1799⟩,⟨(R Z2590 u98 98),(R (R Z6998 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29287 ok29287)
