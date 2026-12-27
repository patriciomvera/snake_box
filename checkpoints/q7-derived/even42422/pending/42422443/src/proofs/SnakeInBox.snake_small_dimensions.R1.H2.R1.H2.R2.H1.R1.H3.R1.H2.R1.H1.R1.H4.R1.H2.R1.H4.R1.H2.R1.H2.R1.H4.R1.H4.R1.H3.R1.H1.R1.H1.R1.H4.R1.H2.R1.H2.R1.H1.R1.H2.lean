import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s45686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 10625756967207516225560) (lf 1080958479038251036) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 1153009474127421472) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 9445426598155821203470) (lf 15772459235) (lf 15772459235))) (node (node (lf 95117487743109) (lf 3309885) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351139265865973805) (lf 1144046258022760488) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 5436416009) (lf 1112519962998456388) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639781) (lf 140747824168986) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1677910023) (lf 3252619) (lf 1677910023) (lf 1677910023)) (node (lf 1466419) (lf 1144046262049292388) (lf 1466419) (lf 1466419)) (node (lf 1745093) (lf 9445426594857286320136) (lf 1745093) (lf 1745093)) (node (lf 8389566549) (lf 8781650066171335786528) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345243) (lf 131952939237420) (lf 14832345243) (lf 14832345243)) (node (lf 12819341499) (lf 1071955127001006092) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441861204) (lf 6936669403027247153164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224522429) (lf 8707854098070271393852) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 1080973872201269276) (lf 123705863905425) (lf 123705863905425)) (node (lf 35737953509409) (lf 14764703795) (lf 35737953509409) (lf 35737953509409)) (node (lf 134155788370116) (lf 122055320911886) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 96216999387271) (lf 3195211) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 1144046258291195948) (lf 61026049777679) (lf 61026049777679)) (node (lf 128657491869900) (lf 140754065293392) (lf 128657491869900) (lf 128657491869900)) (node (lf 69826438291503) (lf 9445615755937240875034) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780631) (lf 3309953) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675520925874) (lf 806232303356608520) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038103) (lf 129751499767816) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 130854501072956) (lf 974935) (lf 974935))) (node (node (lf 18144022454287) (lf 131955623592020) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 1071955127135223822) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 8781370831999322030092) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358985967) (lf 9445804930211334963268) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9666265043505212620807) (lf 3244315) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 11745419427) (lf 1080969474288910366) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 1112496871911751728) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778593321) (lf 8707745986390446866446) (lf 6778593321) (lf 6778593321))) (node (node (lf 88520417976457) (lf 3424599) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040452263) (lf 1080980471687053376) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 5682227753418909384712) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 10738073632) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85232590831888008332066826) (lf 756690508969213980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 999897532694511624) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 8781532959386884407304) (lf 16711950537) (lf 16711950537)) (node (lf 8523833435) (lf 140752253354076) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521357582479) (lf 7084252369413516525592) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 1062947928685772826) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699612319) (lf 8781442889593360089100) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841345) (lf 8781713150650979549278) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740205152083657170948) (lf 3506479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101166882300040) (lf 7379562412976084877352) (lf 101166882300040) (lf 101166882300040)) (node (lf 125908377215173) (lf 882808893070671932) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943843) (lf 9445795893325266255886) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 3178861) (lf 1728659) (lf 1728659)) (node (lf 97318524493969) (lf 1117024662405972040) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698602707) (lf 6936615357632695353352) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 882793493264105504) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 1026907586123563038) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 16577036300) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 9445804897225986129928) (lf 16846135515) (lf 16846135515)) (node (lf 68727329366109) (lf 990888681219424304) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843072142) (lf 1080950782456741916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 882803943993278496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 8191345237617185357836) (lf 53332555735073) (lf 53332555735073)) (lf 141304358904001)))) (node (node (node (node (lf 90119) (lf 3358983) (lf 90119) (lf 90119)) (node (lf 106113677910173) (lf 6862999529118679597084) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 11812134960) (lf 12819226783) (lf 12819226783)) (node (lf 1053968771944571042) (lf 7231844330904412749838) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 918820095555379332) (lf 3408193) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992653) (lf 7084387488397454164012) (lf 12684992653) (lf 12684992653)) (node (lf 13490495625) (lf 120958292295760) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 8191147086930162090010) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 1144052859924365436) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 720650712538939400) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 107763951239216) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805813389) (lf 837768496401563700) (lf 10805813389) (lf 10805813389)) (node (lf 138001394393243) (lf 806229005224329230) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 8191048000041778364428) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104127525053) (lf 999906875724660804) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 9298167905236374257692) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 14899142750) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911075) (lf 7231916388498450808846) (lf 16040911075) (lf 16040911075))) (node (node (lf 113811198828687) (lf 3342667) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 7084387492795500675124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 1112511168515915868) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538181550126) (lf 1071941381092147226) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893321) (lf 131952669949963) (lf 10268893321) (lf 10268893321)) (node (lf 417831) (lf 16577003528) (lf 417831) (lf 417831)) (node (lf 14430150809) (lf 792708306576998408) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 122058944790596) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165839) (lf 131955757809750) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 12013748250) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690001951) (lf 107761535320076) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 1153042459476590672) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122439) (lf 3359007) (lf 1122439) (lf 1122439)) (node (lf 15503515783) (lf 9371954882630858309662) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 135801497845808) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843396739112) (lf 999877188910710798) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 6493974569610265067656) (lf 3195229) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 131403384938639) (lf 9371954901322555981888) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 6936606350433440595976) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 130852622024736) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008792731) (lf 954848892573876252) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 1112518859460280328) (lf 2023615) (lf 2023615)) (node (lf 1008923978503880856) (lf 1062924286098538504) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980598971) (lf 130857722298476) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365609119) (lf 1080956279746527256) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 1153006175592538138) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194654) (lf 8781496932788888633356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849))) (node (node (node (lf 7379454313395251101828) (lf 3326257) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772115117) (lf 1080973873006575656) (lf 15772115117) (lf 15772115117)) (node (lf 1026937276696404100) (lf 999902477677985843) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056427) (lf 7231844337501482516506) (lf 2056427) (lf 2056427))) (node (node (lf 14295474323) (lf 3309933) (lf 14295474323) (lf 14295474323)) (node (lf 97318390276241) (lf 1144046260975550548) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327672045637) (lf 8707502788712033533960) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023603) (lf 8781532972581023940640) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069837) (lf 810740301567524904) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 882803942651101196) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 6493893502061884063756) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 8191345257408394657840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 35736342749213) (lf 6862945485923151052828) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298010295745849426076) (lf 87968916832288) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 8707863078881247084556) (lf 141302345490653) (lf 141302345490653)) (lf 141304224686273)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 7084387479601361141788) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356260913) (lf 13153894451) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852630117) (lf 8707583856803861233678) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 8265096202707324796972) (lf 130304812916909) (lf 130304812916909)) (node (lf 876635) (lf 135804584968272) (lf 876635) (lf 876635)) (node (lf 8855504637150434525356) (lf 8117414153830718210074) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 630578718045208584) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 8781370829800298774536) (lf 14967038163) (lf 14967038163)) (node (lf 16980549845) (lf 129754184122416) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 864793392700719162) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 16577052686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 87970325725196) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 8191345268403510935620) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221601413) (lf 3391763) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 1135039057962696732) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 15838666860) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121016421) (lf 8707655914397899292686) (lf 8121016421) (lf 8121016421))) (node (node (lf 927837191354318991) (lf 3260753) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702671) (lf 8265105214304626065460) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 1062971569863491678) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 8781641055673546145818) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393353) (lf 1008916274136809483) (lf 12416393353) (lf 12416393353)) (node (lf 974871) (lf 846775145363636232) (lf 974871) (lf 974871)) (node (lf 16711868617) (lf 8781442887394336833544) (lf 16711868617) (lf 16711868617)) (node (lf 141303956283577) (lf 14764703824) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 52228882882575) (lf 131956697333860) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 846775146571595802) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 129751768203276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106334) (lf 1071986461069115472) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 3825541129) (lf 7084324435803647606824) (lf 3825541129) (lf 3825541129)) (node (lf 9445602263833815416992) (lf 999895880608145456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315742819) (lf 8191345238716696985614) (lf 7315742819) (lf 7315742819))) (node (node (lf 792721505079378056) (lf 3162463) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 26941189365801) (lf 1135039060378615872) (lf 26941189365801) (lf 26941189365801)) (node (lf 184723389923400) (lf 8190984947447971807240) (lf 184723389923400) (lf 184723389923400)) (node (lf 1153054011731837104) (lf 8117360113933724549152) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120407194820755) (lf 756691608480841758) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 1153019920025387016) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 8707854069482969071624) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846119099) (lf 8191201142220318539824) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076303) (lf 1080973871932833816) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 16577200160) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 8707745985290935238668) (lf 1843297) (lf 1843297)) (lf 14167680482238421270592))) (node (node (node (lf 106507) (lf 3359031) (lf 106507) (lf 106507)) (node (lf 128655344124076) (lf 1080981569588084776) (lf 128655344124076) (lf 128655344124076)) (node (lf 117661570236550) (lf 135802840023108) (lf 117661570236550) (lf 117661570236550)) (node (lf 68726792478765) (lf 96767358402586) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295670941) (lf 3260783) (lf 14295670941) (lf 14295670941)) (node (lf 132503030800529) (lf 1117024664016584800) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916741) (lf 84671522357256) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 1062937480238071840) (lf 1859795) (lf 1859795))) (node (node (lf 51131384602653) (lf 963862688898400296) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 76973800554508) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 8117206980551277395980) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8781650074967428808752) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53330676293663) (lf 8412471988117571960860) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 999887084515123232) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 9445795892225754628108) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171700928)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 8412580074508629049372) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222010401) (lf 655411) (lf 35738222010401) (lf 35738222010401)) (node (lf 134706081079493) (lf 103363622961166) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961593105863866925062) (lf 3260741) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 135805658841168) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 8117450182627737239578) (lf 1957999) (lf 1957999))) (node (node (lf 1261038684137005078) (lf 3359103) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1387172460663054386) (lf 1112467182413004808) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1761431) (lf 107761266884616) (lf 1761431) (lf 1761431)) (node (lf 16443416757) (lf 12617121852) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832607389) (lf 1135012668878323776) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026781) (lf 882803942785318926) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 720652911562194956) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023726687) (lf 8707863109667572662340) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 1543577607) (lf 1543577607)) (node (lf 11342766243) (lf 1080958479172468766) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 15972884590) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016361) (lf 8781496933888400261134) (lf 8121016361) (lf 8121016361))) (node (node (lf 97316511015053) (lf 3424597) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 1080987068354265146) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 1071978765091717214) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 8781713113267584204826) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416458905) (lf 131956428505155) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 135798813491208) (lf 1515687) (lf 1515687)) (node (lf 16711950549) (lf 8781496930589865377800) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 17180917840) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615255) (lf 138554572406908) (lf 88521357615255) (lf 88521357615255)) (node (lf 95507501207548606221221916) (lf 135800021450778) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025195679) (lf 792710505600253964) (lf 123710025195679) (lf 123710025195679)) (node (lf 9408965512754617893054) (lf 8781650099156684619868) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740061028098481635332) (lf 3440941) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101166882300070) (lf 7084360464600666636328) (lf 101166882300070) (lf 101166882300070)) (node (lf 11953940565910847266882) (lf 1071953475719815216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 8707863079980758712334) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (node (lf 1369121227842879528) (lf 1080989268317077576) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107603027) (lf 5682236760618164142088) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 7231970441589584003104) (lf 1007667) (lf 1007667))) (node (node (lf 981886983952629915) (lf 864777999537930270) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 806232303625043980) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 8781650052977196253192) (lf 8255168603) (lf 8255168603)) (node (lf 68727731888189) (lf 8117450194722365145136) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7010483411371519295630) (lf 1144046256949018648) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472861) (lf 846764694902824992) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329681) (lf 999876089399083020) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305))) (node (node (node (lf 1206980094170578948) (lf 3522871) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 1080989266169593896) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 999906877402497092) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517228) (lf 120956614574106) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 954862087250788484) (lf 3391859) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8855234388183685070992) (lf 9372063005305799114848) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832804037) (lf 8117261021547782684680) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 8707854082677108604960) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638235) (lf 1116985076229275688) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 999897532962947084) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 9445372553860781031436) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 8117450201319434911804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53330676293657) (lf 6862963500321660567580) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 1062947929088426016) (lf 8523341871) (lf 8523341871)) (node (lf 17248821409) (lf 7231817309306648477710) (lf 17248821409) (lf 17248821409)) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 90117) (lf 90117)) (node (lf 10625756967207516209176) (lf 9297933718055750565916) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 1153019921635999776) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 87970459942926) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3326269) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685025453) (lf 6862999537914772619308) (lf 12685025453) (lf 12685025453)) (node (lf 1646789) (lf 1153029268759904324) (lf 1646789) (lf 1646789)) (node (lf 139104396091597) (lf 7231916395095520575514) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838675991) (lf 3375481) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 1117024664419237990) (lf 434227) (lf 434227)) (node (lf 2007253) (lf 87970057289736) (lf 2007253) (lf 2007253)) (node (lf 7852564565) (lf 9445732852826087604256) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386186381) (lf 1144008873016803372) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 1071933685114978316) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 7231817308207136849932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 8781641074365243818044) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3326221) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 1080980469271134236) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 16577691740) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820260036) (lf 129751902421006) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585039) (lf 1080969475362652206) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832738501) (lf 999920069864292403) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538450182222) (lf 990876586591518746) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893321) (lf 109960827043907) (lf 10268893321) (lf 10268893321)) (node (lf 466995) (lf 1112477078017802248) (lf 466995) (lf 466995)) (node (lf 15101255893) (lf 130851011411976) (lf 15101255893) (lf 15101255893)) (node (lf 2040055) (lf 140750105870396) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 1135023663994601556) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 720660606197432346) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976408625308) (lf 9445453618654073847820) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358985951) (lf 999920069864292432) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9597689991) (lf 3277083) (lf 9597689991) (lf 9597689991)) (node (lf 15503515811) (lf 1080973872335487006) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 96762392371248) (lf 141300197695649) (lf 141300197695649)) (node (lf 8120770601) (lf 8781532962685419290638) (lf 8120770601) (lf 8120770601))) (node (node (lf 97316510998665) (lf 3490135) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819226767) (lf 1080987068756918336) (lf 12819226767) (lf 12819226767)) (node (lf 1695887) (lf 5903588682303826657288) (lf 1695887) (lf 1695887)) (node (lf 9372022478413690945710) (lf 120957017227296) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590957989897477251082) (lf 810733704497758236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 1062924286098300936) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 9445615746041636225032) (lf 15101141145) (lf 15101141145)) (node (lf 17114833147) (lf 129757271130206) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606352326807) (lf 8264843990133075312664) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 1071941381091909658) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 9445525676248111906828) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 9445804944504986124382) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110511187435657) (lf 3178801) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 8265006128515753967656) (lf 12550791341) (lf 12550791341)) (node (lf 1026937276964864197) (lf 103359462211635) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16846282987) (lf 9445804900524521013262) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 1135039060915486792) (lf 132503030849705) (lf 132503030849705)) (node (lf 981902380739747986) (lf 7231763262812585050120) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007219) (lf 8117450185926272122912) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 131951999713310) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 806241099718197260) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 5682236762817187397644) (lf 14832853147) (lf 14832853147)) (node (lf 68727329235005) (lf 999895880608383024) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191210140077751713934) (lf 9150296715071022415900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 1112496870838009888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 8707854071681992327180) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751857)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 7084360458003596869660) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325167) (lf 16577331248) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 720654011073822734) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3440961) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906349229) (lf 1080966176693501996) (lf 15906349229) (lf 15906349229)) (node (lf 745551) (lf 135804450734160) (lf 745551) (lf 745551)) (node (lf 139104127393965) (lf 8707655920994969059354) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546503) (lf 3506553) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 135798813253640) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 8117288043145546956808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 11811815472) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684894365) (lf 864790094165835828) (lf 12684894365) (lf 12684894365)) (node (lf 12819325083) (lf 806232303759261710) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218715) (lf 8707556834106585333772) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 1062957271447371844) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624773776) (lf 1080989265364287516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 16577708126) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007335) (lf 792711605111881742) (lf 15504007335) (lf 15504007335))) (node (node (lf 783713206245908614) (lf 3178833) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142328850567594819598) (lf 1080966177230372916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738445) (lf 1062970470351863900) (lf 14832738445) (lf 14832738445)) (node (lf 132507192090855) (lf 1153006175592775706) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805780617) (lf 131952670171176) (lf 10805780617) (lf 10805780617)) (node (lf 417815) (lf 792708304630841352) (lf 417815) (lf 417815)) (node (lf 15101255881) (lf 8117360100739585015816) (lf 15101255881) (lf 15101255881)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929))) (node (node (lf 17044242358287) (lf 131956428898400) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 10335739930) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 9395896332) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578824415) (lf 1062971565098647632) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 1080989265498505246) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 990888681219186736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843262521384) (lf 1062927584633421838) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 720655664502898824) (lf 3277149) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131404458745999) (lf 1080989267780206656) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 7231754255613330292744) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347121) (lf 140748226822176) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120407194837147) (lf 1008892088102420508) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 1071955126732570632) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 1071931485487497224) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816747) (lf 140753327095916) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421577519247) (lf 1080958478769815576) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 10737836064) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161129118) (lf 882782498147827724) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889394241))) (node (node (node (lf 7379454317793297612932) (lf 3375413) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550791331) (lf 8265096200508301541416) (lf 12550791331) (lf 12550791331)) (node (lf 1026937276964839556) (lf 107757508788275) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941613) (lf 720660608143589402) (lf 1941613) (lf 1941613))) (node (node (lf 14295670937) (lf 3342701) (lf 14295670937) (lf 14295670937)) (node (lf 106114751766673) (lf 1080987070233313366) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287651155091538) (lf 8781289765007005958152) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056419) (lf 9445615759235775758368) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 837761899331797032) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 1112496869495832588) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 6936615359831718608908) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768237) (lf 8707854091473201627184) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53328528793629) (lf 7084306414808068325404) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 135800424103968) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 8781650055176219508748) (lf 123710025212065) (lf 123710025212065)) (lf 141303956250849)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 1080966175619760156) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356162593) (lf 13154803780) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315693637) (lf 8781370833098833657870) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789794823) (lf 3178821) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304007577741) (lf 1080980470344876076) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328519692063621130) (lf 129754385449040) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368015970476) (lf 8707709964190497603610) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 18143619768329) (lf 3416479) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 806221308240166920) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 9445453616455050592264) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 130853695766576) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719763613) (lf 131953878761530) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 806241099852414990) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 6493974566855176880140) (lf 139103322218701) (lf 139103322218701)) (node (lf 9335178535360133824700) (lf 8707854102468317904964) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1613957) (lf 3375385) (lf 1613957) (lf 1613957)) (node (lf 1368227) (lf 1144046257217454108) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 16577822828) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040457) (lf 8781442890692871716878) (lf 6913040457) (lf 6913040457))) (node (node (lf 927837191354310790) (lf 3293521) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040468655) (lf 1080987067951611956) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 1062971565836959838) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 9445723842328297963546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253513) (lf 1008916274136809539) (lf 1253513) (lf 1253513)) (node (lf 93696104730989123072213014) (lf 882803942382665736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 7231970428395444469768) (lf 14430052505) (lf 14430052505)) (node (lf 16712114361) (lf 14898937936) (lf 16712114361) (lf 16712114361))) (node (node (lf 86441664369572614550798358) (lf 1135032460087623780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 882803943590625306) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186910) (lf 130851279847436) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445881521099734106302) (lf 1153051255569743952) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 7379472340983537303592) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 999895882286219312) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 8707854072781503954958) (lf 8255283307) (lf 8255283307))) (node (node (lf 792721505079361672) (lf 3211615) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416622125) (lf 1144046259633373248) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 8707493781512778776584) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663541424) (lf 8191147090228696973344) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 120409073901723) (lf 774706006990356510) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 806222408020246540) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 8781641045777941495816) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 8707709976285125509168) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592731) (lf 1080981568514342936) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 792721498770374688) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051153) (lf 8781532961585907662860) (lf 53332690051153) (lf 53332690051153)) (lf 14167680482238152835136))) (node (node (node (lf 122891) (lf 3408183) (lf 122891) (lf 122891)) (node (lf 128655344107682) (lf 1080987067146305576) (lf 128655344107682) (lf 128655344107682)) (node (lf 126457663258758) (lf 990899682174271556) (lf 126457663258758) (lf 126457663258758)) (node (lf 68726792429613) (lf 103364428267546) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733705035399300) (lf 3285391) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132504104607889) (lf 1135039062526099552) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 6936669400828223897608) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 1071944679627030560) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 1008898685172187176) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 135799081926668) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 8190993956846249820172) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 9445732861622180626480) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 35736342732825) (lf 1080956280014962716) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 999897534305124384) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 84671925010446) (lf 17248821469) (lf 17248821469)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 1080969474154692636) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221944865) (lf 1466448) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008066820260036) (lf 107761669537806) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9961593105864873598986) (lf 3293509) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 1080989266438029356) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794255) (lf 140746078945331) (lf 1794255) (lf 1794255)) (node (lf 69826438324327) (lf 8191237158922709663770) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1261038683667218440) (lf 3383707) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685090997) (lf 693629112828510216) (lf 12685090997) (lf 12685090997)) (node (lf 14967038163) (lf 9127460872) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 120958896275516) (lf 991351) (lf 991351))) (node (node (lf 121508719730829) (lf 1008916277358231624) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 882783600276701198) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 8117288045344570212364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726655) (lf 8781650085962545086532) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 11745435815) (lf 7379562407478526738462) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 17180917879) (lf 141300197728433) (lf 141300197728433)) (node (lf 6912811049) (lf 882783597659455502) (lf 6912811049) (lf 6912811049))) (node (node (lf 88520417992841) (lf 3490133) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458762415) (lf 9298185936127558189114) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 1153043558988234803) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 96767761055776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393353) (lf 702645114417414168) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 990866690986631176) (lf 1515671) (lf 1515671)) (node (lf 15101239449) (lf 882780299124572168) (lf 15101239449) (lf 15101239449)) (node (lf 8523849851) (lf 122060555403356) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615247) (lf 139654084034686) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919687724) (lf 990876586591281178) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025162911) (lf 8117360102938608271372) (lf 123710025162911) (lf 123710025162911)) (node (lf 2105473) (lf 9445732885811436437596) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205143286557491204) (lf 3457325) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768366002312) (lf 8264952085320225423400) (lf 96768366002312) (lf 96768366002312)) (node (lf 11953868501719538221060) (lf 1071955129416925232) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 8781650056275731136526) (lf 15906726115) (lf 15906726115))) (node (node (lf 10109185075051814371347) (lf 3514795) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1369129474381430828) (lf 9150611991234194735176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 5903597689503081414664) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 8117414157129253093408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983818403986) (lf 900806796556959774) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 9395658764) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 9445732839631948070920) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 8191237171017337569328) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191075032088930599054) (lf 6346391615862070296604) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103915996946589) (lf 846775146974248992) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332689952801) (lf 1062926485121794060) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969585))) (node (node (node (lf 1206988890263601156) (lf 3440955) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 1080990365681238056) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436416069) (lf 1112511166905303108) (lf 5436416069) (lf 5436416069)) (node (lf 13429788191944845590572) (lf 122056126218266) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087519223940) (lf 3424627) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8855301943827497320592) (lf 9372081019704308629600) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443482325) (lf 8191047997842755108872) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 8781641058972081029152) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682651) (lf 1134999474738790440) (lf 121506840682651) (lf 121506840682651)) (node (lf 11584834534455804051482) (lf 1112511163147206668) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555767837) (lf 5903651734897633214476) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 8191237177614407335996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625612834976808796184) (lf 7084324429206577840156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 1062937480976498720) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 693632413309550606) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8412499009715336232988) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 11811577904) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 6493974567954688507918) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479126669) (lf 3350935) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686285) (lf 7084360466799689891884) (lf 11879686285) (lf 11879686285)) (node (lf 13490495625) (lf 1153057307447263300) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 792718202181648410) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838725143) (lf 3408249) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 1135043461646352504) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 6493974564656153624584) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 8781713116566119088160) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230797) (lf 864786795630952494) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107355) (lf 1112519959240359948) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 693631313797922828) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 8707863105269526151228) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 7084274890716363292816) (lf 8412679153700431380508) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 14898937907) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134156258156740) (lf 130851414065166) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142112670088899641358) (lf 1080973873409228846) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15906480325) (lf 999920075568562268) (lf 15906480325) (lf 15906480325)) (node (lf 13503516619794991923246) (lf 999883785980477466) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253527) (lf 16107307019) (lf 1253527) (lf 1253527)) (node (lf 466967) (lf 9127223304) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 140746616209416) (lf 14430150857) (lf 14430150857)) (node (lf 2089207) (lf 13153992772) (lf 2089207) (lf 2089207))) (node (node (lf 18144022421519) (lf 1008923973939626070) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 806232304564568090) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 1062970465587003472) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 8412724190796216795166) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 98418102501424) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843396968520) (lf 9445615749340171108366) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 97317584773261) (lf 3539287) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 122056528871456) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85232590957988797898440714) (lf 837755302262030364) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 1062947927477813256) (lf 1564839) (lf 1564839)) (node (lf 16711753881) (lf 990866690986868744) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 130856782774366) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282383) (lf 9297861658262689251352) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 1071955127940530202) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194702) (lf 7231970430594467725324) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808577))) (node (node (node (lf 6198790635083801870468) (lf 3211569) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772016813) (lf 1080969474959999016) (lf 15772016813) (lf 15772016813)) (node (lf 954875284611965060) (lf 990895278289027123) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1958123) (lf 87971265249306) (lf 1958123) (lf 1958123))) (node (node (lf 14161207443) (lf 3244397) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 1144046260170244168) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 8117206978352254140424) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 8191237162221244547104) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 1134993977180651550) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 1112485874379390988) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 5903597691702104670220) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 1062946276331094064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1318945) (lf 9371657643955939688476) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 87966299349024) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010214945) (lf 8781641047976964751372) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751809)))) (node (node (node (node (lf 548871) (lf 3424519) (lf 548871) (lf 548871)) (node (lf 88521357598865) (lf 1080962877084827676) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 12616958003) (lf 17114325151) (lf 17114325151)) (node (lf 7315693667) (lf 8117288046444081840142) (lf 7315693667) (lf 7315693667))) (node (node (lf 918828892453732493) (lf 3473729) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906218125) (lf 1080969475228434476) (lf 15906218125) (lf 15906218125)) (node (lf 876623) (lf 122052099571763) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 8781442897289941483546) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429708439) (lf 3187075) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 135800423866400) (lf 1532083) (lf 1532083)) (node (lf 1540295949585891350) (lf 8191075019440519381000) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114357) (lf 120958090969136) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832378013) (lf 131953476108340) (lf 14832378013) (lf 14832378013)) (node (lf 16845889723) (lf 9529876494) (lf 16845889723) (lf 16845889723)) (node (lf 123709890977949) (lf 8781343810401557757964) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131196) (lf 1071964470836330564) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 9298185919634883772444) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 15838576691) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 8117360104038119899150) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764486) (lf 3211601) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702695) (lf 1080969475765305396) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 1153042462899437660) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090799) (lf 8191345245313766752282) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416458905) (lf 131952938606636) (lf 12416458905) (lf 12416458905)) (node (lf 974911) (lf 806241099449761800) (lf 974911) (lf 974911)) (node (lf 16711950551) (lf 8191147077034557440008) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 130855037943876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636696870927) (lf 1135030261064368224) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311925) (lf 792718200235491354) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 120955675049996) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824383) (lf 1071978764487606352) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 9298185920734395400222) (lf 2751782921) (lf 2751782921)) (node (lf 9445602264933595480224) (lf 990888683031461936) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 1071934784022380558) (lf 1925227) (lf 1925227))) (node (node (lf 792713258540826760) (lf 3293533) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715618958) (lf 9298185939426093072448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513262256791076936) (lf 630578719991365640) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140753663541484) (lf 7231916398394055458848) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 120409073885339) (lf 131951865495580) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 1112519958971924488) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 1152996279988125704) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 140753461313646) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218076311) (lf 8265006119719660945432) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665309) (lf 12013797408) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 8117450174931155845132) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785))) (node (node (node (lf 7379454317793767399558) (lf 3391797) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102266259734690) (lf 1080980470076440616) (lf 102266259734690) (lf 102266259734690)) (node (lf 15503909065) (lf 107764152664132) (lf 15503909065) (lf 15503909065)) (node (lf 68726792478821) (lf 8117288053041151606810) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12147990661) (lf 3162479) (lf 12147990661) (lf 12147990661)) (node (lf 132503030833297) (lf 1080989269927690336) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287650685304900) (lf 9445372551661757775880) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056403) (lf 990879885126402080) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 864783497096069160) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 76971183071244) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 7231763265011608305676) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768221) (lf 8781641067768174051376) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 35736342749209) (lf 7822176177757792567324) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 990879885126164512) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 9445732841830971326476) (lf 17248821471) (lf 17248821471)) (lf 141303419248833)))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 9297996768450533867548) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862583841) (lf 13154312260) (lf 70922862583841) (lf 70922862583841)) (node (lf 7852564549) (lf 9445453619753585475598) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879698046982) (lf 3195205) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 9298113870836938735660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695949) (lf 135805524607056) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 8781496940485470027802) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31338296188937) (lf 3441021) (lf 31338296188937) (lf 31338296188937)) (node (lf 1387141674337476658) (lf 630578722608611336) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1827031) (lf 96766150443016) (lf 1827031) (lf 1827031)) (node (lf 16443547861) (lf 140749300564016) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861581) (lf 1135009370343440442) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026805) (lf 1112485874513608718) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 6936696424625011425292) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 8781641078763290329156) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1105927) (lf 3408153) (lf 1105927) (lf 1105927)) (node (lf 1859747) (lf 1080956280149180446) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 15972810803) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040425) (lf 7231970431693979353102) (lf 6913040425) (lf 6913040425))) (node (node (lf 79724190736521) (lf 3342673) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 1080969476167958586) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 1071978764487606323) (lf 7449747535) (lf 7449747535)) (node (lf 132507191861423) (lf 8707863086577828479002) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1515673) (lf 131954817695811) (lf 1515673) (lf 1515673)) (node (lf 1515699) (lf 74772159815688) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 8117414143935113560072) (lf 16711868569) (lf 16711868569)) (node (lf 17249018041) (lf 15838576720) (lf 17249018041) (lf 17249018041))) (node (node (lf 86441664369572614550765582) (lf 131956831551590) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33538661785629) (lf 84667764465690) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 140746884644876) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 1153052355081388112) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3326241) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 1080958479843557416) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 1062946276330856496) (lf 1613893) (lf 1613893)) (node (lf 7449960547) (lf 8781641049076476379150) (lf 7449960547) (lf 7449960547))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 8412724213885960978504) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580936) (lf 8781280757807751200776) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753663525040) (lf 8707655924293503942688) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 837756402579759250) (lf 810734804009386014) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 693631311851765772) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 9445723832432693313544) (lf 6376104027) (lf 6376104027)) (node (lf 2072701) (lf 8781496952580097933360) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 1080987066072563736) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 792721503333777440) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 9445615748240659480588) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002361))) (node (node (node (lf 221195) (lf 3424567) (lf 221195) (lf 221195)) (node (lf 128655344124066) (lf 9150593959243499175976) (lf 128655344124066) (lf 128655344124066)) (node (lf 126458200129670) (lf 999906875724562483) (lf 126458200129670) (lf 126458200129670)) (node (lf 1639378441399517284) (lf 107762474844186) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 954848893111255172) (lf 3309935) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 7084346957107568115856) (lf 1144046261780856928) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804051) (lf 7231817306008113594376) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 1153009474127659040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805813403) (lf 1026913083681701928) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 990890333708189708) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294557) (lf 8707502790911056789516) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 8781713125362212110384) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53328528777241) (lf 9297915703657241051164) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523358271) (lf 1112511164489383968) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 6493947546356924235790) (lf 15101304993) (lf 15101304993)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 9298023790048298139676) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567473) (lf 974928) (lf 70922862567473) (lf 70922862567473)) (node (lf 134156258156770) (lf 9530114062) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 81605370723245044522893318) (lf 3342661) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 9298185928430976794668) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925327) (lf 140749501890640) (lf 1925327) (lf 1925327)) (node (lf 61030076833839) (lf 8707745992987516633114) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10330428900450345598984) (lf 3441023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16443187381) (lf 806229004821676040) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631447) (lf 120955406614536) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040503) (lf 122058407919676) (lf 1040503) (lf 1040503))) (node (node (lf 8117414157133615939724) (lf 131954818285640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504365) (lf 990890333842407438) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 8191075021639542636556) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 9445732872617296904260) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543626759) (lf 3162395) (lf 1543626759) (lf 1543626759)) (node (lf 11342766215) (lf 7822284265248361283614) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728417) (lf 846773490995847216) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121000009) (lf 8117450176030667472910) (lf 8121000009) (lf 8121000009))) (node (node (lf 97316511015049) (lf 3359063) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221903) (lf 8412616123096857378880) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 1153043558988439646) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 103364830920736) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269787) (lf 131951597060120) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 990890333439754248) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 8117450172732132589576) (lf 16711852233) (lf 16711852233)) (node (lf 8389615723) (lf 129757136912476) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282395) (lf 1135043455203901560) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919622172) (lf 990890334647713818) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862815) (lf 8191147079233580695564) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841401) (lf 8781713149551467921500) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740205152082650513412) (lf 3359023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101166412513416) (lf 9150395800859894513704) (lf 101166412513416) (lf 101166412513416)) (node (lf 11953940559313576148996) (lf 1112519961656279088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 9445732842930482954254) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237139) (lf 3211625) (lf 1237139) (lf 1237139)) (node (lf 1369129474381430824) (lf 9298185943824139583560) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698586323) (lf 78074452492296) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 8707709967489032486944) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621714) (lf 954849992085504030) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 12013633548) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 8781713103371979554824) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492541) (lf 8707746005082144538672) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843104918) (lf 8264852999531353325596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 846764698862321696) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329633) (lf 1071933684510752780) (lf 70925010329633) (lf 70925010329633)) (lf 141304358969537))) (node (node (node (lf 1206988891270258698) (lf 3522875) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 1117024660258488360) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1062957276212330564) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399468076) (lf 129752707727386) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 954862087519273092) (lf 3506547) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8855301943827497287824) (lf 1080990369707769956) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1810645) (lf 8707556831907562078216) (lf 1810645) (lf 1810645)) (node (lf 8121131061) (lf 9445723845626832846880) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537361549) (lf 1144006673993547816) (lf 10537361549) (lf 10537361549)) (node (lf 11585104751533025091634) (lf 1062947927746248716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 84671790792716) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 8707746011679214305340) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10625756950164884652056) (lf 7822194192156302082076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 1071944680231256096) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 8707556835206096961550) (lf 7181475939) (lf 7181475939)) (lf 3227907))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 88521357631633) (lf 1080959578549895196) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325179) (lf 12013928496) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 6936696425724523053070) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907479523460) (lf 3375425) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906250925) (lf 1080962878158569516) (lf 15906250925) (lf 15906250925)) (node (lf 1646729) (lf 120952453726259) (lf 1646729) (lf 1646729)) (node (lf 132507057627309) (lf 8117360110635189665818) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 1144050660901109880) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 6936696422425988169736) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 103365904662576) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 131953073455150) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845873339) (lf 1153019920293822476) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 8117261023746805940236) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664395965) (lf 990899676335702084) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 1080987066340999196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288241712) (lf 14899634270) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 140747018862606) (lf 1892455) (lf 1892455))) (node (node (lf 113811198713999) (lf 3293515) (lf 113811198713999) (lf 113811198713999)) (node (lf 11142328850567662002214) (lf 1080987067548958766) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 999920071542030428) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538449985582) (lf 1062934181703188506) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780631) (lf 16107307075) (lf 10805780631) (lf 10805780631)) (node (lf 516147) (lf 12013600776) (lf 516147) (lf 516147)) (node (lf 16711868629) (lf 7231916385199915925512) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 120959433146436) (lf 2023655) (lf 2023655))) (node (node (lf 34636831121423) (lf 1035945571703898198) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860061) (lf 10335182874) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 103363488743436) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 1071977664975962192) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 1080987066475216926) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 96765009854512) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621351947657871400) (lf 990869989521752078) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 97317584773257) (lf 3178845) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040452239) (lf 9298167925027583557696) (lf 16040452239) (lf 16040452239)) (node (lf 14966972559) (lf 6493884492663606050824) (lf 14966972559) (lf 14966972559)) (node (lf 132507192107185) (lf 129753110380576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897410068490) (lf 864776900026302492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 1062924286836965384) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227720) (lf 999873890375827464) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599003) (lf 140752387571806) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326799) (lf 8412426949922274918424) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 1112519960179884058) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265145767599913156766) (lf 8117414146134136815628) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023611969))) (node (node (node (lf 7379382255801213173892) (lf 3309873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550774947) (lf 8265042157312772997160) (lf 12550774947) (lf 12550774947)) (node (lf 1026932878649892996) (lf 990895284127760444) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925347) (lf 6936696432321592819738) (lf 1925347) (lf 1925347))) (node (node (lf 14161240211) (lf 3260781) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 1080987070099095636) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995625029) (lf 8190993954647226564616) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 8707745996286051516448) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025421) (lf 774711504548495400) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 846775145632071692) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 78074720927756) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 1071953475720052784) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18144022470681) (lf 6346436651858344083484) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 98417028759584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 9445723834631716569100) (lf 15101321437) (lf 15101321437)) (lf 141304224686305)))) (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 9297969746852769595420) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 12617932860) (lf 1581121) (lf 1581121)) (node (lf 6778806341) (lf 8191075022739054264334) (lf 6778806341) (lf 6778806341))) (node (node (lf 918828892453707908) (lf 3506497) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511117) (lf 9371810775139363586092) (lf 103915728511117) (lf 103915728511117)) (node (lf 647179) (lf 122057803939920) (lf 647179) (lf 647179)) (node (lf 9298240007368016167084) (lf 7231970438291049119770) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 2023475) (lf 1466531) (lf 1466531)) (node (lf 1540295950055694358) (lf 8707583853505326350344) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 16980549861) (lf 122057602613296) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 1135006071808557108) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845856923) (lf 12013649934) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766869) (lf 9445426597056309575692) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345000124) (lf 1153029265336959044) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1155205) (lf 3326223) (lf 1155205) (lf 1155205)) (node (lf 8265006124671490523280) (lf 1117024659453181980) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744817) (lf 15839158380) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 8191147080333092323342) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927837190414786694) (lf 3244369) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819243183) (lf 8412616116499787612212) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097415308) (lf 1062971565098647603) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735783) (lf 8707854079378573721626) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1319065) (lf 131954280783936) (lf 1319065) (lf 1319065)) (node (lf 974887) (lf 846751500763291656) (lf 974887) (lf 974887)) (node (lf 15101255833) (lf 8707655911099364409352) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 140750642741316) (lf 17249018101) (lf 17249018101))) (node (node (lf 52228882915343) (lf 1144037460319125600) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 846761396367941658) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186958) (lf 122055186694156) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140203773386943) (lf 1153043558988234832) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1171591) (lf 3178785) (lf 1171591) (lf 1171591)) (node (lf 3288670217) (lf 1144046257351671838) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933327044768) (lf 1112510066051481648) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 1152999578523009038) (lf 7449976939) (lf 7449976939))) (node (node (lf 792721505079378060) (lf 3342685) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1450033) (lf 1117024661869101120) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 8117197971152999383048) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507124990128) (lf 792721500716531744) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 102815008776339) (lf 1134992877669023772) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 1152996279987888136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 8191345235418162102280) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816699) (lf 7231970450385677025328) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014032031887) (lf 8265042148516679974936) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 10738393120) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 8191237151226128269324) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680482238421467232))) (node (node (node (lf 7379454317793767399556) (lf 3522869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128654538801314) (lf 9298113868637915480104) (lf 128654538801314) (lf 128654538801314)) (node (lf 126458200178888) (lf 107760126132292) (lf 126458200178888) (lf 126458200178888)) (node (lf 59930565189677) (lf 8707583863400931000346) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14295474309) (lf 3211631) (lf 14295474309) (lf 14295474309)) (node (lf 106114751733905) (lf 1080990369439334496) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 5903651732698609958920) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 999887084515360800) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521677) (lf 900812294115098664) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 98415686582284) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 639588118269378572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768189) (lf 8707863098672456384560) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53328528793625) (lf 8264898035527627112476) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592315) (lf 990890335050367008) (lf 4362592315) (lf 4362592315)) (node (lf 15101321377) (lf 8781713105571002810380) (lf 15101321377) (lf 15101321377)) (lf 9482770506747171700960)))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 8265006121918684200988) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738222010417) (lf 16577495108) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307497681093) (lf 96766553096206) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9961593097067773902854) (lf 3227973) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062952877965025420) (lf 1080987067414741036) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 130853897093200) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 882790194729222170) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261025489527685128) (lf 3539325) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11363716799950966136882) (lf 806222407751811080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038103) (lf 103363220307976) (lf 14967038103) (lf 14967038103)) (node (lf 16443547829) (lf 107764756545596) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345229) (lf 131954281414720) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026797) (lf 882783596854009870) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717709) (lf 7231844329804901122060) (lf 139103053717709) (lf 139103053717709)) (node (lf 2089087) (lf 9445723865418042146884) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1006706695) (lf 1006706695)) (node (lf 3154452519) (lf 8412490003615593103390) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 15973376110) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121016393) (lf 8117414147233648443406) (lf 8121016393) (lf 8121016393))) (node (node (lf 88520417992845) (lf 3391829) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403519221927) (lf 8265042167208377647162) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 1071978769118249054) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485287) (lf 8781650062872800903194) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805780617) (lf 131956428505099) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 98415418146824) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 8191201120230085984264) (lf 15101239497) (lf 15101239497)) (node (lf 1153058410315284664) (lf 15972810832) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572064459407374) (lf 136355549151352) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570745373) (lf 98416626106394) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424395685918) (lf 7231916387398939181068) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881518900173848766) (lf 8707863122861712195676) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 40134926082057) (lf 3375405) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 7379481348182792060968) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 55531042054213) (lf 1062946277069520944) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255299691) (lf 9445723835731228196878) (lf 8255299691) (lf 8255299691))) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681343016) (lf 1080987069293789256) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167571) (lf 9445363544462503018504) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 8781442900588476366880) (lf 958515) (lf 958515))) (node (node (lf 981871590655615122) (lf 837756401773658142) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 806229005090111500) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 8707863076682223829000) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607261) (lf 882802289357127728) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 122608365592719) (lf 1080989265095852056) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 1112485875721568288) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051105) (lf 990868890010124300) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337))) (node (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9298167911833444024360) (lf 1417261) (lf 1417261)) (node (lf 126458200178822) (lf 999906881429028932) (lf 126458200178822) (lf 126458200178822)) (node (lf 1639370194860933164) (lf 10335420442) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 954862087519273106) (lf 3482023) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8855301943827497320616) (lf 9298276029010826690656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 693629114774667272) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 8191345248612301635616) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397517) (lf 131952670801960) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 999876089398845452) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605853) (lf 8781289767206029213708) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 9445804919216218685488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293661) (lf 6641602571436743295004) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 1062937480237834272) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474209) (lf 6936669404126758780942) (lf 141302345474209) (lf 141302345474209)) (lf 9482770504547611443392)))) (node (node (node (node (lf 89070240841860) (lf 3260685) (lf 89070240841860) (lf 89070240841860)) (node (lf 106113677861009) (lf 8412616103305648078876) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862567457) (lf 2023504) (lf 70922862567457) (lf 70922862567457)) (node (lf 129757741859012) (lf 120955809267726) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 87420906365063) (lf 3162443) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060943) (lf 1135039059036438572) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 140746079264848) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 8781532969282489057306) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261038684137005064) (lf 3211649) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16443220149) (lf 720650710592782344) (lf 16443220149) (lf 16443220149)) (node (lf 14430134423) (lf 122054918258696) (lf 14430134423) (lf 14430134423)) (node (lf 974951) (lf 129754989428796) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1008922874427998292) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 1112510063769780238) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 8707583855704349605900) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634616894) (lf 9445795923012080205892) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3195163) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 8412580075608140677150) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 882803945067020336) (lf 106115288670369) (lf 106115288670369)) (node (lf 8120999977) (lf 8191237152325639897102) (lf 8120999977) (lf 8120999977))) (node (node (lf 97317584773263) (lf 3408215) (lf 97317584773263) (lf 97317584773263)) (node (lf 11745419407) (lf 1080973874617188416) (lf 11745419407) (lf 11745419407)) (node (lf 1827023) (lf 5239505895649074839560) (lf 1827023) (lf 1827023)) (node (lf 8855513644349823500462) (lf 107762877497376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85231410240267290920763402) (lf 711654512695427100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 999873890375589896) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 8191237149027105013768) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 130856648556636) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326811) (lf 1144052853481914492) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714816837451367415836) (lf 999883785980239898) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 122610245099679) (lf 8707655913298387664908) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841377) (lf 9445795936206219739228) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205152083657170950) (lf 3440943) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 7084387486198430908456) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910645915652) (lf 1153018270220443696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941739) (lf 8781713106670514438158) (lf 1941739) (lf 1941739))) (node (node (lf 1269907) (lf 3309929) (lf 1269907) (lf 1269907)) (node (lf 1369129474381414440) (lf 1080990367828721736) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916691) (lf 6493893499862860808200) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8781496943784004911136) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 1008893187614048286) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 9396215820) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 9445795890026731372552) (lf 14832853203) (lf 14832853203)) (node (lf 70926889361469) (lf 8781532981377116962864) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191210140627843104910) (lf 8412426952121298173980) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905906333) (lf 882793492458659872) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 1152998479011381260) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904033))) (node (node (node (lf 9887652997285959254020) (lf 3277117) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 1135039058768003112) (lf 59927477723149) (lf 59927477723149)) (node (lf 4899512329) (lf 1071964475467087940) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 130852219371546) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080579607) (lf 3539315) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 1117024664285020260) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16443416773) (lf 8781343808202534502408) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 8707863089876363362336) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861595) (lf 1026915282704957484) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 1112518859728715788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 6493947545257412608012) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 8781532987974186729532) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756967207516225564) (lf 8264916049926136627228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 1112519960582537248) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 8781343811501069385742) (lf 15504023779) (lf 15504023779)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p45686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec05f82991ab23dc413e90088fc7125424184710a32144c3948473094e18a431687e314870c4418789d18066007a3f1c499092a274452187350e5e0d3c37a87e3058a1b023f1c499092e1f8c1c687529487154409c8137069e10c43fb86c90d62406452180cd19ce38bc127896e9487420c7e749d18f421e9c37a834f0e5e04e42a842a98966132c25a84b70ba2125415485e11e022fd45f98e0f0906013c23884730a261464314862d212614044e8855114861e9c09a834e94872fcc5fa84a714860d3c09d836d01a61b243fb4a43894e126424a82cb0d821b2409980d293a3126424a8735069e1e9c1658fcf14861b02154c4a3094e174424a8fb9195232947288ef70906013c23884730a261464314862d212627447e782a90d921abc0698133148614042a84a438932125c3f187350e5e0d3c37a84050ea50aa62518ca519523ee465384a70f76126424a86c1154a1e843d386f5069e1bdc39784ff06a22b842a8872d02760db41b8890301a6353c55f8a6912360b3c1f8824d10ba0aa24e8c2bd01460b2c35880d3069e290c09d81ef13a1424e05786b113394026011824f2011424616380b2a11f12cc794508d8eaa19e24a4c2c7015d082625984cb096a12dc25284ad0952423410489491c7e3e6c7c88dcf009e1b142f0899d1dca0b1c7e781bb040e3a6c0b48a2092932524846c4a9094a12cc25b85d1092e125463d908b1f2e38f42f290891dc5422e25b85d1092e12542ef85e11c8a42247754c7b9f3a177c7c842098952129425984b5096e174424c84950412252471f8f9b1f2231ec63b804f0d8a178477282c71f9e02bc35f86c1081a0704106846d0c5a0d3c39a854a90cf235c43349498a2a422a104d08d0411097e3d287ee8413139425484ad094a12cc25a84b7092e125471f8f9b1f22373c02785e11dca1494243853d08ee34fc011820902be05a474d80df0376055a104c6c5091e122c2e8825f00f2208c44288cf0b0e1d543f787f90d76086410480aa84bf12a425284b3096a12dc247848b0ba212544a4908d1c7e34fc7cd8f91009e008c36285e100f225347728823017e149429e88851eb611dc467824f0c5a161c4f9825f0eaa110c3fc508d8a4a422e25484a5096a12dc2e88497092a171c2e287a514473e5472185e1038e3ba24a4c4ad094a125c24a894914461b2c36280cd01a63e6c844c515210f071c2e35055804e4152842c4ad011d416601984a320b13fde2548ff6a10707040e2834ea103178426a507f91ae23a22e6c4a7011d17262e6849b0b9141f624e849f0b8d21c6392840710e11ed639287b4a0f700b42448468904b2094486880ea0f3364c0b48ed0a0ef0cec19b81e2a0eb17ac2cf507386960d140f148a99152124a838c895115941be013906d80f6133c835c823110a22d2409c901102541a648788e28fc310043f0844ea0cf05bc743437f860a0dfa832c33b066e076248cc91b12311cde39183730e6d418e2ad81af028141861a3844ea0bf0874226505d8432113282dd05300f522564878894a0b313e423250579fb2206282ac07908b6414e411888511394146468890d1155413e0998066a09b0bc40674cef82d233ba082c10509ae1432825c7230e6d412609b8066a05b1c8c81650478a2a171a822c1370451410e27786f4a08304bc079503f8e460dcc816503d8dda1e3a437c40b0d7d201e403886e862f0c0c18b49078e4a1d0c3d848b7922622da445c88b1212241a81dc70f0f1d242e402890aa07321b44825037881a07620efc4fd01f5076e0ed834703bd40d617686d4a067206c41bc90f10a1186e2ff861a823b20dc08e50318e461c341b48736a05f20cc08c48bd917a20ca7f0c83510db244c43648718e9e1ed21a9c353060609347f083189017202c43883329fbf04641998fdf106520de41b8909111540b63838736a0571d0c37a4839826e01aa402c80510710c861858320a05304cc035437d860a0df245ec91b1179409e3a187b294bf17d40978a59831a08ba3cac56302ad1e463ca86dd0f21221e4f58a59073e297a312c70f0f261bac30e461f8e221e4a303c3331fbe221a121c7270486181c31744518c3e1b7c312444d88a20cdc2265025866e0d1412e4b05959e2c143e08b06a04714142cd5021837e407e06f8156a03b00c4044501b8e2a186a80cc37104bd405e0c49015805e0222220c441085e0d3a809c51508e1237e7ff86130c8f226c32388019002237a472c8e5112f240444b450f8e42143a808c4ab005e065c0444fcd80623f32807c85f121221d2806c031094e022a130c31102123f4a12dc25b06720982805c2470bfe18ba804c07b200f0b64432c81b121e2192802c0ad015e01a4033810d08120dc47e9500385661afa800c24f05b13ffe2298613004a11723ffc07b103a1ffc44b845c9ffb184c33b4ffb903e3fe647988ca9fef197c2504ff58cb212827f9c2350de93fc614686909fdf04ac0794fed870606f40aa4feb853e02627f4c569094101ee038807a813301cc04c4fe7856202ba7f2c37104b1142e28586db117e3f8e48988f89fc30ccc4358fdf923621c27eec8191fb724344124fd9921a20f27ebc83f121e209a7eac8e911ae20827e9c727047e0d3a7e8c4070e9e0e427e7c4c901653f3625384669f972c0c31a8a7c9f9318cc5704fc7847e18ba7e2c05108ed) (q (ReplayFast.packedGroup 6 0x21e6199889110f143863fa90e10fed20fe487883e9d23199c8734e67869e013415f80b29193080c41bc8371191371e7338d951b0205946e34e679cce05840b78e909ccf3b6c0b48e66a293093c02f51479022206e487881a9fa30c347e848cb919623cc44c5145803202b28a1d1431bc205ac6c4514382ce05cc7565141837642c289fc74d0f6944f63b28678a277008c127807b10ca0b7a124c023049144e643282daa26f0b0c1a751358f4e0b2c360511b8b3e166c3a4871122350e461868405072144ce1ff8447067607726bdcd7b02da058c0b88d869cdb0b1c7e74d7b9cda05cc0b58d7a9cdb366c0b38e6c91cf1234245876511cd44c60c281d8a25f178c2c2512d861a0e42895c2c70cca09ba72bc75d0eca395a894c41b05b542ce20d90b2a24f19a437a50c98bd6157486450f5831243d2892c66504e121a64428868a247136c37a51218bce4322473c8e70cf1447e39a87f291f323e436d511d805e05f406f80faa1ef0b1c33290f6909b236c426500f82c63612155c333201e0aaa88dc4f52233442437a51178a0a11aa88ac0270c261ffa889c58322234334456509183a24242471c8e3121e22b2030c4e50b41017e030800100bd443e088822c868f0d1c223510d881a1ed2885c81f10a6080a460c9091181442633384a0a20f19a433386f4907b20f4486884ea20b010c05a80aea2070b1c86550c18f4a430283ac55d20e944062f9859ea1ff22d442ac88510a943f633186610de9431e24090c6a1f7106c0ff50f98a0a168a87bc275003602ca87ac12f044d43ce016848908cd43c616d81ff0532067c05950ef8ace198c25050ed831a166a875c11101e943a62b48158a1cf08d413a50e58f5e172a871c7a50d8143863838792a1bf05f406f80f2a1b305dc86c8088a1bb17542c250dba03208b286cc49702ad435e00d90aaa1ab00540ad500185324002869c4e50b0d43462b4815c90ff23cc43f4823910a208a429c8f310a5433e332829704e1433648788c8a197199436050c989fa166a863c24f00b9239e47390c59ff21612861c665094143062f685caa17f02cc02180d2a17b15743d285e90b9542ee388878ca173010c05a80aca16f05c42c250b589021352859c24f05bd42c606f8794a15f010c05d80aca15b0de4855c66504e9424606f908b8ad2055a7d0c4ab016e06440444f73804601ea728c4d505be390643388b29c0312343f14ba18e521c942e74b9f892e12545cec7290e4a1712510c499057e08cc137464783ae102c05944cb8c263d22247c3410de618ba154c64708b9092603c881910362434487883d10220504005805c841312dc1248a210552128c104848f0bca132c72b448f84120aa42518a21096e174424b849517422e747068b9f0a2a120c24785c700a601440e4834f027214042a44ba184120aa4265c04f091f12547b942098552128c5108249041212cc26584b5096e3eec7288fb90bca013c2418ef717421b547b4899d0176398c6a742a99442082425984b5096e123424785e505523ca2671c193045d2e8624a8b99817e23a615e80ae8553174424c8e0100ee2e64257801b0092013c6718ba11c82008c154827704fa09bc1598e288553125c03d882111ae23a433c87550eba0aa471a4e01892e125428a85c71c02071c77184ab1b2d380671e84ab1ad92e662e88077095e3e8424b84950a2a171c2e284770386071c0e4872517422e643d586290c5a0d3c09c90891c021bd2844c4fb0e66152a7d0c497092a38247748be317c214542e385c508ee07540eb87ab0c5218b41a78fa10dea13ec39981350a953e8624b8e0189de321607084e2891f288412484b3096a12dc247848b0ba2125c24a8f971c8a320c6428fa11f3a12ac0278dd51c023bac28a90130b8e171423b8487033e07540eb81d10f5618a43168d43069e3a84011816100f2206427e8135121a152c41e873302821bd406a84e29c03013c24a8c7b838e4242510c249041212cc26584b5096e15c42ef85e11442422c63d4a218ba228840278e01092a3c0c7b9c4832025380602785d1092a38047e1848308e6424c05f80bb1ee61b546ad8e63849e096c5344e01892e12548444a21894e125c24a8d791cc6397470a85150906171c2e2846f037e1abc700899d02d2081c51050a980460172853c38502b1210e4798842855313f40cc859c849309241544a238d921b02154c2a9096a174424b84951446128c2558dd30f4a429628a85c494470aa428a82a9096a12dc2e88497092a171c2e287a51446129c6bb84832143013c2384a23896a12dc51142498552082425a84b70ba20924850477b805a01aa3b7c76f0ef61bd2851c049090a11ca850c497092a14542e287a51742013c80984831e592e8672184a31ca9092603b84b5096e174424b84950ae2178425785150906171423784710e4a1e943d48249009e01447098ba1069e04e484fc7350a9d1f8e552807a8553082425984cb096a12dc84782a90fc6013c710509d825e426e28080f4a12f1d9484b5099825e140406f803301e9425e13f81730cf23f5403e47e38a021f8a84ad07f119940662188443069d329e188830f003d2a967ea86788fc7125424184710e5211cc25385d10fc637ac72d8fc1154a08fc12380af017602fc6ac8f710d9e093c5344aa5996e174424a812f0aa21cd484180ad0166) (ReplayFast.packedGroup 6 0x49d632e92738cb61bd292fc4a924bd49c6079918701e949be11a8620a4db1b2c3be8692a4d7208c45452698cba196c9035267a01e1bd432e84a0a4cb0b1c13a526390ea234a930c4a50941497e348869524bb1df4369525b8ada0e3c0ad5259897643e284dc0332135495e1438690a4ab14fc117523d897648f2929c5131909494612d896e81fb19648b740f781fa005407b524f8ac2158c896524d9ee6451c854524b8cbe0a1c1375249827208ba923c1bb0165118625286170c32118480785a10d021282922c56b0de9490e254868d24831e0c80784a0a47f06ec8d4509d8066427291ec1af012d48ee2568029018248e6146808aa44f119c2329227094148de1b98258a46b00ac8245233903601fa8f7c02d23dd48c64908064a45f1ddc37a522d8efa1a32915c0c7005a04dc8f752298f42481a913c5670c2e481a912c0c505264032911c299201148863fc87f7243f1d0c3dc521d815e081c059521b880e1d3c3dc52198bfe18ba90bc7d50f1d485624a849d0d21259e12d8966a42702b4025834ea42319643638690a35b12f48d6520f9086124a906c60b0d2145ce127847f00ba45cc22d520b89063f32904c0d50289481e27884ff0de948162ab8144a40715542c15201913a47fe4118078a3fb146408751fb805a121402491ef08ce119403486171f8e14a423a51f9880644b27f9c14d0ad615b47f98272a3ef129430c86950e2211aa8fac4a523e700b42809160a3e3206c03c51ef890a012403351ed8f4a17128f5c751072147a6084810b003d479e0cf889323cb3f6c04b51e3908620ac04b51e18bea167a8efc75b0cf9477641391db912a439a8ecc0c5050a475400b8086a3af006403351d5850a45328e9c31322393fa62628fe8a3a344b474851cf88f247362808464a3970a6404c51c988ca471e38a861ca38b012400f51c38eb619e28e0c52908e146fe28a846ea21f103c88751bda2e611721b3c367064146ee24a8088a37304dc03651b3818a46ca8dbd15700c946d61428086a03b129c80e51b3850a40328d8c189010d46be222822aa35b00dc7f551ab82d201f28d4c175203d469e2f785c6a34b0ac405851a38aaa22a28d0c4c3009e0a64059519f8aae050a8cec03308d5466e27280f4a33319e42488584a32f05d482a5195802e09ba8c9c6070851464638485ff0c39463e3d287f4a31b23d4352518b805a01242428068a3073f642ab918302814626406891ca30f1c6419051859fb2155c0a29183801e20c28c0c5f90d9945fe31387970d45457e216915ea283008c03c5117894600cc88b5135806e025a096c27d1ee50486090812d069d446e2608470a22b0a648675103817e0af426480b0a1f300dc04c50e5893a09ba85ec4c3009e2522849c4a321f1418e261804f0165415606f80f4a08f01ec0008098a02706bc47b90058016025a7e4c64f053e1a9a490c25304aa0d3a48dc4c3009e02b2489c03710323f6c04c490f897e1574823490d861a446a154c4530551242626490929203010c80248ff80e241523ffc0270ffd23f6229911491bf11fc46f48fb899244d247cc4c521c90416390810491ef01d483148ed897e404a22dc45308b5117e229845e88b3114c22c445d88a611721bdc30506f51cb638d872c8a1b1c84286479f8e3a1e7a3cec71d0f39051e03a8146827f01d409f414580ea05120a1c0750285236e3188fc8828301d40a0409b80e6026a18ac30306290c661818318812b01cc04a409d80e6027204bc073012d01e6038807880fb01c403e407f80e201fa46bc175228122e626491029123131485e487d912221f241dc8911075227e484889e901b242440648039212200a442c909117100464428010910722144414847910a211a417c885105d21d648788749187236c46148bb91b622ea42dc8f710b5234648988f881b7244c06d40419236010242ec91b10b9212648d8848914f235c490488191ae22023fec9010ff920c648688308ff724343fd48a5921a23b2451c90d11a11b6e47f86da914323f436d489f91f61b6a249c8a5092521de451849290eb22842494873914e124a418c89f09250cce43b8332901b21d4199480990e60cca06dc83101b501064048040900720340204011900600423fec7fd00211fee3fd8010a2a7114c23f8613004a454a8bec02d08cd409e3929026a0171c9c80550e788fe3ffa3d8c7250f611ee639287b88f671c943d947b78e4a1eda7e3c7271f8d18be393862e8dd31324873448f8dd2123a8bdc0bf11e7013c2618fe691e323c446ac8f311a9099e00e826702b545e60639177809204ac0159175890e019a8b9c895102145c62fa9022a2df1304250500f8ac2403a8b6c48320b106f612a8253037a06e41a750238946408a8b5c4bf208d45a615a834e91eb235c47a51678f321a9a843c4c70aba17ac843516589920af435f48e9899223a28b1c02d094613e48b0c48908c9457e21f9156a2bb1d24139515b80e62044413805b012e04440cf8226a2af01148ab5159818a12ac0c88285011945460609150a2af011c1a751558c1619f28a9c45d11cb239433b5151895606448a7c0290111205e442881680df05ec3ca406d80da004c037514d8cca0acc137514b8eca16127f1c3330db63f8c43950e7809a0b2405741cb83960d3a807c55f0de939ae735816d201d39ae6cc81671cd5))) (q (ReplayFast.packedGroup 6 0x9c9cf541d80ce01a411d92b88d2f00a434b541b8f3216d2a0cc37104b92a96552807ea82f15a40df85c6920300b42428900a82b0a34a09c65f04e5504626490ae9107220c467540f8bf210f41175157825600ac2168439087e49c48ab80dd2461503683584d2a81704c4a04c31b01e548c60639230a80f000404b54058932125c1c2940382b6202600e82728ca30f3c07b41ad8cda16120d5c02508a6155c03a88ad115622bc44a88751fb6204c22d86510ca6025c02d805d09d2139c46881ab035a0d7c11b8808a80305a49ffc02700f109a600980190ac60614250815b04d2023a8ddc029237644129fec6cf12994fee06f9321870a056a34bc4ad26411a3e34784990d2d4fe6123862ea7ef007c6538241069d1d163a2874709414fd6310861d239b00cc24191cc8f3b0fe43ce53f38596071405853f1894612829f7c4ab0322166a896c3fb22590f4e10e83d308954fb602784c3015d4fae39d879ca7d30124238852f00cd4f9e37d890b8232242c39653e58e261d24896833706414f8e1fa8428a7c30fcc21444278df61f14213872ca7bf05241c853dd8966133482885ae91171f241ae872d111610a29edd0e722a6225c24688af09a14f6625b84d1272602629ebc6590d254f563a187b4a1bb155486e536180e606bc2ad9361012d4f4e2ae84c509414f460008078a79f1b1c26486bea79b12d426853cb803a005c07a53c98ba613329e2c2b10cca13245cc91030942006c0dd93c4a78f426473953c5a3d642aa9e1c16f27024e229e0c5df09994e0e2f99382a77f19343aa8692a77b20c44708678a777127483e85c5081a1eca9dcc81326814c8e991901ea76f02fc0e3822ca76b127c34853b382f64ec62b1859aa75f127c2cd44279116109a9d6c5e923d94eae0178197011d4ea627784fb24e94e9e2b493a582fa407a9d1d3a120d64e229d0c023273f05bc03c539da70e133a8f6c4c523d9203e8f2880ea04305d481052738d2e1a443a29272a7371ff440e5399898e071c0565397a3ca22aa9cac5e1034212dc9c684cea72720bc45a5391906222aa9c7c0c5202d4e364558fdb22694e2e0d08096a71317842675387902e22d206dc0db10114e163d285c8a7071df42cc5381a0d601e29bfc4c70b8d4df6835807aa6f7155c43a5379838e440a9bbc7190de94dd60f98a3ea6e70b6404d93719fb6218a9b7c4bb0352026a9b6c01900d54dae2b481e0a6d3129c8f9536789e61bd29b2c89508b54d8e32c86c0a6c320bc454535f8936029480f535d8e2e0c82932c66524c94d6e7ed9324a6b304d407a518da31a21ca8e7c4a7005e473a9abc7550d294d5628080f8a6a712b491c534d81720a149a65351902e01729a7c1d501594d36158808b015e12649a5c01b04dd4d262ff86f4a627159c98953478ace159498b5345a0fe21ca9a1c51908e14d06012845b00b64cfe27290eaa67b078419d810724e14cee283904284bf1b2412f51218aba065c890530782fa4c1a984c50126114ce685c840922094cde2d8850908e14cd614f809aa667121c48048cb9196116a480c4c3009211cc4808470a663012424388eca60300a49804feb897a3faa465c8cb24054cbe3ad85e30b1104ee09d9136a65b181423b532b8a2a18bc23b53298b3e166c38887450de94c9e2ae85150bce11dc35b85c4880f1d3c20387b2a64b067c89a5323880a056a990c0c3263f0a4c045531d8cd2481a98dc0530c5e11ba960c1a90bae4b0298cc56d0ad64c5e30b86190de94c5690192b5105e233a989c66909414c460cf809aa61f23d4416530d834244d2985c4f92613120c2325307894e4c16142808ea60700c4253930181860a14045519ba33623fa97fc5e70b314bf62548690a5f7193c33b40bd808602f297cc11100d53f9e01684a522fa119430b92691fce481a95cc13b25714bde387861ca5eb15747fb52f3897220c28b4c0ad22d202ba978d05300fd0b2616482cb069d13d627a9274a5df1574976c5e70b3544de15f9136a5d707540eb834ea2d310248b452e989ca480e2eb92029fcf15b425040bd817a3f9a973c18125cb037c0ad52e39022206c8a0451d8a3a138a96dc5d70aaa4b6a970c81d25bf225c87352dd829203d296dc4b90b614b6606a90eaa5af068c96ac55b02814b4e2f98598a5a3090c23b52cf809601341a741cb839e072a45dc4c31fed228645d88a0a59b49d425052cb8066473625291cc907b155c0d08141107a07f2964c5570342478c0a052c7a1fa3fa2962c135258704941a7451f8ac6037c0ad8795080a4a947fb925b046a12fc37a81e109ea147c27152c1a56a4afe0fe92bd90a620aa82ac13320a940a60159028a577060482a52b982460d3a95bc053069d4ad625d81a9012d4ace06f92b180564ab627e92aca55f00ac956c13301e94aae28884e2a553025c7ee8078a54f0e3c0ae52a589521e0c28385a0a54719647f452a1806e016a94fc0270c264a768298078a53719947f4529988060b3294bc5d50b014a3e256928ea52b02dc80b5293805e023a948c26f002e023a947c28d011d4a3625680c505260232945c29f25054a2611a8608a50f0dac12c5285855a09ba941c4bb035e026a38cc0f30e3203d2940c749072149fe0e384c7215d49f605d8043129313244a4527b89fa03da93cc5f70b3d2e662648b98a4ef01ec829d05308b9) (q (ReplayFast.packedGroup 6 0x5fc9fd5577809e007aabac5190c5a0d3aab9c17d202955c68d6829f2add52367ed948ca93f12eca4f556fa6e20b62ab6d0fd27a555ae0cd84ab005e55a6144808eaacf3f6c455956589021342ab1c5e109a548261bc9208aa5f1074a9755618eda1bd2aafc4c3009e246c238819f0a1216c2aaec7e9045d44862559120aab712cc26988ad103620fc03c800525ad556633286c2aaaf0b1c367551f809e22cca8f88f509221a8aaaac4bf237d1a9e3538098aaa71454a6751b9818e46e2aa8c38b04d9553e2848476aa9b0af405c93ecaa9712641395549a2221612a65d0f9046e00dc04b802300b603fc1fb94caaa8f0af49f65391a7221332872c28521c9069601e81a5012d203e407805aaa8b00dc01184d1115a22ac457881b1fb6204c8a0809700b6057c0cf811104511a9e41688f50d4d550e00d824308e55506024847291b323644178096aa7f09b400e815aaa7b54141c280df093e056aa9dc4812a7312dc01b84d1270e0172a9bc4812a6b13449c390a8aa67155c0d08142aa630a7c803807caa5f1d7c1de4ce38872338aa96c4ab030a453aa95c0e30372055aa94c289031e021aa93c17121f5430626290c0aa4b062c21e83eaaa4705a40a055219ff601f2a8fc4c3116622ac47a88a30b6a16bc0cf8509016611dc14c86270d51082e10d820b123554760598213015d546e0e38515016611dc2e482992a33189ca8bc7970d5154562e995138966134a104c4d104121352a88c43d08721b4aa87c4b509663e6a9dac497276954360168468aa171d943278aa4834f069c89a55098992013c3148472aa0f12d42695505870a09c248ec91d0f3d4d3623d944d2909439605c82b1269a022c009801721ca02ba9a6c2b1092a12648ca934caa0712b414a808caa03106c16f54ff8aae05940a054fd8052129c8b054fb82e2175ca7cc555229553de012847d08b54ce68829339283953d6013845aa66f15544518fdb0bae4ad40d48035266d53ce254849f0cfe1682a78c7550ce953be13e807aa9db09f470054eba016118aa74c16f23ff16148ff88cea9cf15a428d94e581ce138aa71c0b729c3071c48d54df890623b2a6ed05700f1536e3bf868ea86350c403e53838aba0c962549382823f0d5408c4117823e0c9408b435786ae1cb2a6cc02327394ade02892b6a9af03dc386c70d06d20c82a6ac4a708c94ec60c293b0a9a7404c40c54d183a20572a67c55d097e1712a66c47d006e12dc40c881d1fb6204c04c809700ba526c07f83f7046e532e1af8fdea993059c80954c7806211aa9cec037096e4e7402d54c582661542a61c01d002e03e2a60c4d709d552fe267827726f952f642988b1099d52ee40d94b9915a1352a5bc3ff03ba0cec22554b5806e12dc89a8825293552ce0b093fea963013c2618470a95f0db422554ad88fa133aa55c19f1f9d52a625b94a2a94f158c2fa93eea94b057c07b54a388f61342a50c4b7099d527e0d79134a93b066407b4aa98df61cb2544c5bd150b10343db4a839c36184c71149fb8956066c04749f7875e0ed41d18aa887570eac1cc89f7072a27ea1ccc3ab07320e7c54249f9806e203c02e41df86160c440ef43ab93f22a0c1d58a88a93711f4012805aa933009c03d5497896e0262a4ac47b09022ccaa49cb8f006e2c9a040c12f01010b160128c1285830b04162834ea923064ca47c7810b39523645584d0a91722ac26950139fb23f6c25d9012a913206ca43c8ad09a15216309948388f61172a3fc6c527ad02060c68080a8e7182c9e2c47b21ed48ce9418fd7104e0014919529d8e521c8c2a550f7804e4a723ecc30f046a403a040c5610ac6126c04082c728fe520c9e290f70efa51a48f594730fb1520e3c09450a90318a423b547f893e126ca3ec7270e4a1b0aa3dc27f1e0d51e6788947784f23c7aa3ac53d0ff151ce3bc87150b39025601b8094a88f102420290aa8b1f13ec80740818aba158c2c7849f09fa16743be87810ef247aca23947303c60d0c1a6810b0212403c3ec82350566007c139854b0fca02041175473869210243ec5471896e026aa37c4b709a1513683884d0a8975134a25546d849e3482a35c27d04f6369aa34c49f092e1b143465467804e416c22d5465893e126ca31c7270e4a1af2a30c03700b9517e24f8497011e517600b8272a8b7059c03e545980a211caa2bc48128ab00dc9ec5173804a45ca3ffc4530ffd4f6e23e93da8b1f163ca2854538c26304aa28c4fd0b39513e23d861315b13f5e9418fd711ed1f668558e91061e403a2c7c229093e126c2c787e50fb21fa435e846d0a955136a268a7d0c822bfaa26c6430c7a29e2a25ca6915b218fc5705449802a004c087408181020a5a236c46d0aa1511e39485630aba04340f191eb067e1024748900ea78b15842b1849709360b1c9e290f723d6433c85580171f4143de114912d21ed51162729440a887193c25a8830a3cb00dc8f28818a883135433b84790c1611a2511c7a5144550fe0bc9404a87b067c28485b6a877067c2e35439809e23b2a1bc18b087a08a2a1ad005028150ce0b48557028150c67fd8582a85f125c2f69428a85b15542598874a85741ac9ff54298a2a47b2a13c52708e1509640e881b112e22b422d84cf09ca508e2e8859c8b4712dc89a459d8b3a125c2d1542182c209f403e540790363f6ca038078a83f) (ReplayFast.packedGroup 6 0x206c7ec9013115a04fc0498b3b194612a4646962b2c521744269562b905213f46515629a7fe2064809882919460c241828fd9028a154c8764b3b9052588c9988b3aac4b5894b13c16102ce2f62b12c82906120c149ff88191fb2404c09f81a117da2fc4b11c4bf25e9588613b860b0d29587e3c495eaac3b197c3c48694ac3712dc9a6560d88f6117483893cc966b12a43c48ab78cbe1a4a414cb3511263f64b068ba710522cd444e8823283e225c4578ab7186a2c2c5f2961988f64f32b09c5550b6155ee34f85b498c70e144048154969f15542e9869f2a2a2cfe82885b4966b3064414813320ae20a4015802708f6116ca3784e5115a206c9ff815f01ea037c5d34b0b8092121c814802b01be007c11c961890532adc61a84bd10522cd4585941f1657206c58fc8ad2ac520a682b8ab7186a12f4013845300e60c2418380372c361ff49cd8bb51052057c0b980df012e55ec6314b0bac262cac82b8ab7186a12f459a8b1b163e40840ba812f167e174c2aa8b0b165e05cc9ff881f10363fe445685830b0a133c272875f08f2535c5a785f90aa12c2e58581b981be3fb421c817527f60e14141849f27d609cc1f082710372006c00b831b27ed584e55b8c3508a6009c592807306120c1c01b91ad0ffa20a2595cc432c362caab08c5d5283558360b4960ca81304d4a0455ed84f257b2afdc27722992ade82b8ba7183257ecb089613009211ec55b93ff103622b4ad493c911da2fc255bc0df00560c04182815f02e605bc5ec940b026640a4260847111da03d4239851917e2148c7e985d307062adab09d5fb183212dc013960f09ca11eca26d44d08b557ee60c961b20ae584cafd8b1aac3712dc013845300e60c2418380370ff64e6c44988ab2c35584e60c84b7004e114c0398309060e584c3fd939b112622ac0b78b1f2c3753dc2bd94acac27306425b9611006a00dc58f84c1283e23b440c9337167d57ee60c845300e64084b09817327364ffc01b881b167e22b4afd56139832009cb09902108a601cc18483070ff6586c4558b2f18d211f49e4561b82ea037c25b845300e60c2418387fd1052025cabdc19f2af5586601580df246a04ac0ba80c700d603ccb0ac36504b1415e0b4940120ae5832b08d611090e585282ac02b20a9585e1599504ac2b11e4013845300e60c2418396130ff6224c45594f50af6528460c5613806e2c92b08c47908a601cc243939b27fe00dc40c881b166a3f6445684b727924e24b068b3f163e408458d560f805604ac8cb560d86120c14902539b86120c1c013939b27fd21be43786bcac17037caa1801eac1317fc7e3560781be55eab02c2992a09580e2f5859aaa57156c0a3523181be056c80f8405005604aca959230ac03121c81455ff8bbe134aafec3cf0e1957ee23d93c8abf3062c1f555f788a623faafac18d0b39004625b845300e60c24183803708fa00942688011116957ce2f085828b9b00c42e650b1830242c2af6c305060605b4af655f18a521deaaf7c561262d57b620d83b8a5ff157497f55eb8ac6061c2d055e9a0e213327f6c1791fd9579e1418381055e09b2af2c65f070209c2af1c0491071578695c806aab1f04ccac755dfaac641acac55049808602ec82455dd897e1282aedc029050a030c04355d982ae126c056518d89724632aebcfdd293d456e01b915a8b17162c25053c989664f2297ec65f25f9421e28a9086ab5f12ccad755d5806e4ad2ae9c5550b09574613e88fcab9f11fcae6c24f26a2439aae5c4ab032e00bc06f8563223a03d42d083678e260d9aae4c17d01be4d029abc5850c9a4d5aae3c0b911d157160be9090ab8712044ce51bf897e14548df917f0b91570602794dea63b1284884931cab7f148c23850218ad24082aded317222d56ee2b1817b22e156e62aa8586ab6f02fca7055b58cbe09baad9c4bb266d45860169160a617128c985538d896e4e349c453b189564ec2ad8c271016647ae0a991eaab5f176c26755ad806213e4a6a48d9835212ec2eb855511b156ae28a8548ab5312dc9c455a78976025a9a8d35111394bce2aa92f2a9f3174ca2188c729f14fae06f8154a7c31884252861c9b8f1edc438840107cd1da639f87689af735ec6e34aa986c22aa28f2c10d03c5047607f835b023a4f8248cc103023122261b1886d8e260c8237ec1932b410d5e37e835690d724649f5480788161eda3cfc4b70e7747948a044298e760fd4435886d100e246444489170f3e10a42eb87688d4f12f4353488ba7264a0a37cc6f9111556963b787f2aa47155ca91905700f9568e30584e508bd56863c0859ea5c7008c01b92e300b9567e01e803f101955e61ff844a82030404abc559d87ba1682acdc07f077e21fe43f881eaaf303fcabc848b012d5666365877f0d2543663c48692811306ec0bb90d90112006424a80aca83b1024a0e504f8056413a432c2df10ca01f2acbc24705995656384873691e31aa447885ae91b323642d85593847e0962ac8c3d70899563e015936d25594dc604d937105b5563620e875f0fa1562e0b7807cab130b641ac82da9efb3df413c8dd0ab0f0a244fd558584f205cc03e5583910a21eaa9bc4b7006e093ca9b53218ac64c82ab0c7792ac1560623b852508e555fe3c386f4a14f158c0c390a6aafb0d3c89b838104d955ee1c28154aaf3035c07f8140a7f7)))) (q (q (ReplayFast.packedGroup 6 0x2f645d796272c6601e49cd81a31032206c01a8c691fb222b4a89490d8ac60dc462f84a9004e037c0c0815b2122303413c807b1042206c44088ad2bda2c345f884b309a61744261890c98bf0c24182802708a601c461e8bd302da01e49cd8819103600d47ec88ad1786314462f8bad2a270514245964309a1317e5e9802700f2206c4568bc318a231660e890b09787176ca894041991a0dc40208bc318863c646438bed20ae1d545da9639247d2f0e0208c8d036e0dc40138c591842415c62f8baf04f22fb403d875f10362f2445686c52a462f0a62fd23f092e127c34a875517da303262cc027187a312cb2481732042566c03c484b90362eea020cc8d06e2212c0208c431e322f94a0f887f2bd901061b88c8d1096415c0db80930082316462f8821110259445d795ed1745594664681b718be206c456951508a6207c429837118b21d5432f8695092e59440af96530af211ec47f565388f61352b28c0df2122055c5f88c69033e1784a934c5f804e01ec03c941f076e2f6262ccc3d17a61d7ca0f8c5f10361b144568c592c3b12d4ab14c8dac3a3232b23c45b20e341c426a4c8dac8e3232b27c1790376318e32f8c62ac9b00740aa5647ac8e592e6109057174d59265d690571895591e0c596458376581a646cc8d2c3b12a4b0e55e58cbe1a52646d5e5190e2f9482b941f02de2ed440f817f1ff2424464685d70aaa16143aa93fb2c73125c24f8694abcb114c0388c2120ae57945d19639283e4e6c40d8035115a54548408bbf2c8711e447655e5860a05fc32f83852a0a4fac051894502de2f2aacdc81b18a22eee4569514836f0dc404993b50d1e1d540db92fd1776212c0208c4317da3c625ddcbbb20ae31945f6923f175d2fb61828303004e2fb2632d23f175901061828303004e212c0208bd317b22fb613c81732b352eee1828303004e3194625827900f6208444083bf02ce48fc5dd484b804e31946258bed064709e4af6887f00f506de34781b7276a0c8c82b923f174d0c8eaf2868e836f1dfc3c48755036e326c6438be520ae507c0b78bb5103e05fc7fc909121ba32320dbc755012657945e58041a83e05bc2f08041103e11f49d18ff909161612020d05706560c8c194832708a601c4a0f816f0bc2207c9cd88531ff216142aa88030082212c41981b7023607f2af2c78918410dc61b895e4ac83503403c563f8a261bd2b1dc4c7038e02c2b19c309060a009c0b094dd027d58be26380b2ac57037c0ae53cf8dba1bac3105213a106484a085c2bd099219649e788e90d820be417d80b1021610341b58fd2aa1713bc2d04cb58e5204341a74ca38efe4f521b8c8f306e21b1c32f82b104de006c01380bf179632d4b15950b2c5e01e440d88ad194558be0af963f02da590265ac309060a009c0b080791032206c7ec88ad027e4b5c0cf80b3098e32d4b0c8c8c86e3197c158826f046658bc1b8962585f20bec1b5825c86e302fc5e596250cbe0ac41378235003609c4181845506e20bdcb1d86210dba1c3c38b8693092a12a4b19563b86061a44347849509521d24444963286e3589432f82b104de08cc11a801700360074138962f08aa09741b283712c76188438a80f8ac770c0c348868f092a12a43a49633816658fc9ef8a0cac4b197c158826f003658ccb1280aeac6702fc5e580bf0562197ca8282712c5e58cc305963aac670c0c348868f095258e4b1956419fee4d7c5d7563f82da05bc632563d88fa4e8ab1dcc19164a2f2c5d3847d02c243dab1cc16f02c22eeab1bc44105ed58d632f926f04e558ce1e883cf141958c62548789032641d28b3c4b922cd589624a9624ac5f579405ec4c3017958b60b990f6ac570ac4a828ba6ac53117483893c8ac4b197c158869304e20f2417d55e581262e32ad8c7550d1d548eb0c8bb4969f12345a7550b893656c2214c7bf08514d8613f950a884f12ec9b0435d86ba109a964c16525913fce24f8ff2907b059441e518580ea46128c1c0752305371e4838dc6a08f12dc823411d83da04724fbc1692a4509a62558268873327dc1cc53e786c24f9a9f4c48727d154ce25a93c0a65712fc9955327897e4c9a84bc071212d53560b29532a8b709fca2d547b84fa51eaa05c02b2815531e13e9476810317dc04043d386c60f4a9e7c2bd279d524614595e4811302dc0445481898252029f9c5f7292146ee05a91baa7cb0f3c9f253ab89924fca955c56525554c26019930891cb239422e4647898e191a956c4ab275522261ea8888a51300c4a6a5231894e531a86cc667251120a624e869280c3009c2298309060e1fec9cd889302be018422f4093804e20a4049828b0cbe1e2425486950c16306425b90c988f62cee28f84d0965f12a486c4301818e10e417f409390520c046068093004e2cec03d881b115a2cbc651cc352c32306259dc27918090c061808b2500223062597c4a90cb22e9c420c56322dd147e838845c860320a4049809106022e9c58780df0a3d20a64148c208a3f012401581810ac6007c918851e8ffb06049594493820e0782049c829004e114c0398309060a0c1c049815f02ce319459d8c69097606bc2ad81471082210c3fe881f1056124c01b864d165e00ac03d928304ee0a64137801d25592cee414809302ce3194254815f21925892049d6251052114c0398309060a4e6c9ff80371032) (q (ReplayFast.packedGroup 6 0x9ec3b296918c9e19e2b47c27b0eca46660b89198ad1b12ac0cb85a0a64f4c9c9e952e582fa4b92b45cdb1062a3314b4596851b655a2e18a968981a642f2b43c02526995a160129683896a4d32b40c51508ee093c31388deacff476c456567d912a53dab3dc49f27f5556626487250e4e0b1caac50ad803a0354856526380ea156c9319626acf3155ca2156778c2626c2a7cc55529f159d6188830b01f159ce2f08f68ace31b3c4d8566f800a53fab36c16503f959963d29664acd71344720ce4105b159a60ca8086accf20fca7f56658bda1fda091c02b0246037407a5663808639b2b30c13106365272b2fc17f02b54be63cb87f0a25309ec894410f82460374087414f8212053a81cc1a32cb92abe12592f8862b010c18a80b50052329c9994315862a36c21abc1cb21610c566d2845508a2010c99c8d910986121c8148473047e09641b9836b06ca184c1a88adb157a2abc20d8423062a40e41ab51a1833e4682b2ec16321f5596e0eb96598596418a99cd3391e07130c781513d84f644f28a2c4c703a245140ae565782ca0de48cf50ada15a051ab2ac5572ca9572e14c93eca6734ce423d8b6f009e00bc65353bd8c9e4ef2948c4ab03360a24948559da23a05f42558563255a5674ae5565582ca160aaf2d5e50be61db43bc90432761594627e95caac9f108c2ee81feac9700ac09980df02fe03d2b24c1870be6523ab19c0750aae558cb16d4431155460eab19183115558ae2b185a0ac4f068c2ad85b0a1ab0a241c28183280a517c86a808eabdb037c0be80f482b306142b18158abcb12ac0c285f30b1d1b5e03a86d6ab7f15a4b15559b870a0f9aa91c1870b394ce6261847b2672544e23f8d1aa67311ec23c93391b55520e0cf9062829f10140a781dca673010c05a802926712a4e54b85231525509621182dea78b05c42eb94fb106e43ea420c4ab10811e1e2c7859b0f0e403a9cdc58f0ef2403a2c7c59f0b1e16729bec16d03fd4b9e2b192e6a69f178c933c41f03fd49760b681731dd9495eb15819ca47f009c0b491f91ff73fec03f404b80964d3a8fcc55702d216128b4c43907d5432624b849f0d25415e05f804f123607048b44f038e4e1ca40278476991b06ec0ac4c87990e059c0b98eb0990f3a540b48f8298d312a434794f30d29319676f81731df5317e2ab855519f530f625a84b31f7130962e985df1ab5042e05f82bd2c764eac32c84c90d8e1b0408582fb0dde11143da4c0185221e243474bed804e2f2e9be84d09793344c2ef8d0a977f197c92b4bb58b7a170c2a54b8d8096075428b80dd024a043a592c5d30bbe3c0a58dc72708ed2c361488b2e922312a4933487f82de480a414c4a90d1a127c2cc4803892a20a23b3c4b509991b6636584c7057a1964871451f8a3e56ba36bc55b10610efe23c9438877711fc6a343b98aae1554752432b8ab6068c0a143278cbe0ac413843038b0a16242458457099d06de32f82b12a0906d6185830d07d10516188830d02b504fe76181691cc9024e2ed85e51f7501060498b8d10fe2f2460c804104ee009c03d882111022c9409f8c0d0efa1d5418283032bda2c341dd841d11ae300209fc04104ee009c03d830910323f644108881164a12a42b8809306561b6419386d7060a0c0c33581b703ca2c6c60683bf077210743b389111092200c5d38145027e156c0da480382f6200a58dc1b7004e114c03883070612010413b807b10321fec01a8b250952057c83a8c0d02ce200c5df84b3284a11e45d1847d16352c965e4804104ee0c14181802700f620844408bcb10fe2c946438f1920ae2fb40b98bb50ebe0ee409781bb02ea326c2078c218bf208a2592d64b0082308413b802700f6206c4568bf1164a11f49e4902118492fc60dd90af093648fa5e5cbc910fe06de0208277004e01ec4108881036d2f26602828700812ebe0cf87970b6921fe14580409007158c8f04041812601045c643718ac64fea194c07f10fe0ee20dbcc0d2bda2f2a030c29905b9010660c81b700c2010430583710652182c61e8803189611ecb1641b7836e3062191c56d248906de03080410c16009c0db84a90f12064c83a832321912eb60218ba3817648d2191c4b3184906de030964f2c9501860208371004e0184191860b06e206dc194c47b004e117444e882300f609e460641b78c1630f45e9816d278901860db80411832182c0138061065211ec013807902be182c3c484a908ba225c45784d50ba2167c2ae8ba702c213442598bf080c3182c3c484a9004e01c40c385632bd601842cf84e5006a174422f8897115e135423c865f214e541405495be836f010460c860b004e06dc194c81d112e520a0dbcc21283e2f2a020c371191a010419488030952009c0db8c0d04f201ec41088812bca2c3613c830506061d543be83bf0776059c20e8bc88fb315843ec891584e647e413741b786e201040db85630952197c7fb869509924972401c309060a009c61e8803175a059c03c88191fb205142ad8c51121b131c97a4803827a158c6324329808232341b8802706520c8e6218f1906462f92194c57106e2024c19583090db20ca436b8305060e0c0c335802708a601c462f890d161a09e403d88211032206c4408fd90ff622b4af68ba32c4e05141dc83bf091610743b384d1122a11f44014b0d86120c14013845300e2) (ReplayFast.packedGroup 6 0x431286dcfa11e613dde0258f349eab131c0e380b29ea3224c8734c5b9b56012e23d804a8c97193c352404b80c2192cb40802f0095070627294f68097443c0e09683016e114c0448fa1009654a47868c5b279222acb3c8e7098b715542e98e8d1eaa1d940b585851ff222c49e4404b9f42022488781c12d0602dc22995292936316c25a864f23b654cc26685d100963a247a896790eca238433c82772361012e05b84c7038e4e64025963b2ce201341618c0727fa3c5262dcc5b18ba3dc47aa84c7038e17bc9cc804b2c761d9402691370272436c3688f770f22177c579549b9f423c328edc0b708a622acb3c8e89038e17bc87a510f805e0704b4180252d2e443c9e694e31e89443ea4d80b72a52022488791daa9375a14b55510f915e204c4598867016e071c2f793992c7659dc01a829904ee526c88782daad573e8479f569f8a1257660cf9612838300bc0e04f858026005405b81bb02ee57620e0d683004a02dc7c284b309a222b445588af112a228c40994f709ca5aac2e984e71e06246c9f6819f038a0704b0986cf2d5e5a7c65356af857e079489b812106a224f408181192d5b22f428653fd8242436a7c2d6832d5602dca94808929c63ad47c2816b03124ff2b55cfa11e795aa680c822ea1b717e486d569f803200d402d8111031203d2b40c0612d02192ab45c61308a226c2b40d6832d3e5a2cb4084b50966538c6ac56a5896a3562b4fcd212d1700a42439048ad0702dc85e5681805e02dc0448fa12a525a048d85677816e022c24a95290112071c2f79399003659dab40c45304ee34746918cf11a2e01d42ab9682acef022c24b84990b9609cc3a78914ace31ca439285c8acdb1ba49d584c906160d8c90956078c26573613d87650cf9476e73d84531e8a193cb3c88e1227a3c7263dc0b71291288645693c88c9711ec3258da49217177c26a48dd831a03d2465c1c70ec30b1c831464b919600946d8864b006a5732325c061119628846d880252c0e12c425a84b30c9637ac28a969e8c9712cc24681e523b6204445688dd09aa31ec2ef802521ce184c127889b0c96017402f907f06c200e433a87611215599e402811898f731ec6f0560791965a1c6d854238eca05ac2c25087898617bca8d4a21919601846d89687210e288299ccfd1219d31ee2638c7a9197232c66252d982f2581a8e9c4770d761722037c1bb00dd28862598dae919736c4309845508a2018405d927d2ce12326391854e862b114436a967683f721b407b4061a6720c5403096811e1607ec7604815833e42c20fdcd1b2d16009479a8f3314423c6413d841b03f63cc4a7d81710eca4f1446688cb034622042728e7723a60f020fdcf19083600bc27e81972ca239dc0fd8811102a20fc42988c894433ccc60f8c1b004a55ac79885d725b2204440a889510a6116c27290d5144239dc08881a32cd94b662eb8c1f1836009486a8e7703460594b3388cb0222139451048c98346058c96c92d6908b175ca7d8171119107ee20d81a30ab6058c0fd811101ee03d418980d5028221147ec8881109e0f0487d8755284507ee0d1805b03f6002c428883f25ad599e0b2805b03fa002cb338850a5b34b640fd568b9d825a2cae28e76ad17346c79a91211e620594873889b10ce5a2c78c90b384f642cab45c455032a096c2288613049e27c2285c4e909ce142ab41c76527795a060308daaa85310043db52ab89e64aaa441c8830781018618a93392d160184a1496812d4a5a0ab53d0d51d195a9625a8d151dae5a947b685e123b652e2b52c4b5096644847b85683a8520184b438d14ad030184a1496812d065a1c2598f0ead4322b48405683ad0250a40308ebb009e0094b52861308ba225c45790811e1955b63bc956cad03018468a542980c23c429a0c62d08ed0186229942900c25a04b418ec32d4e3b2432793cd115a22ac45788952cf2204c732817d01be00bc84893412d423b12b53c4c9004a115412d84510c26093c9a688df14f212cc3138665058e1b5476287a50d855a0ea14968100c20094b5396831d915a9e2558025009e4c9c762969789664d32b40c0611d8d59fe06f81dca5570384955557d832e166a030d4292d2e018402784c32cfe56bc84096811e75018603090811e7928860178289032a023c07b80f514420c6c00e80dd2af901860128f3d0bc2093c45788131166219c02f805d00165a9c0cf81ed00c15a9e45a8855115a20fca9394ff1e3e435473e4baf89920b1c45c8baf01655a8e89b826ead2f50a4b4b92ad04ee4f6a846d2ad2d1a09dc8465697a8525a8c45688b5112a2154a7b84e5255a56741448e7d1e3e5a5c8908f42ad47013cad793cd09565a8ab52c4ab264d5a8e7a493271e855a8600492f2aa0309eca80569f8c26093c154c4770c4e0aa2b4ec5092c4d01860309062a1d705f406f90eaad3707cc4f945118a2247b29cdc4fd0be64e6c2cd56978bb640e2a14d4291a0559e603a9678a957174c686542988a63484a1488ad219a41a4b4b8d1d0bc25a3c68b94ab1a4612d4b199699a1aa33c2a55c83f058e199414490d504de09c4a558cf0ad2f50a445a8855255a448427e8d1f2b3a176c67881a32cba0a2468b5429ab5e4f3426a90811a3e348c2e885e51a3a1574a148d24ad2b013cb4a54ab82ca0de400d94ab233d228626b88a129815a5628a8476ad27))) (q (q (ReplayFast.packedGroup 6 0x5b4618d834ea2d3009c33584551506117444b88af0ffe09dc9e68e25229a45a400e801711ba387ab16d62d27995b3e2fa8caead9b1744a5056cb896e51bc9c9809a83f704bc0c684fd03f65142b64c75d137134de2aa8d36ad8f4fec67856c59ee6451c95056c185320bd293bc60b24ed5afe0c5822e81d745e407555138e461c943fb5475896e2f2a075d4752d82544c30996bf0d92346c013845d113a208c44d907f112601c422980371ee643dc13b827f1e6e03ac32784bd1e6220c42bb8674ad7f346c013861308ba227440b882311263f6c22280371ee6017413b824b00b60bdc2f8829924b23cca0dfc1bf02f20e14874557589821fe43fa87350f4e4adc238957508e55ad6b5f822e80b7184c013845d113a205c4498fdb006e016c94f805d0222057c12582292d6a0bdab61d2b711d95b06a3a8e1cad7f041c11556bd8c9e454aa3ac0272c3651d2b58c0272c3551d6335802708aa11ec541845d112e22bcb58866b08aa2a0c228847b088a1b24b5e85f70ffe09fc70c8ad927e61e04a3a56bd8cd61154541847b0ffe387c13b827f22d23862b5dc4e527e55ae6305867aad6f0c8c0ae536189ca513252cc12b14b1479e0b99360a33740846f9516983162e445c78453229a0acc332801d002e08cc1389617070237cc0908169233503ae2fb84451e323cdc0c9878127e645a425e84e501d6116c8f38228a6cb13949b256b5833e0a6404a56b3833e08a2b58d3cd1c4944368b786c127a6158488656af826a140c2a856ab82de44bab41c1610346593a897c75b225d5a0638e871f0d4559fe2b181870b3d58ae0c0962aa24f09d47489126acef41ac8a0566d896a2f2aae9c5eb2be9548e2eb95d2a9c71e04a91548f83021672a41c1990b39401e1b88e7c9ffb0b1ca41476182ce058476e43578332523a025c3571e16012c013900729de208483f87610c9e09f47fe4761a00e012c01394ef103a225c1ab876129c6439c01394ef103a225c13e8f030986013c59b8d4b025e0b1c831951d243a184c47e845f08f21394239855101ee18b41b49082a9c70d5c02580271e6a09f4a77882120fe538cb22c64f1ff9538e025802706ae1d8403b80d31e6a53bc40e889721ce538aa99c0dd2cfd538e02789491a9551462fa9450a9bb04bc2fa818d0b3a08a45d1c88901ed237609784fd11b9239606989488ec30d5c80394dd00961d8402188e508f22e8a472c61304fa009c472864f1e6d537693e8760a9374bec475882329dd072e0e590628ec3012c1ab8761004e3cd413e94ef104241fc30992fb1e6d4ff60b094dd23a51d8609987610096009c80394ef103a225c309845f09ca121c261804308e618b4238851926623c0c03b949b03ba0b1c9fe8017061e01ac0e583652985526e19b825900d6005ca2353fd8cca42ac9fe826ea893108c10153fd870a0a5a9c2c5ed2709156632b855910614ace31f8a2aa3b7158c0ae51d382c24b5a887c5172891401e79a835788f60d5a7d0c70f0c453d4e80394ee8c9712d43254cb3826613f42a8435780960d5c7a98f111f4232cc88784b51e25443e0258357218a3c42659c0270992439c9a68897096622bc26a85d119663c3a7d0cfa106ae345285ec4b521893d4e0258fa106ae01dc0698f53217a246c88784b509663b5c7b881d11d1a46c60b0929ea21f012c7d0835700ee034c8628f53a17a3b546978f75096a4e8c7b5802709a222b440d807902da05847a983711d15421e35d94ce86af012cae883569967013c8d84caf832616721abc04b1f420d5c6578cb31e9212d402793cd116623d48438f43115a2254a7a84e5004e206c03c815f28f21b3c12d946d221e3cf4a0096451cf9443e2fa93f314e617647a54caf809e34841278caf04ee51e4163866520c63d54a828271033e3d0c73e83790966156c2689535115a002c41f81469967013c013910f17da0a6425a84b31eaa3f02657c02700f62fb440e84b31026013c0f2824f22764024854805f07e20d6c14c803900763d546598caf1fbd46c60e3851523a63d521abc04b1f42009c03b80d31e064fb414c90bd221e009ca3c8d21185e3d2476382bf096a4f349d188ad1e7a206c44a807929ea05842728e7d06ae0c6c09a949ca21f01ec40d88ad279a40246ae4fa19f4202ec24393ed058e1b3c4ce4fa18096443c01393311f424cc401386131e1e147c75d4fa19daa3dbc7d093812b5d443e02595d1221d46362598fc0a21f012c9988f4309661344456881b1d8e009c03c941f02be058479e92b31cf94316013934c9f43057c0b0816f1d164acc7b54f778bca135262dc30d061e42aa030c07b20d6528a025c06118b602240258e77218a01847d08c5b00963ddc23c80b708a6013c26194e308e64fb431382991e6e193c79990db80ea156c8c650c580c25a0c62d50af863603da7c2c4c3215d02267c280888daf12e436b48f98bd6157447c4fa180c2316c05b891b00c2012c7d081bb1ced3e8662d802f00c23ddc62d804b1f424314798855700ea071c05b84530312021c13b95291e321d947998f3709724ef2862cf7700c2316c02582c7221e009486d8557016e1ba426481c5015e00648d891db210604840c480f501e61394b36831b218a116a8edc7270e4a1b0c24c9016a3630c2c097818901e5443e16384c9220a346a862c22f1e3222642e8816b0eca) (ReplayFast.packedGroup 6 0x116c0af8c68aef305840b78ea2a5df12a497755ebabd614dcabf57778be61df43fa5775821a11da054c49b01520572bb9c8a32c255dc645988f50d455dbe27e8324aedb041c0ee567f8c421c5c38a94c2aaff1e24b3f47758eea55fa049c5e101255dae2f18fa2aed30a0c137574fa81a01ea706d74f1c1a05b471b4cef99de05bc0b08cf8aecf2b8456f863914d143b625490ecac03062c3c494509f030124b004e939d26059c0b98eae9d273a4c0b48f808ec31d84749816d1cdd5d96b0c8d5caeb3107c1de5551a6d6056a1edc3db01f1401eb6390071c463cd4013947489c713bc2715157855e5542802c1a1200a53fa76ecedd02da05cc77c4edd9dba05bc7c05007aeca455c80396c7004e3b1c78f816d00f2206c456946f1e695c6e27e8356a00f5b1cbb29157004e114c763900700f223fc40d84e5115a3cd4b8194a11e7a17442f283571e95401eb6391571d8e05bc0b090071e79455ebb2975922ae5b1c0138f1f1e6a05ccbb35157ad8e455c0c68f3ca2af5c6cb6380c7186630bc79e915714bd5c6eb638f1f1a4230c461681e5004e5c6c0b98079299a3cd2b8dd6c7004e3cd4b8d976780f25c1640d9704ae375b1c6908f1f1e7a3cd401b8167096e5c6abacd1792eca5b1c69083932d8e0b3c79a975910ae0a02baccc31185a00dc01384b709a254e445588af04a23f6c40980972eb203fc9505765ad8e388a1e3c3c702b95cdea1f97370d2108c611887faaec7117422d8c698c16139463453f7a7ee09141a757618532092cbab553f870a54fabafc19f214d5cde32f9736aebb05a480947378092121c03587370aa145768ae8914aeb70a44b87573d86be00dc87c8097046e5cf2bacc03721f2025c11b83f710155d5e17b822305f130966128d4f0bb23552baac01d002e530c10b80faaea70a1c34957518c165c82b01c55d031a580aba7c16f02e6381a7fdc02702e63fecba6c75f21b95d2e9e48ce6ab5717bcad55749834637eaba3c70d0aa15d1614382fea9b70a44a6d5743893e1682ba0c4b51cb55cfe7b9802723625332b9ec0ff07ee3f7ab9dc23304e95ce63af8588ae3739f479a90b12e3651bab9bc3850d261e14b1a573582c23abab99c0df02ea03cab98c60b177d5cbe77c81691cdd5cb611a810726ed5cae0d094feae530abca4855b18ad24fea838d07108b90c0ead88302ae4f17946aa40eb83d607d407557258ed61bd2b91c11910662174153572189522efab8fc78909521a52b8ed3c91c415c6e0cf939699df33bc68557199fb643e2b8bd2ab0de95c563cc8a80ae273a040b48f40ae23197c07b93e5279609caa0dc4bd0ab606bca0d570f8f1231a2b86d25b0f6a432ab85c40503c15c1e15b9706ae1305fc80f56c7ad8e23f2b7cc4c703a202b2b63d18f017a5b1a801c66520055b1eb7c929f02c2009c309845d113a208ca0f8897115e5b1ca3796faadf3016cb7c8ec0ae0f0aec1a75705915a51bab81d5a920d6507a990c18726415c060b6816f1a695b5614196f4ad8f5b1cb6a4fc584863f12b7fc15f21215bde15990aaad8f05840b78df306e2387a8c7c05b231e5b1c68480270c26117444e8823253e507c0b681612ded5b1e873889d1046463c94f88fd2d8e4e840b096fb84fe3c6479883711ced5b1e02d8ec0a31f463c47e827f04ee016c01384531a06345cb63929f0cca0584b0b8cf0ad8b17b48f6518fa31e23f2a2ac7a5219546c603d881b115a20647ed84b72d8a44d40f794a0a1970acc865518fa8aa46c4b7c827f004e463c309929f0a3e057c0b08f1d212239ca8c7d1b12df209dcb7a918f2df65bf68a6801b1f9d463e8d896f904ee009cb7d8665229a5564b7382330c26117487b851f112e05840b788af1cf639e47bb92eb1d0210cc36487810bd2463ab7dc0270c26117487b889702c222bc9e68e7ea3635be413b80272df6009cb7a961b236237cab7dd6d32dda51baa2ac29928aa0ac4335802708aa2a0c159960d1c495be613f827700b6009c3098bcd17a23af422e90f7269a583444d815f091a12dc2598ec920fe380c76282bd229a19d483182330eaa4bac219831b07d55bde78c8cf706e23512b7ad3fb093e5412b79d03300f15bc615890628e9f1d3c8a656c784fe01c468b8d230c9e12d4b6384d0addf10ec17b56c7915a206c43a80790aa60584b6356ed896e22b445588af10363f6c4099141226a079c95056eb8ad217b48b556e988fe35323a7c2bd215622e4141874f07215b9e186830f04e95b960b981671d4558ee15e93b7817e4fb29ccc0bf2c760ae42f781c72ce24e6402684c70242484c21f93b6adc723d4b70c8b32799016e8bd805a978f17642664bc5978a2f1c1a756df897620c2b6dc75b2d21016eb6d917900b6346a86cc62921b15b76141914c80b711ec02d56db88fe016ab6cc01b002e019ab6bc04908e945a61e7827299c717d409b80c719c5148695b852108ed410e0c69450901f193c33a40eb806e203a02dc0eb22d2016c47e48178aaa160202dd6b104fe3c6402d96b10c2610e4013845d113a208c60f81b91cee500452f8f3080b7009cb58861308ba227440b8823031610e413b866b018e307c60d8d1b03724a8473b811128023cc402d82e70d9a19948a68271003a005c11a83870e32410c07a405b8bea016a8b4ce1d0cd6115454191692dab1ffcb69c27f1c31)) (q (ReplayFast.packedGroup 6 0xc342f09015166631dc5b48c7f27425ec40b7881f17663fe42ab91f9225e1d543b28c8318c21b2421d87a50bda1fd280ac30f061a5f5c5e2c0bd292a5b1a5c3d0e5180d1ee6603833f0686169480a81dd0f7202e448d47b9a3e20cfc1a185a503ba02f41878311178a1ee4b24804f0042007a3dcc1a32c7a2dd42d286ef067e246c8c79063057a0b943dc8b8106ae2df4bb89777170d5dc63cc8a4eac7b0584bcd9140978b0d0419f8335068658f45e29679857a418ab1ec30f06ae5e345e051f1896602f4187831121ca013c00f803323e22d5c58e963d176547c61878311009e007c01080bd02ca068cb2497710bb612cc9d1847923e15926bce8b12a02b301cb2490152cf24f2445680bd061e5f84bdb978d16895ede86680bd061e53ecbdb8b30afc3301cb2490152cf212cc9d19770afbb0af426486590d8e1afabebd6fb17015dc61878311009e007c0178b5cacf302f4b3c56fb857a42aab3cc30f0622013c00f8033292947c618783112962013c284801f2c2600848f888d2ac930c34973527389022c4a80acc0724e659245ba80b902fa405424b8144ac9302f459e85db09660c3c01184cf115a206c03c816d2f6e319a939c0bd09022cf28e2c30f06224712665c18519954516187831100564712850c56922893f5602197a09a7b067c86841df805e065c0ef4947830e332a4a2c0492f41250e186830b128a250c1ca894699eb0a548424ccb8ac60512497c19b0f120a540da4767895249cc3c1868e87773f5497d43578776013c1ab8cf5125e537c05e8ccb08a611ec8508ccf2ef2178466097cd0ecd24be67a8357009e0eeca6f90a12ef2013c26184b511da145423c847709a2189c45688951a7a24bc8738dcc9a7b439c6c14cf586ae013c1dd94df2c924284bbc804f098602f4476851508f211dcb63862719ea34f4497c5e1125d592625a8b2b16024284bbc84811d3213440b09676a143013c261864f096a23b428a85e708f211dca6784d10c4e1e5cbb8435787761a641ab90a1017a331425a96871b510d5e34c90a106ad34de69b8d3486af02f41ab97d71a31460e23d8d3e86af12d45958b011e4e13f4580918306ae541c7bdc8ad103645040b08e7486af17442f285db1f3a0d5c2408f7b04fe5f3a8c1cb0100463ca45e188ad103601ecbe89790925f059425a864f230658ccbee819f03da246c831918f05ca24ba8c1c1652305498eb3c8cf0801300240069442960311f4b6343bb817a013c1dd8ccd2fc61a6458090a18066013c26196fa960302f46a384b92fc2130c327866b1a76114cb63847921421424bf28d450c2613f45808cf724c617442ee83571a992c0627e8d470d324b9cb24921b08a22c046a657e588a601c49798819283d5f8602780bd1e325f84bf1c3bf29be34eabf0c0bd1a8e5f84bf1916d1a895f8e13f816d00e2193ca7d88c7119e4bcc411800700fd5f8605e827f02da34ec013807f104241fcb2257df909e07f2bcfc60b09ca11a2b2fc0df0712597a1ddc3bb1b5554fe0b8953e96031b343cc8b00aef30744b7843bf877e5b1a33dc27f0cf5463ebef891a8777013c05e83bb29be23b423c918f1e490eee02784c30d320eec01996fb8a02120c23484732a864864805801f068a54cc831560b8986120c02780332c150eee01180710c9e02f4b7d979f2ef201e440c97e107755e7e01197e300f201ec0b682772f3e3c62bf1c81d112e439c79257e19fb25f84bf192f31d455f8e7ec97e10dad5beeb7d816d02c23c64be897d31d2d5bee011864f017a01e440c881d1fb2225cb7d83bb2fc21b5c8738e96adf713f4327866b0d3202f40c092e72df6486c2f983bb0d9a11445198a2b0f32184c7c757e188a6003c96b8e9687773e241dd96c6adf715c409e81810b3a1d54b7d8aa496572cac9d057df85ce418abeed507116622d442a88f503fa468432557db8b3e148c2d046058c0a18babeccfa90bae3ebabebc47b2d8d5f5640d88ad2ac95f4e23f96c6afa30ac4141918889c7144c27157cf804659b2be6d67911555f2e15896d4af93058474c57c786e239d2be2c1990f1206d425281990f124164282911708c2126c2d052c385065da4138801d002e08cc1c080fb01ea0c6c961567f846a59fabe1c0b92f8300bcb34520f8ab6483c19557bfa85a2882271c0e709c55ef69038464af7707440595787af0e20729bfc56903a24dfabdcc6cb2f7120a62f9877d095220a49d4868caaff12a4abf54f18c1653c2af7c55f2bdd5ee63be868ea32b118c234849923295ede1588283070a09b2bdac65f24c15ece1bc815ca63f12b498f57b183a256fabd7c149033906de14881b6af5b037cb2f57ab8aae059489757598eba5d62bd4c9bb1512258abd3c75b101d54fe3b28588a313158c0c3953e883310648c45049805a122482457a5a1ca3682bd1c02b194d5e860168ca6af3f0ac4b7a4327850e0c9abcec16100f25e6e40d88ad17855e663658bbeaf2f17942695795915a4f32bc9c02d09125e4a936c49d092a49b2bc9d2b900cd5e4613f8f16af1f238c97d5669851e59a22b9c57308b15e36158924aaf1712442da5789915656babc3c89708bd5e162f085d31b395e0e25a84b31bd55cd60b79734af0305bc09f503d8dc240f2bbfc5f515e95df62c88694aef7066495855eb8f1212a4af54c69804e206c44a807908ba) (ReplayFast.packedGroup 6 0x1bbc16686cf130d262e45688ab10363f6c8234959a7b20004a3a46ef928e1bbc5f785d317e64cc42408b208ddf11e42e8830f061a42ac4a386ef180617645f98515210e5552377c5d10cca251c5c5842902820b3c4e08277067e0d0c4ac8bf303c21bbc5d2923302ce5c6c5ed4959898215749f8847b17c1251e0a082cf138209dc2148b8f096e251c823809b1042206c43388ad05b607c42694947904e20b47ed881b10ce22ac03e82db03ee134a214c141059e270413b80a1067e0d0c5ac8b53096e251c9b8809b08363f6c5b388ab2ac6134c5ba842916f1251e5a981a118c110a64a381d8862f10a418b444792d6111a4a1d0ff03fd111e2238c0e8b2344e403e444782822f3420d89690cbe0b3c19f8335088e02844ac8591228a034a2c8c4c3061a0c2c5a8898b1322246c345839f0942250c2c88a17829606724acc969061e197c1868275067e0cd422383410616033c1668b5113162644260868b073e430c4a18591033a3fa40a58959171e06a461349cd84ee25a24b5c28b12d30c3c1869412910f11f4b9f42658966528a050c9570141077e14f90ab186d02860ef82890141077e0ef80a182820b3c05089c083bf05040ef8b27059e0cfc19a84470682095c13b8c0f049e0c34185896912d60e5444341df82820b3c06880a194a2050416780a10096304a050c141059e09940ef82890142010c4e0c341067e0c3c186826d04e6199416641e7938207bc0f38a16938327340f589c096a30c341858985931626441d0899884cb05045e682cf067e0cd42238b51181e255c0a08665059e02841328c370282106c1678b5701a2261414f8b8e96af013c0ef40a183be0c3c186900d04da02840684b5194a205045e68c0f061e0c3413a829903be00d4617912910c63f6c0279497171d2946187830d2829221e186830b14a2221c041896c966318747e643e38922161a0a0cc0707c62f34655814092ab11ec80341df8062329a0a0c141171d070601184811795050625b81c103be06840b0879f12aa2cc423c8b5102824ffc03c8b330002001482c92c916792d4613b830f061a012413697a10532304c04d8fdd27fd2cc625b81c103be06840b08b410f3e0cfc1a1813d03b201dc8038b3101962ccc241895a968322b4a0388aa966356bc4a2933118ed25560e081df02c201f40a084b7034220647ed8097006a5e8a0a0c1df034207040b088191fb212dc7ed8097001605042a98035103622b4809879f067e0d0c09e81d900ee032c5a09643096e133c803895b09062f120efcba9228a070425b86f306820cfc1a1814502be255440c881b1fb622b40ef8b3116ae2e0401a8b8903c2052cb7b8b3d0a2a23b499585e723da11e47bb8b5097131bbcab18b3c97030c341888c8296af008c24091b083bf2d1401b879f256a067c0ef4b3184ee12dc13f817f061e0c3459890f9053209b24aac15f228201f45a2817f04fe2cc2377c30d0622476a0efc30d06222f048688cb083832d5c4ab8b811fb6077c4aa84b703822cf401b8b89226907064aa8b5703be1bbc0be895516ae2c740e08a0f176528562809288941f129c98446ef828a2ef458e86ef1766070623e81c08ddf2ef45e086ef0dc60c34185901d0b9a0a3c175879317621d940b88a15141e0e5450e4b8183be2d5c4aa88ab170232940a28bbd163a1204ad44ca5adee05f45de4b8192ae2d5a0efc1df16af25541868b5718c24b9c25b8b75272a12dc89a901492ab12dc5c0895516ea3294633c4b726d5255619f8343027a07644aa4957805247124aac1a1096e1bbc371830f061a0c2c1889649018600a44ab8955003e00d404b8fdb11565bdcb34879323e2319ab7bc4b72ac559260d084b7005e592459e85e102ca155c652884f118e07f42c1811109ca59d2b24c1a1096e559c89a53959fb64dae4559562a3f312049ca51f1874225925c0c1df170134f614292ac97030cfc1a1813d03b212dc6568b811a7a4c3480ad145162534f67ed8b79196f22aca834cad861e0c34b7b4b798ba2176c4878b7899572fe460341b5833206d2652cfdb1fb24012630c19f061a0c445a98b57035205742b48b78828b0cfc1a1830d062205549b5814497134ad40cf8c60838317840128b892b524e7401788ad022222540e0967499074ad404b8d3d168131861868311177a43446524bf9861e0c341439412970f0a6485543e3980e0f8c5c390e516b12e1e05e8b21170e2f8423e830f2d8e5e345fc43e387c62e1e1878311009e27425bec5012ce91ee634787550b0906d63c481b487c72e1c3dc8c0707c62df463b8b69009e590c63b855d009e2f1418780bd16660c349738bb302c2450440d88ad099e12d4b7d8c7e978b1bcc1a085d10bca320c28a91ed26552df6186830f16fa2f14b7d8c6098e712a407e4c61861e3184bc68cb098c3013c379834126552df6187830d18c22df41ab97d698c30c3cbc643e396ba02f41f18b3318e64e8440d88ad017a525484043e398c202f4593845308fa32ac2f0816f283e4e8c47f881f091612d427288531ff216143aa830b009e32b415e9063033e07f40ff8111081e03dc613830d06165ec40ce83e3052230ba656c6f306824cac65b4cab88fa1bcc1a0830d194a32acbd88bbd02c2450440d88ad195a013c9954cad8db23ddc6564c61817a0d5c6308c73167a2c045ba4c61817a))))) (q (q (q (ReplayFast.packedGroup 6 0xd941a7421587fe08540f047db8816487a359c7db0d651d4e1c79126893b126c24e8752960b51445828b0915a501a60248485005a47bc03485292c125b5abfbd5af27264ad2bfac617122158be256962eafe74ad49c98bc29eab013c9f68f5501a52ec62528bb0adfb00b4242804900d549262fc9248a8a31e5ca2854498f8a5122999c8ff26655abe16396fca9bb1cccb5754db89fa5372631c28b18c52c962f08b2497033c0c5c04fc9897a3f229f7c5eb27dd4c8e06f932286331c1418c44e38ad6138a480cfd5120123e636594da821f072447c4045808a043aabbc6652aed2f9e0508be699270d04649551b897e546a124c075049123c625c88f0aa3f12e4a8f5329893e4ca2bf8c74b09415fbe1278940afdb11fc80353d1954e201c57a5337a0664ffa46cd33711b220649e857eb837602fc48d57e98e32496c11a9244afcf12049e457e5835e5f8e5a09514afc3120c09785012b555f5e018930aa18315a40e890c0af6f00cc0978501232d4fbe2ae93eeaf63037c0be8569033e055a827c487209d5e8e25b8037272e52b28dac0c5031200bc8da5787897601cc7ed8831001a4ad2924c44324915dde451955eaee3193c25c86a494471314511573f83a60e2cadf5441a862208440d84e520fe22b4a2043ab858e07441d556fba0423a3a8e0d0f32a1a12548e056f782fa021a641c8ad190622aa4eec1a113b95a3e1468694a3e31b2c3be90c923e14e1e2689387254159a6240946eacbf12dcb435649903622b4b0c55dd89925772b17c28d0cbe022c250801723d609ca928c48324a14d16327934525f521be35e886f227d16260af8588ac2f148ca5855e388463c8aaeec9490cca0b1c00d84a1016247ac8555335897a4cd28a4c47f2291569e02880e308e204343ca55778506585aab7c02d0912019a2b9c6130c9e114c834889510ea15cc407552d896e4d3400093d8a3af00548eb54ed833e057c113547f9d063d6c0d78e288d671acc20587b2a8f351eca3c545584fa3cf2201c40304e55146582945116131f1458454518f7a2b42584c7c9161151263de87c3158d0d761fa835ca84f009cbc3807ea403009c900845ea82b184c6d85413aade0262a03d54304e54dc602e973d25414d262ee879912be2a144d752ed8c165c7a94ac435045d166e2b181810b351ae635c82470c0949e643f816f262a233c0008823273d499614485cca46715b4b2f5227816a54b28f8c77d24f144063be9100a3b7144c2b751cb94be0634590888928a1470e30592308b3f43242cf51b18aba13e497651458c52471a874c0490bfe11ca62dc02d22fa119438a8c5aa1a3131436186bf0f4a1b52843c5ff240d416614f82daa0af012c06650418cba127402491611762136c23850158026489a802d25721d13fbe2b495dc99630a544fd4caf805e4a3a655d3cf0d1932960178189251d320e41f8fdb200931f602196f898ef0124239960900d1318632f8c5b8cce1872617d4df00264c2a613c02310362df22e5c1d10b95300e3638bf3898a51525f7c08b002e24525f0c4e5025e56aa5edc5650ace127c26287a50d8a51fc34886bd0eee4d225e6c5e12ac622b486690692d1d2f163bf947e978309f4ac58821103e41fc7fc91c309225aaa508d0f3238e4582505c169228128260ff839b2a450eae021962e86ab0624060901c86330d5418c43a99e1209e478b439987560e641d48a09072e282a1d4c3a9073a28425dec53d284d2ece7ed91ca97634c5c8794ba989464f4a5d2c0af081202b25c5c4a90efa51fa5c4c18901a12e06261905696fb05a403c4b7982ce09e403f4b758bc651225b3c0372b4d2d660508c6c96af2e3c050834100b60c3c1868311096e51bc45688ab10363f6c6098b5727b2025c14c819f2dce09b424f82770506057403e8c0f02ce2ea25abc0352f42524a5a8c04f098611ca590c18d025e49ea223c02f03122c821a0c4470682304a590c30b06224102521c4b721f126d60158fee868330bc5fc834093231314871498d816e4fb24a3c789195d0d061a08c2f164e11f40128a5116ba27345e59475096a251c5c74959895a4a5249dc18f2a05242623e93cd272646b247fc30f062255da1a0c02b06811bbe32c84a927a50d066178a51014204acb3a84e506220c2c079815f08a60d0419a82590dde23fc5ae46ef814211e4af146ad817a012a223c033014204bc5be433f892e4c2218bc0b7094e405a0efc2990cbe5b9a0a5c29918b50506320947481430504167844703be012c0508c7d1486013c0ef40a182820b3c22381df009602847ea8c1281430504377827d059e111c0ef804b06160c4405088ad103601f47b9807b02be2ccc010850101f502860508141059e034c377844703be012c4ac93cd09aa134410484b30962123413e833f0686013c9f6891b194e0a64010807b29da208483f88670cee562416d82d90dfe30dc484831708ee263435684a10b7e2fcc0ee853303f207dc0a5893a931b18d44da4317861a0c2c35886bb132626344dd8395062d2426027890908e525660508141059e034c377827d03be11e402793ed098611cc65382990c4e008403d882111ea192c4a3c429186d1bbe0508b5c88530c3c186926483bf2e3c214829902820c3c18681de8853050416789c104ee0284067844706820cfc2148947171612dc4ac898b09a6) (q (ReplayFast.packedGroup 6 0x323a223cc1b16ba46cc0504429885209dc4b48447085209dc4e086ce888f2fe42238b531835111e2148c93088e306c050830d04ee0c2c21c818b07c1255eaa59300888f2d7413f8c0e88532cb42148447061e5e3464944298cd62cb422380bd170e10a43668c3f12ae4394a4a864f16665b1c8a98b1296672da4be78b3292af2cb422380bd12ae31b261fc429088e2e3e2478b3189062d42489c9131ee5111e2238c1a92af2e1c59686cb166e5af464944478142111c5988957165a0d04c2d8b6927b62c4a598c957170e0d045968b5716622e3c30592fb20fe5b825c7d20b16b92cc61a0866b0de61b8c23c8b3124e52d5ec2b8b5692af25144ab834101422cb45c78c12986f0d045c9c0a1171f016c5ae4b87885230da5b1c29f097a504a48ec47d2a711d0625a864f11c22294b4088eb10d23f6c14f8fc91fd6026c16d958907ea00242d5959f0e8224724dac30b062226d2596c42918360d0433586ce88532cb45938c1b16c610a45c74b63861e0c345b14b2d92ae2cb25a9c44701412cb62148b8f18362cb45ae8b53061e0c34a37847921561ac435a954096a70c3c1868b8713152cb6214830f061a2cb45b78b1316a62d8e5c39456965b2cb45b1814b20122cda5b1c429165a2c9ca9b8b8e965b10a461f8cad188a2e4c5b18b2d30bb12dc0e0585ba92a2d5ac2bc481164d30fec2b8c93085232b46228b9316c612dc8628945187d61662598bcab0af19ac3638341188961561a08c1a938310a44e05853831e4072a49d49327b22e3aa68c4b30bb2134c82885b0976f0c3418885530aae53445db499580462f2a4c7c98f072a2652c25c8e309a54b3630c92ccb08711f44fe57c995e61ef457a505b9da6612c768445f804e416c22f4c6198c209c2b9ac5692f5925f63de897c92072b7c59743fd87fa0b94227486b90d6240ab97d8430c414e1ebe48dcc9b87370c3ad8dbe93bb05944ee4a958fda1b52548d7352e5d29be06986ad019d29ae051827093fb12dc9c349ef80963d72122ca6b04660914136457d93fa15f454a8a988afb15fc2be8a9093db29bc4f7857d0af227b2537ca6f14ee15ec4fa5455a8aa36b2922d7ad24664912535c233003d27be53589ee952b15ec54a5851805227eac27c02921095f26be48ee29d5b3bdc6f081611d596136252846a97db11f45f643a7874e1da2c25c5d70ba63b3ac24c4b717992bfe2b185988c7b18f457f4e69b09239a40b1816b1d8539a673481711cc961267398ebd02ca39a23b0c7611e3d39bec248f1f02e205ac73758499e3e3be40b18eae9cd33b0c73c81631e35268e73489a31dc6058c74c4e699ef23a3c0b28ed8934705c40b58e688c83057c32089a2b08f33e466781671a696116783817302d635fa535ca6b0afe29da8a1d1431e395d9e7918f1d0bb23c62ba1c3ff03b94d0602984c1268139ae51887bd14652c0e0b681671cd11d863b0984495bf1264ba14a7b9cd63c6246dd6d708e2130412146438e461c943f7463791b65d9c31b864314f5236ebb38b030c7629f231ec8db0c7a2b7ac22cd8b02c6367aaa8d6c71e3d2bfe56c8afd0c6e2bfa31ec63d16053f2e0b08e72933f55440aa46318c623f2c57f46418afe15f44cf46338c8229ec3198a688c8318d43208adea25b11ecb81404d809a0ad40554f7d8e9244b24d1c94f134615ec4d64a038c9e425a4ffcf7d04f609f46e249fd93fe280c2bc89fc847b14cc2394239847a08e2480c0b51201532e01284bb25c601e440e881310323f6ca655175809204dc8ba5843a7c21192befc1a120265f7ab76c0232dd92c7e25b8b1eb0830004bfb583f8eb64372875c4e521d545c62ae819122e160f6c0097f2b077442499458398efa410ac1bc185251d4b8601392e116f9236625d88d8a87701cc7ed8831012e154ca1d5053804a414c7b9510ba74205bc8855835802e4752633c4b70342025c7ed8c66b06700a405a808ab06306a499a53919fb6204cb9e90a890e721cc9c8883120fe224c33a857908b160be1599124847308e400f582d8e961ec280ac4bf29be120c80a982b80a61814aaa54c58a025312c14c15f251d609e013817325e108ee11d82cc9feb13247fa58258bee457e3be859ca21f179c2ae851511da45aca678051206d0eee1dd807c80cf04dc8dc825504a6019c0e481c3196a23244904067a37204dc0639671045a457c2168067221e24829d7c499275d608e438840d03b6078489f810902b5608632f8270b03f1d4448a581d9e1a093c68e581b9d6a06a46fe46398de21bac2b743d387a603e217ed02505f918c631c8a790c6229ea31cc63f0c722bf2c0ccec70c263afa949c1952525095e1a2833704ad605e14692acb02b00dcae7c0252b9d4b369a392ccb02712dc64195a8b02306549325239895a00bc91c41ab89a206ac9ec580f89fa580ac06c659098a4982c05c5e121692ea63328ba8b01303048bb53b9912a4ee2c03c02f300b02d49995803894a4582b85c509097605bc46c43d5831a0f52ad3d0b125ce0604ad3970aaffb0584bfe580180024d32bffc0272f3932dea218cb6affb404c40c94b2aff740c42a843d5825e2c8482185f514be089c1ea836307fe1122bfcc79113595e3ebc7950689f713ec97f415d803a0572165c2cb1f9d4a4e2568295252551465be816929a521b61b2886ca43f1aec8054b098616) (ReplayFast.packedGroup 6 0x5f40bf8181089655e41fd9256b14f1c2460758a5851609cac51c2cd04dd45a61ee9168b14310348134f4fb1423d3c2118ed8b143107420f8eccb13f02bc10880b2b13b0ea46d4589b80ae3502c4cc1691d1d625e0d492a899071784641406584960444032589582be03d2412c24f104943be26390eeadef00ac06196f6ac6f2484b1b50618676418262dc49918b5624e2b18c72b12305e40dd8c62a8070e141459402ae73177cb9c588fa57a43eac46c1712e99622e012847d2c5162262aa9888978f12cc5e358898baa47fac43c34d03c162163918546a68f3c8c13c8f149ea71f548168337204d2bf69a384a508cd0f6e07c83db0e1918ce3198ad914f218ec57e4a238576288a037c2b100dd2d8e13e8b63053e00047a95883998a5b1c69058818e861c1c3ea878c8f271d243c945cb8ad2131c2e543f381fe0fcc405587f87ba21b2acad5950d1d61f6244877ab0f7522403e5879a56e11da385c70b181d230e39083331186143a967d2cf016561de3938247069d61d635e82470d8144669899118b0e712942324c83896e320c2694865883605b443248c98e5223228efc5df3096477a445c88b2a29443ea1c910eb0e30a2c34947e38c9e1f8ac37c02729dd240e3c48b2f09ea240ac36c1c7045161ae30588f89097212c03d574f896e5d3ac34c19f29b5619e5788af30f922b0aad0c5f72b41619624386292a81618e13b982eb0c31abc3f9585f8966176494ad40d29dd1b8e27286e290633f6c3278831001a3faa909d21302424a523c3c58f0f0e13bc3ba585b8cbe0a2c59758578e521c9c23755efabde58e2c06d4ef1fba3faa57dc8ad04ee31a257ccaf915f61f2456457f58d8e4f5abe2c33b066e0782b70c78912050f6e1ed80f4a68f4d1cc0656df892219d294bc5550eb64a5ab5ec233057e56d2b50c28d0cbe132416395b504e2006c05991eb25495a6e05b893aad0312b4017817d2ae6540c06855e983060a3c2e650bb8e8a42ea906c2772419567e2ee941aa4ef009c3c48b2f0d1a09dc93b558987fe078237cc3f10df101be05f806f03760064055557182f2318a39ec79922ce1aa424886270b5e1424b6b46ff8dfe1cf42fe86da8dfb157437e554b896e025c9c995a8a77f433443a93bf0b09540e1499084a93700049cb487388a621ca033c4890bde019aa49c27d25f623844758fdb10463fac00094eea91b206cb5054738302158c858932303c1514e2da82990f2e1b02936c28724da3fdaa0ec0b9263d50161638f54a773037c0be802f27714b368ae8692995f05f465752a58cbe12b42504cad8fba1eca3f0c24f2a751bc68058b508d6b09bc1388235070e481a27bc04b01a10fa613e8ec704f20b3c13b84f7195a2f4475e8ec107d21ad4be28ec28d6b1bb45e889690cbe1ad493084c31c0654dc5d88d028d6b2f4425293470ad63b1437892a487d33b045e88619094a25a432f9317070e1dcc63082730d2608cc1f487e11d861ad49668ec5254b5454456881b228247cc68146b5893a1ad420584c305991f865e897c487d3197c5e88969262e0e1c139801d094a1dcc349861902be0fa41f3925b06c61f8409f849d2fe932b63058ebf004e3b04a39847b2c1a11747648897098222bca51946f0966380c76292f519591bc637886e117a2057c09f84a90f12403ca855205a026231a27bc27704f2507432f8ebd1d8613dc34a868f094a3b0475f8027240a22b440d807902be5014bc05205aa2a3b149028ecb0bbe134c26a84b708f250e470152058d8a586476444f784ee09e4a0e8ebd0efe3b2c3c287730eaa3b0c5e889690cbe4914732813f0aae13dc1398379240a47fc2ef8ec0a40b155c0028021004e481475f8fd9094a11ac46390d289ef2f4400b82350dea4a948ff80271d7e129427b846aa54b17549558ec4a48b0e141398235248913d624f92a509e9507632f971f1d79090612082cca827093cab853b789760a7c3cc86a8a4e72e940ee51bd804a46f4a30520b80a618b423951c3851a56d28a9c47b2ba1440e256828d3065209601b9461104a3faa3a0c29f11c223ac83f8741114a21a44598fc905b61f1ca8350e38e9a1b02852c60b2935424623e948c9fc319643638b0c995b057c848813e991f50740564bb1894a2ec427b9160988b1d948ff4c3f898a1b148714c37abd2439a2c9c0732dbd162e2c9858a981f0dbc8254c07880244fa5fcc6fb09ae234218cd69b1391047e18c8fe1023d22f62b385c4823722f408d4bb7b05a241c3494b9389024f325c7c4b52bfd2e1e27291c28b3f0a540cd87890b3d2d760cd9502964f12dc25a8d7692af0c342238c128dc7182c22f430d861a2e1c603430f8c9e12f4454430d9836301c18690e51726301a186cc070142016c5ae8623180e0c3c186828504da0a64593847d2925188e603830f061a188c14289568c47301c5fc8623017a1b8c61b8b6e8dc7401c23d8c1a8c47111c63683410cd6301c5ac80c708521bcc371862328a626c2223c945088d2e1e5fc8c9296d306ec8814b578c4e192a5a9cfdd16cd2cce7ed949e938308645684447980e27042234b2d8bda4292589c161034224fa223c44716ae306a4e0cc0722da2e3c15e93b701422cdc05082bd0992111c214930909321b046448be70f2e27049d090632b82120c40c819f191e52c445185d70a1216ca4e0cbb70aaa))) (q (q (ReplayFast.packedGroup 6 0x49c73359af8ffa12a4b008bad301d66b62f099ab82de5902cd4c76507c6425acd3d71f1e0d66963fe993eb2d722e4cb58e6cb347206c5058e74b34341ac9e4599f8dde3ca2ccec0df0e324912ccdc1732e9930fe32c8c3eb33317fc9f0564d870a5932ccbc2971301264624f8990b32b481c231599384fa2f2acc8c0152609663e2559835b06a4c12166c24f1a45011e02382ccb31b15542e995492a29662e05e8e22b313198499d52138bea484acc3c0b72bb927be4f78e30aefb1964bbe8ff4b30b197c5979902b3071a4434a877f0da562de98f80170526197cc5b8beeb3030de4c17597fa1ca3382932c18f24c965f6c8593c8b2f719f43aa9042b2f312ac0179587301f603ccbbd4db03f741dc0fd52cd851a197cc5592ccb2eb0a3c0ca85ccb2e70244cb8c02f251e062488e596fad0e3472bddc04b19b947660c491d8adbf159c2505469898e5eea3bbc77728d12e1e253929a8d771aec3f849058ad25b1245bd6df170e54fa37dc6fb120a22dc276596d804a147ab6fc7652dbe42da5d0c34d069207645d0596b833e1e5c2db59698992430acb3c4a332a9658e0cf9962b2cb42c46c65963a16235f2cacc56332b165862b18ff6b2bf182ccad595d8bca176c6f6595b8cbe0a2cb8f5959830e500a916c6592459655e87f9038b2ab15748615953b05207faca8c28930a120a63be86431051563e0cb958eabc7578c78a841f1e0d653e3e089bab29b0d341a481d92ce1652e9d4859889f71e0c27d59498bca176c7a359478266037c0bf909aa33353ecabb8cc882bb0e14a82827301460572882c7650bc2558c45690cd20d24662022c517008942e670d80bd1e11019601480b50086441485c8299033e0b6403281fcb28b3ca4ca1c6ad1c41650686a8e18b27f37cc3568e74b273067cc9c43ef80860fbac9ece230d5a3caaaf4d0d51e394076af4818301a24072c9dce75274e3ca2c9cce7d274e3d0a85bc765216d64de3c8875f13595196262946517394db600a936cb26b182c7f85933833e598ac98c02b0086037c00f82330cbe0a2cc8d817f02613fc6256865f1fe104c6091834f026242bac97ccaf1d0d578e20d95e2b25b0b1c137592b90aa549a441c1711106548ac94c17102ca33ca88ec0d126a50d9eaf6836722394dee03a937ab24f176c81c8e78addf1b24b775925898a4c4a030c02700c14f5ea20807c893b1b1c9eb438987121272c91c28717154f5e148877327ad648626290c2b23f1d142b745b98b7217043fb591d91565452c8dc381058609c2b6dd6db11c62e3a1e3c569078e422ac8cc78524893bf65928efcb22f0b1ca82591382ce644ab51c01d01ba5a8ac5bd15d316d2fce3648bf2adef0a14b7b57cdaf9a4f32c8ac29f27b1612e3ae85d9309619f2c89c7fd1cc964464559618b21f4e4c9e4590d826657b2c85d0131155642606b850ab20f2e3c3af85df2a91607ec0f8272a3c7478c8cf424184e6102412059058aaa174c2c259038cbe4b32c80cfd1305d63fe147983513f563f68e4929b1fa163ee14789fab1f35e146cd58f785264ab2c7ac01d22b963ce70785d91c2963c697592cea75b15749d658ef883a0b7a8a5c173229563b6370856eb1d754e4917cfdb2e791dae3b5922eb1d31544891854eb1cf206c4568b92b1cb090cbc651c9898a432a646c179070a32324e8c0df13a11f6e35d87da8ff705d49f542758cbe09d2183c30706121fea51fd1c922f928f60a3800b247928ee0d784bb02d24aa24e1c3e9293107a651d8a3f08ae28f20f3c1e703e207b40f489c2a2471c5489158e3832e4ab42b18156b1c322b4c0558df85124032c6ec8b13015636e23d890ab1b33d6c0258e2e82af037c01781572646078413391e8a69316940d49348b1af0f74a4e57f1a72660c29c0d3812f0144fe1b2935ca17f42fc06750278faa409a817c6372016512a3dad13f2fe21ed21f9c35b07e640bac6ac70909fe5432833d07902c2419a83cd0791cc96186c3087f8b1a70124260848708e1634602793ed09860a645ab8476b19f1214a5858cd870a05e4b26d64d04e9632e1278f0eb19309d41e5826ea4df49bc13758c7887a1fe2c62c27b1e2d630e0b6827f00f91d0632787410ced625e0b79896b10b1ca4c425843804a610aa4dc4d129365132c60d7f308974e2c73d440188020dbc3ee844ab17f43540ed434786760d1ac5eccfd1aa2343cc098ce8b1530bb4c5458bb85e64172c5cc8a70fa162de9e78694b16b060c67a58b3853e222a90bc7430e0e485ac58c04b1b9562be0258e32a5e3009c9784c8fa8f236c239fc04b1f150fbe64780ae86fb1cfc1f7839b06f9041e0839588ab4337143b28dcca777366c3b28d948a43127c9dd434386861482a01c65f280556660c995a0a98b0a44acc46fd8bd21bf246dc04911b5246624494c486c30d8448c58ad804e1172c32c4c130c932b62008cac921f179c48755ed805e57b2905c4c1241562ae00b9352a5875b9c961510d89824432abad5132ae9533601294ccaa37013ca8d520f80ea483aa85c55f2a15410624c904097b7125c5ed4521867614827f3c4891fcd4ca624c9328a3e312a48f85781896a5e5a1abc1e506ad57962b897808ab312e42ac4ccb999657929a7c171269d21860d78e6488930fec1b183c30891213642688608f1b1c4c3a483cf0f1962a6173826ea4af) (ReplayFast.packedGroup 6 0x57c9bb5a65a66266845e8912d1b5a697e23d9a5f115a698ead78f3ab4bf206c9ff816d1e3544b6cd08bd1225a697ab1bc2b3348e432c14387a72c6d69860159a0eb4bf1304243847b2b5222acad98daea6ef00ac09980df24664ddad24d39f27862064ceac4792b65668699899a11e4e0e36024848722361464260985730ca19ac1a082bb094a458487992070e2a14a48f796fd019e0b841c68920b3432f442608049090e446c28499a102de2364cd7d1cd1e5166868e68da897a34cc45e8580f898200b4242985715f92f4615d8ec333422f4425b82bb1b223b1423d80270ba64f2483788ad07d2206cc078ebab34319ac1a08bd106020aec75f430185760c02c07d57734490c06260848730ae012488d84a522c20c0429480cf23dd2f4615d866b0682130432c8bd11d8636447628ebd0ba605ccc078ebf08f66106cd093feb01f15542529161301e139473292050b05603e2529a0b21e555e6be29578a94b610428f449d8bc2687219ac41b26f90c0e305830286031294cea842d093a4c5a17dc02931690aee91d8487335e0124243911b0a321304c2b920b05f60aec19a94a485770b3c4ab86c7018e0a4415d830085f70124243911b0a261464905986526620bec8fa8f19301e3c9419a9a491b563cc479c8f0b1e663fee13c8ffab4bb086c07b4335866a696e12c8f80b01f0124243911b0a261464260986526620b3c4ab9a49348d0aee15d892085f70bec254866b0682696cc075621804e12dc23d9a4f2c422cead2dc193098217d4243986530ae1e1ac07c2fb312612a4c075a5981023fdaa52d3312949692e0b494d32801462e18d825885f7462c33583410982012417d9331090e446c9059857294b3e040c58b0b04b20cdc21a90770262148c822518bb49647d4585918b294a45e470f9a550cd60d040248df7090e619488d85190a266924013807f103622b4d29d8db1c4d52968fa9a4b1616386c8c5c66b068201248c59179026e121cc32911b241614642899a4934a63e0412c8365004e12dc23d9a4f268e51342ef84e5294a5902d2bc27900c1462e335834100924cc42439865223614642899a4934ae3de474c8f911f2e059c8c55a579e2e39d47948f2f02e6462ad2ace1904f2385ad29da4d349d69460b99640b49f009c23d9474b49b3c3413c8f1ab49719ac1a080492662121cc32911b0a1214642899a491616359c6d68d7d1b6a36bc2ab81af29a16926260985724161b142fc90190ed655d2d23c6c7050e60bc43890caa917189c32442fb818e10e436382b3050e0bea8c5c4b70bb2404ca4551138ba6155488995149fcb12148f7918b24163f92278c16932f910b6016848909e261ca15dc2bb085a0beac26c137281d4bc69168b8b0c1609dc97855498cb213145ed84a09bef05cc0b48df6808b070c022518784aa44fc8c3984ca7831d7caa493c0b48b08e412c48f782d623dad21c4a90ac63fd2966c4ad051a4b340bb808ca59b12b496652678bba499ad20c16b1b0964b632c8949051664b2d1fd3bf10a14a4632c82c725225a82d1ec02919623c648a8828d171639dc7608f3902c6593ad1dc191330968e614a8b2eb30b12a4146928f002e6612430c1a910c168deb0099c78bea671ad1ace77247a3cca371c4a90f12587c371868cb467178c3ab8584aff717d48218b21025e13f43be97fa863b140c18e80f8b46306ec3fd5a2f81be05d4938552f82e654bad16c4230bc607fad15c179280568a62ea8ddeb26313240cf80a3326216d2d13cd1b1cee3ccc0118a3ab44b2df49cf8e64b44705a473b5a21835e478ac5bc177316d687e0c7928cb43b06a4a935a13a7f6491491985690a06684ad0dc4230bc62b0a878c16f2b16208440f886710a6108c8785a19a79e685e31c856f0dc21882d0ada031989684e370831f0ade037c0bf80fab42318e42505a0f81be007ad06c7d727a963b63a298ed0f1d682e98c84a0b4134f3c81d5a07b40a346acc0d981028568161278f0ab407093c6d25351804a4d4422e5a01895a60cacffd5af1aad670e2f999c2b3fb33c40b49846b3f712a432c8b8b099221bc7fa59f98cba4ceacfbc4a3253567d63fe8e8eb3e709f4c3d59f184ee4bf630592fcb3df140409980f69f0705bc0b68f82adf705cc0b496fb1e3967b613c816d30f54b4e3b692d2ac3f12a4b0f44ef89de4e0acf5c5f313551af632c86c50d7967a638e872127b9679e90387ab117967969c9923cb3c7264c10d8ab8b3c348f46bf522d89521b1491648178ba6205acefd3932a29508e2ab9422adbf1974b6f59dd8ac635f2cedcbc72726527acecc65f33b164b600d992cb3b30a2ca8259d7a62e118aceac4a521e5674e66a80bd1aed67466dd91631b6d466e9bc919ab317662c690541183765042ce7c1671e392136153884d0365673669c80bd1c71672ebdb8e70b3934f247a259c7895213f42cd980eb38b651c73e5367803a08d41c3871926ce03d28afc5f322bd670e3c09092b38355dc78f59bf9e36651c73c59bd9d06349c3fe8f58b377624473a556f818e04dcab740ab850e02aacdcc0bf239566de73d96f51e3966d671080bd1a3d66ce0df8cf0b363177cba74c61836e3de2055c0bf064e5e34158801b05f602bc0558439100606ec940438d850e0e3463059318f2e4d8a733c04b1c452eeec988e78827350b45dd41278272)) (q (ReplayFast.packedGroup 6 0x49f4760406383d2440c0f48659230e127423d931934861bbc93e80630a0e268c73d816129664bc440d99492971268e01384b30bb65904cf692ed1f95141e76283e92855018e335834124fa31cc2af86ef3486127423d8f03008613246be8daf09663644ad781a30bb622ac4d188a31b4e589c0cc850929624d04a4089110a0e0c7c098949d00c62e9298cc1e9230e127423d80430cb2504498c927d286a49cc73c94b31032206c45188ad34ca4cc479d542b8966018298cc47b008636b46be927d1b22178484088ab11464cc42438daf2632446aa08d411285650d41d5847b24e63cecd2f84b300c209dcc8b543587d2018425993311d8950aea08847b1b5a36442f084d51156228ca1583ab1b5d50ae02194111b221784259848722361424aec9662893b1274d2186ef22c636a473a8f29096649f475f81611786176ca46449d893a47d4793449d893a49f4a159331286a57942f091f51cea556c794548dac8222b4002883f23a550d633583411b5235f42529161301e059427291131b5d50ae33583411d7e364476184a522c2603caf284e522263b1224ec0bd09921964a08849d1d7e3c9ca15881b115a54549988f28a85736a4ac58277322e627298cc4b32d3949cea46941ea30f02f46d291871ce247d4784847b24e61bbc787927d1d760584a1595aea4e702f478480271e1a4cc42438f0f09662eb49e18ebaa30f02f426486592822690c24e8ebb1e1a3c24013847b278612cc9988f0ea1d749cc056438d88f24f22180c4871f02446c90582590a320cdc0ee96628577178487841e983d20c04c49838d05761a5c0148cb118e61bbc78c85531cee38747998f0b02c6068425d8cf534790aee18086ef057666841808bd189820f46c919a46860307a4798933121d619645e884ad22de154c0148697060211541c681e900920f4478c8e771c3a3c2c1cc8f32a1d732bc5e8c1e91e624cc4180838d03d213046d58e1d1e66009c5e8939e860307a418093691e490e660b281a10976175c67a9038860307a48758f2500920e64bd08300873312948b08049090a446c15d819d0a5207a478c84c1090a615c024911b094a43cc30b9161005a0aec8f796fd019e461c17482ef128a5fd41cc8749224543ae0f484c10cb212747924bd19032121cad9449d80921294bd08bd124c10e3615d8ec103d30aec1c68697005212740f490eb312632c43778e03254711ec70b8e211be6386425985db254543ae15d838d093a07a47018659095a45bc2a980290d2e01248758e17266211ec22a83d11c32387c7108df30bc212cc951c1a3134543ae0148697095a0bec9518e171c4211ec2ed95af115a22d470c8e1f219a215420d81712be643ac1014cf590a2213c41f8fdb2869268ea5e965c83d333d415d89a331260e3437781db005232c425b849d0d2e11eca5188ab1fb663040008b3b289a182c272922d2bc611340f4912d834206a473d41e9890e07a267ac2bb1346624c1c686ef0052127473284b729463b14455982920250f4625683d0934744b424e838d00521a5c02489a3266211ec25b8455095a4c64a5188b510aa64741e8c29507a233d2c8ed91d1e76649c78d591d8bc2604c7399a1d1cf54c66786847b302639c2896c49d071a0aec4d193311cca11ec0148ec31d8a60a4cbe49a3995e0e3224ec38d093a4da470d449d871a605c1c69369095a00a4024849d052a0bec67a933107a319648b784c134324ed434a874507a215bc27084770d62608224ec2bb071a44b49b48659095a45bc2a98697009212744d19331263211e488d8509323a3a6c6418f90a6334c64d338e9b30263e42d33c8b510aa22ac0d485db202607fc747841b1d05127615d838d225a4da432c84ad22de154c02492a3093a11e488d85091e52647625b971d11aa22c4ab18f26893b0e3425692a3057644b49b48697263222d442a8f271e523c5c24e8f08ae3b12dc0d485db0b614c66ad495af1f2144b69499331225a39949b48ee313463b94809991ca25b1964256916f0cd60d042608ebf17a343cc242985726310e3615d8bd1071a44b4b8e98933216380ad32c4b30bb656bcb1384790a12446ac85cdf308f60584a5992f1103622b47bb8e26ae3b0e346b3512da25a0e365e886ef07194dde254865932150e369bb838d17a2624cd32971ca5db009c5e58b3b04ee4bb2d32c4a90cb2642c23d84b734ca06840b08b4125e26524a505a65896e39cc73d816d03522d04ad7571da6ee0e345e898930576399425486592e3a642e3c49620ae3b3b1475e963782ce534ea6993fea6ef2f4437782bb17a2624c1c681db1b2211ec9bb8fe1019e36bc0d4848712b54dde23d8daf1afa369cad7816332150e365e886ef0719413600592a8871b13045e893772e3a0aec1c69a6508f2615c9058049223619ac1a0904f1f021464067904d2c6d6996c4984b71e5239d40d495af02c22d02b8ecbd10dde2f449bb971d17a20aec7f099a1819e413ab8ed8932e3a458c6c181631b895c76c4991631b06373c6e281a10bb6404c427965d24ce36dcc918dd4a6ef0aec5e891631d7d2f46998937717a20aec70199a11c3e507c40d88ad08f65c72cd0cbd11acd413e024904ea6ef2f44896c38d1c352f469988bd1334244b46d69a65096e19ac1a084c1009211ec24398652236615c2898f3b03525ff4ad78b411cf2) (ReplayFast.packedGroup 6 0x1b1c5318da9094a12049e488ab1fb6527c6be9a0b177d298e36385d30b4a00dc25b802508fa07a4bd194ad273a5fdc6be819f115604446c88fdb292e0a643fd817526c6308443847579ace2d8433583411b5e1d5c3638da50fc2009453147579b5e359c5b0866b06821d5c531cafd1b511d5e01b84b709822d6c5af802508fa559ca4b809705320fdc61f93631b6a1e5c2ef98db273a41c4a9c9647116603fc30a860f04a2093431f84e7114e21e43e787570db516f617c8063090216f42e9855514ee369412d824f17b6298c6d44bdb85f212042de85d30aaa29dc6d2824f279222bc409805f1156228c459880110ce018c12d84b30b4a013c2608b5b16be009402e803900762f6c3628db528a6079434182990d620b7423b83f30a1253425edc04f175d29de26086c7057a418c9b1819f0f2e2cfa2dec2f900c636bca028daf0902013c2608b5b16be1b1c15e8b990db23e5c83193631b2236d4252819f03a216f42e185e11eee36a46be8aeb115a00942ab8165219a20fc8389647346653fc30799088eef12dc01b8023312e174c23e94ad0d875364c7588aa8ca341ac50542f9804619ac1a080630cb2194417c86c3019a1ddc25985d309024f249d1906d115a22bc13b881b10264504505815f02e630ec5ed824f2a6e017c5c88e1b1be60444019999c8eef096c6148777049e54dc4bb86c5184d1dde614866b0682302c3bb46c385f2120453b86c297b73c24ce58eba8d87018ca0286c28eef2bf478446c38982632c16393ed0d86034a17cc6510982008c335834100c61964363877717b6169425985d309024f2483688ad115622bc13b881b1fb6204c8a08a0b02e6300c52194610532092c17c936305ee032c2228439180e498478b4c038cb21b1ca318e1b1be61294d05921097b719446018bda984f120432c8e1b1c4e12944858fe9115a309c6f94c03980612043bb84c10cb21b1ca3180230cd60d0482984b727461304335834115fa145475f8f2f0bde177ca0b964102d239d2829cafd1c352f6e32899ae8eef1b1c26082bd20c64d8c0cf879709021ddc2e98555167d1dde0278b9900461ddc9d09141344a5bfc76247778902206c456890b335e1b647cb84a51e5d1946011866b0682018c32c804108fa19443bb84b30ba64f249d1906d115a09dc40d88952282282ca7b81730afe2f6c066825b1876414c5c88e171be6093cc8c897a98773864a9b8f0697b711f43bb8a77a79222b440d8a0b1156228c45988010966174c2aa804f14ee0b1c031825b27da418c06981bb326239c4740824f0d0529de3628bae8eef018c53b80cd1852096c3bb82770082130433583410cb230ec36287a528c62f6c5964c3b88fa49cc61d905388fa008c25b953713fa54e4ab38c092e7930ee70b8e271c06093c2ef94bc8eef3dcc0a0881b172222b43bb9a5298533c3ca9b8e2094ef018ca02847d09823c3cc6592730a0e0b1c361c04f20c6491c0cf94b91cf5194623e804100461b1c61486c30966174c2aa93c9274641b445688ab115e09dc40d88951fb6228c4099141141653dc22e8a7702be05cc272860b276a1a3c32894d928c267a4b9e46519c0637cc70c812f0ca25eb2614c47d0982196436394630082008c335834100c60c0c61484b7006e5c0cab38a43012e0a640cf8c3f26c61afc3d7862d028209dcb1280cb18764504505815f02e614542f78121282e08a421c8e729877206ca6688ad31b630ea0a0c03708fa008c8298141249930a623e8c031c4e242c93988ad1c06206c505919a8eef13043d286bd0c5211f4011866b06823dcc40e88970a2a4aac2f6845d23da22f437a860b0eed0c0e363804f0db20af45cc906303a26894af2881f10363fe445698db1d96178418146c388fa1b1c02084c118521b0c71084b7006e5c0cab394cd1d8a290c04b812f2282282c14c819f02be39ec9b18c2110e24faa361c47d0d8e008c0278b990d863b127cbc6c70982585259fc4b3167e133a2e0c4810d8e130432c804f057a2e6436c906326c607442e092611dc63e5c9c396771eed585615e8ff520c617049b155f3a7f6341a610c4451841576625b9a48aab708a4a0c82f6a97b17bc4b94303860643daa5cc169291b155c1245435894a682c2b6999494ef013c36382bd11d264c48314a6394c650d2533c5090b5d298e2418a668d071b1402784c10cb24fb4831951d093a067c10886830b6a298c3e08a76a8a7034c2fd897294cf013c2608b5114d2299c358951ca86b034ca08c48312dd42be0c590ae97672ecc14584a50d6a56d49e0c01708c94c6625284c10cd60d0432c94c525db129432c86c728c6432c143982f177e682c7e84afda9be120c0098afca4fb155c0b593c0a30f12dc7ed88a328a651c285ac16b20253f2e0b48248934741ac85a46c38bc24e7c0b7881f103643dc7fc88ad06070a1c181449d8b4a13240578fcf2a3a067c0e282110b6a1ed453186c30f8a522a1d5d4cd14150c0601b989683d306bc2e997a280c707a488181e9017a13243358f0300c66154639855f090e61947c081332416244412c836529ba163493d4063893a07a403181e5008602f418040639f96268c24e806303d202f406f8f31283e207c7fc918707563cca8c3c02b10fe13942438f81026603e4905961486034cc41804fcb80c636aa4d1c06323ea3c9224ec06303d2)))) (q (q (ReplayFast.packedGroup 6 0x491c06943d1a01227cc14c921c877b1294260865928c6682c930868d08ce118c009871108e618a419142f98ebe4d3c20f819f2f660ef20a0c2f9312605046be8063198a12044748da504b6680c1e88da908c2359c06686bf0d8a1bbc6da99db1b5d11865b084a90cd60d045118ff487a336942409893095219ac1a08659004a1f846b38ff50dde154c6d784b329462ceca2688b3115622bc30588671002228c409922d0d7a017c6da81110bb20f446d3971f04ee0b64a1282990d0636421e8d22d1b6a1394254865931de09dc34a977d2e21050617c84c100c619640a084611a2a0f442838d19165219ac1a091170c2e18648078ff687a312cc1e8450788f6009c0308b3b04ee09e4305971f1a2d118603184c10cd60d047f0846125da3462230c0630cd60d041818cdd312633c47f08d1702ce4ffc40c901307a31bbc68f414185f2624c26080630cb20f4412d81410a0e03343ab84610dde30a2230c277090219ac1a084b309a222b4455881b1fb645040af87d918765c7c59f824f2a6e25bc70d8b9108c12cfe738949f1c2d1f6613c81671ce11d5e24080230cd60d04a3a8bcb172212cc8298e208a0f12040119893095219ac1a08f031fea1bbc2a985610abe1d5c362850704ee1f643c495ef1e1239d47948f2f049e58f42598bc70bb23afc45988ab058e200445186828fb319ac1a095bd3139141e24080230cd60d04ade85068eaf12a47fa855f0ac21bbc781866b06821af498b850704ee2cd41d44507b0b23ca20a0c06305f20f4412d84813126130432c8507019a1d5c362814104ee1f643c4937718d2642c71388ad1c062f1cb188e208fb309dc2548c3b34aa09e4b108c0b0f061f647fb41418902008c0a08bcb09661bbc7104757890212a493b8c3b0d7e39c470b81670282483487b46bf849e25da283c481004619ac1a08659009e3c0c37786bf0d8a1d5c3c4850704ee5c7c30598ad167641c444e84b33292208c78796011385141e24080231ee6519c5e5881b09ca12cc4568f0f1e8e0b1c26a8f7727da418c2e88507040e16723abc6ef0902008c26084a90cd60d0432c875704ee4d1c53184b3178e176459d944d115a590430584e518d2057c92086290c12520411e93ca94c73c3c13c8f1c8eaf12040118f731796208425988671e1e632c78e98ef1e8d1afe3778f03098212a432c86bd0c1662b444e8823293209dc34999fb0c5249021e8c4c10d7e09dc7f086c7095260bcc7e83d08d7f130432c86c728c619ac1a083031ee6206440d8fdb115a2cfc377875714860a6435f862914c51d5e240866b068238845e387571c4d2cfe59f866b06820c0cc498e1b1cea527cccf4b3f8cd60d041818fe10d8e1204c4984c10952196422a8b3f04ee5fd490887830c161884c5690f70bfe224c35f8fdb0532290c6f981671c312cfe335834106063f8424098931ee6050440d8df31c3222b40b392f11c4e1bbc5e38e2094ef06a40b6926694c71304254865901fa490c30c900e944715842af95bc91d3127417c4757a45a186430b900f18e51af678184c10cb24364921449d8dde2f42181c4c10cb21b1ca3184a9009e5f7415e8ff511d218a4831855f12224904921910d0e121a4c17585f330c10be603182f9093a018c17c8cc5060634542608d1d004e1af468f875719ba5764681847b0ba6009c259812f165219ac1a08659294241bc456827704f2206c68b944d2802062c2728cf101ee0c7c92247578ba612cc013865900c2590413b827902d2345cc8b8cf08d7b331468a940519ba12dca51806108f649cc45682791a06206c68b940133650c0e181849da39a3462181c6c70982331468e80270606127466e95d91a0611ec2e985550966009c32c94a120da22b44558277103622548c38b7d08ba067c67885c18c164ed48d4449d8aaa174c23d8a768607331401384c11a3a19ac1a086591a3e0c0c66e851508f65c0c6819021025e17bc678816916fa57dc40d84e5115a152c4858d2514461e9461f93850e6a1af40e198768607347c66280271a3a11ec18142f985f236b424e8e1f0b821d5c0318a631e4e4c642609a4694c71b1c79d8e1f006e12dc260865908fa0504bfb956704ee3b0c5218b67293e0a640cf8e7926c61afc3168a6310e21fea531c47d0d8e1e9c22282f704964b8c8de815f0c16556cd06868e8b830be424e8e1f1b5a17043abd5371e19170617c8c230cd60d042e08afd1e4d170636382f9093a387c01b84b71b5a008c26080630cb211f40a0956704ee290c04b8299033e1afc31696252a722cec065824b0c165d5c9da916a893b0be46d680230982018c32c804f09021704259875714c63c9c252926104b660742a99565179622cc4558277349a20044518bc5325a0b1c7a080d30bb21272531cdad0eae120402784b31b5a1964c0e94a300c254d44568277349a002c41f82c72a0a39b4c108e79033e0de4a9547578b4a120402780230982196436382bd1732418c9b18ec3033e1e5cb1e85db2b5e2cfc73c88ad0aa622549308f2708ba697cbd6860b11f221c22e0c2f900c63ceca0282f91e7612046d685c1057a1b649bc90631e823b0c0e88f771cf216f6456881b29650be603182f90b7a359c3ab8a631b4a03345ed8da91807096c127848128212f6e2e984b7004a11f4a5688af1026680ca304a6389822d8433583410cb2) (q (ReplayFast.packedGroup 6 0x13cc6424c3f8bea04dc99d855098771b7c375878e9853071c8d343a1883a0e82613c7250e9a1bd427084dd0a992f1e1ff90be907301242438838978b2f1c5928bc52ed63bba611c8612e92382a605cc0b1c7e3b940d08e9a9817218470481a31bf1301e26080490ec6121c90595e095e35f2457847578eae1ebc2e74bdb8982482cc2b8ac497a334fc8a08dce978f024cbec8ef4978b17742ea8eec964b179459285d91ded2e667c385d51f112e4629b847097171014b2c4b898ba637b25bcc50911b12cfe59f85d50bbe3d8a59fcf690bb23d8258dd05b0bb659ca568cad113552be64db89bb0f7a26e257bcaf515e61f045614ad193761efc4dc4ac5a56e4d0c1a74ab58432034a556c99713260e6c4dc4a23932e653c4dc4a07932e26dc3e289ba8f9326e44db87c9132d0e8655a8aad07422b4207ed20b01f90e56cf18ac3072a2aca4fccf5902e636da4c7c02723fd262632c8f18930b13043ab965892fb286c4f982d5140d25ee1e796e91f1d25e64bd897d12f123a623b852b08e51f6628180f68597073c16547b595f2512457b87c115891d8e3948b1a8eb3107456146d9809e1b645a843ad930a263c1cd83ad13111b1e3638f188eaf103420486c08ddf1c4481546c7adca69046eb46c59bae68a46ec4659890211ec69945c195ea2bc43e28ac28a4b27cc9598a2e879f120423d8d428607176c685410b8bb6174c76d40fd996a4adc88d409381263bf2031c10b06060f3c32c84c100c61494031810b06060f3c32c8841095a03f4363810b25220c0a1e7c2cf12ae1b12181c10b2526042c181810b2526042c1678957095a130414997f50e8a484407e83cf0b824bb4d0b4525852a27ecd1c8b5d0f12004c00b929101a2470c358847308ee1494b6746d98a4a11da363c561095a0a34c0f8bef002e03440c8928e8d8b12b407e84c10dde196436382932fea518c5c592410c5221ba35fc0250fc11af62f08bc8879f12b432c84c509426494363829328c60f3a304c0372fed1706085855f85260ef2283d111320912760278b510a5611da231c1c90f5e1722181c30300c665c2045c02f095a42145c4808a879f55241e743d1851a58e21e7c691207643221dec02f02fa4212181d6a1021505062f094aa8217018c0a08dab1a361304011810b312639dc1818e1d006e0ef43c483cf07a2307c03f93ff1e4a157c7fb43cf90323f6c97a9a34877b018c0a08d1b0606387401b83bd1b563c2c08598931cee008c78c8b7910323f6c3779a34860705046d5810b312639dc18183cf07a30584b008ec0879f042c0a0866b30aa0f3c2838f24879f042c2548ff50aa6050403183bd340e36ac68d98931cee11fc7fe82488607050403183bd0216681c6d58d1b1e16624c73b80231e322de40b3827910420c0c4338f2531de11fc9788f38877b1274085c14102164734792410b8282018c08583bd0cb20f3c70e80cd1a3600dc6d58f0b1e62008c60f866b30aa681c12d86bf08fe45cc40892e30afe206c0b4897b1ee639dc3c2827724890f3e0a08dab00c6346c0858f310982681c23f83cf27fe206440e8fd9102642a400582c720c611840cf94331ced0f3e0a08dab009e3cc40b781691d8239dc15bc1bb1cd9042e1de81411e6236ac0318d1b0982307c33598550cb20a440858f25094a4844a6297f534160adc70e803715fa689a15bc6c709820af47cb906326c6056e20693d48217018c0a08d1b08fe05040858e1d00c6346c1de82910d8e36ac7988023183e19acc2a83d102be05bc0b48ec11cee10e406f90211fda3ccc25d846304960bdc14c82b721f2209c44a845d29ea182c27293b50d1e056c1e7812101ed118e01b89f926a2067c2e043d182820ef414886c71b563cc460f866b30aa19649ff90f7103e182c7fc88f90d1e3ce43aa87850ee64374799851525561bd4314860900365202085c3bd05221b1c0a08f310982018c68d8dab183e19acc2a82bd2fba042c83193630c523b0423f840d02de43dc305868f0f0a1dccb8b8ca2877b05046d58f3100c6346c0118f1902e61af4785827900f2208440c881d10ce3f6c40984631e4a681cc778f390d8a0f4470e83bd28c10f460a08dab00c6346c0118f0b00f220844338f1904f2681cc778f390d8a096c25284c1009e0f42231c1411e6236ac78c817300c6346c01186bd00f2207440984631c3a1afe68d9a0708fe5182231c1411e6236ac78c817300c6346c35e8f0b004601e4410886704f2013cd03825b31de3ce4362846312911af60a084c10cd6615435e92ed1e490ef603181411a3600dc60f866b30aa11e41de8afd34691af60a08f311b563c640b980631a36008c35e8079103a225c4098e1d0d8e11fca3092a108ba53d412581110c16139414382b3229a0bdc347888929851af636381411b5605cc0318d1b0046130460c8c1d009e0af45cc8fcf26c63b040cf879700f2206440f88a310a63fe49a78f390db23ccc2aa95230bae480c3ac87630b6607f40ff850909ae040c1d894b10a1a473423c88bf1e4a609c30788d08d0700d423b455f84ee2734af7450789523fd42af85611e0656f2181c4a92bba018c18184a91fea157c2b08f0301a6141c21495bc8a0f1304d2c86ef09520b1c2834303859e255c18145078982418c9b181c50f69118e73680d3040e27ca1e8d5dd07a2034a230c04f27da) (ReplayFast.packedGroup 6 0x228c7ed88b311ea22b440d879909521eec0318305053e3fac8239167000209dc3268b2f0d226274305873d08f22cea1fac57f0f32176425487bb1e12369470b802707ea5d3a2bfc5d91e2636cc7968e25004e5d3c212c27704f22cd4790421f80c6087c2128f45096a36bc79d80270bbe590410e81691e3a0e5473d4425843e12cc2ec84251ace387c0139641043a05a470c83951be5109610987bb043e15fc3cc84b30bb207940318305084a0a7c26988b3115623d44538fdb266a3fac9418001007e18cc6d68d7d2b1a0e546d346338362067c2ec8425276e1c7c3cc84b30f760104b20974f02be09dc13c812b0c66486c6e387fb1ce518ce0f28af51376276411183f315a5181e243873c884b12cc7868da5004e59040b48b0b1ce10c1606689ab13761edc90d9429120e201c54483ed04ae264c4cb8aad130e258c4bb82d5060a0d6421282a103623024303457f80c615fa318cf6d1616692c746457f986a12cc2ec8db31e7e389461c8777004e348cb208169161639fa10fcf2900c6543c10990411e5a134c45588a31fb6087c45643958516197cb9b421fa19a3c2410f8e1b266a506c0cf95711ce9084e10980c51275084e1098395338d14e65a98f7287eb09dc5db977e86eb0dd426943a3b05a1ec44838caa872b12a43c48193052243248f04375ac825d3c45983b7075e62e217fc75f190908ee0318f36844314dc5744213a2f2084a10ec5df34a1084e3dd82cf12ae084c10e840f0476018c2bf822108f6135445688b3115e206c44a88a710260bfc6b38da7198a36cc6d78dad004a5184b0687990ebe18fc3e742ffa9324ffcc5682770c161a3c3aa87d105fe05cc79d87991e7d0bfe78e87991e41087616789570f76084c10e823b9e3208ec68d8f331b563cc401281730ebe622211dcf871b962e647c4875f0aaa416c642421d8f76018c10e823b0f8e1f2211dc21d0f76018c11d87b70f620d1481286eb279e18bc318423b843a1eec167895700c6084c58285c1044211ec3e2852b1876682432f8287242a414c7e382e1269611da110c57f2a1e134c45690cd043f3c5c7948f27333636a210ec0630f7640ac10e8a23207e5d1210ec0630f7640ac167895704261c34391857f0cd6087410f903d0e0e40b493a878f06720d441ba86eb0e9218bc1108273003a005c07981e504360e5411d42218f761c1c3c78749207e1c3413b868b0d121d1425884d3115a206ca4c822105fe150431942ff8f86369a110c21b072a369a10fcaf70a8211ec10f421d80c61eec81582cf12ae084c386872b0afe543c26988ad1166206c86688a7043a0a1c32f82210eaa1c1c3e7878f0e920e7478e87991efd088603187bb20562bdc401868f0d261504296870927c217fc237421d82be086c5e88af715ea1d543cc99051f29084e031821d120e10e417f85c1140e086c109822107450ed607f83f287470a443c280630cbe318cb8885371cd65da493782430c790bfe21c8291043a40c4816903f06ea0bfc1d1821d052210e481683752062062c1f08229070a41da1d1c53934b908ee5618a9715ea0fd4212888d10b60a0210ec21d052a200c86492a4843b018c1d19429043a08ec1da870b0f7a2be411189188f7b083c607470b819a180e12d9a0712ed0ed60319429076a2be41118af10aff1764216c5df1e750ed62528c0f0e1618648ce43a380c6087411d83a32056288c0668723094a10b4107927530e10e8e03187c9160a03343db802d068a0cdc12c8838847712941488ab6843f2b8c55f87c115c90876031821d076a1f24a148af8843b08741d18063076a0a2c34793cf0f622c1410f842b2cfe56d411d8f80876b0e8c1da421d8746018c066825b076a1f24a14821d12f22534c0e89b90f7a15fc4d043b58516018c34787090c42412c301860106720cdcc5143a380c60a4421c868f279e1ec458290312bf10e7e565845715810e761ce8a01150e0e7c545439d873a0ed41d18aaa873b284c1ce8a0c8f8f241c50347c3944e2ae41cf8ab28b8317043e187cd0f8e2c1a3e1c5c115a61f0c567505b8046009c69d4ae18bbe416c8ff848b15c1416e01180271a66317cc838d4095c3177cb2047c5957e2b843e28ae4a0a70bdc9fc8630a083177c2ec8f90a05f1d8cb1f84768f7b26e44dd87bd0f7e26dc29c89aa85ab25dc4cb82d5130d39ae170902e945f39ac517502b8f6e1ec419b86dd20952b46296854108e1087610c821d15a114462f6851083973c0c0e546bd8ae21af2437c49b10dd405613c952e8733155c1cc500f80ee67f27c1c47d32d920a62f98828920701dc83346ed82ea495a0dac1b512051b9637686e498cb3e0c6324c29898e30a2592c7bb16491bbe39286ee9ffb01448fe4b2d897e2cb249dc93b25993fd62b092d29fdb1ca48914f7d893e607a450c4a922010d0e25f8342893b130c24e44fb895213ea107c48931a9041e107810681cb159407243c987923df2418c4fd29051cf625c873c8e431c8445046b580e620c2184d6e70d69036e18480da95fb2bf480a450b8e42142a7f0c5ef2a35240e0cc890290cb09e44324c3788fe30da3a9c47b2a591b9637287529f2f018c8684efd896a58ca5fcc06324bd1c6e38d8bf8861f01cc1874ded890a410228ed1e903c50396072851c9947530c07b9a610339042e78e810b1e3132160b991fe98e7))) (q (q (ReplayFast.packedGroup 6 0x5904456816d10363c1c2c094988fa302442ec8063017a1f3c3e8463d8986013c3cc84b30bb218f23e8c02709661f4438d964102da6734ba88f828fa3009c688847d0d1267c459d46c58afe084c25985d900c61b147af87c98f321f22362c4b30bb2022403180bd0d8a1f3e3cc84b30bb21f2602784c309a618f6455863d2a3e228c14c862720c650f423b46c59dd232046a080232c8205b47bf81b5852206d22bfc213011215fc3628799095201dc25985d90f76018c26988ad1036526413b8bb70eef26ec065848708f62b9238dc291004e134cb2088ad02be225438d46c58112084c362857e8e0f06a4bd446c589661764044985b1d7e134c45588b51fb6228c42a86c51c6a05b4933819f2162302a362d5d5283629dccfa8d328aff12cc2ec80630d8a009c2bf8e3318ba3b5cb20974f02da09dc0da8f068aff009c25985d900c61c1c2699641115a22ac0af816d02c2206c44a8fdb293209dc38d8e391d2a57543fe857e8e373004ad196e08e0f009c709974f04ee11ec97e8b3a8d8b12cc7748e431902134cbf981a9168200040b6974f1efe160613b81b48aff33ac69c842d94ee05b499b439590364ffa109c5d901121eec03185fb04260b6e3cc823b95ea50a4483821fa056619a109c4b30bb202240318213072a009c10f8f6d33563b5a10fc0270966176405e821f2c8231940b781610475087e01385d9043e0b6a1cacee91ebe3e5405e816f1a82008cb2042db98ca176477d8edf0aaa1d7c8ff423b836e3ac210fc291004e12cc77d8d1108fa52b4b1488ad0c16206c9da93fb3449084e0448063043e084a110c0cf1355087e031847b1d9249cc79f421389663ba47218f952a2a06a40b78b40815720dcba6408984423ccc044821311ae022411080ab347636ba055c2210426018c10f8f1d0156107413c8f292932208440d8867115a0b6c14c96191d6e059c02784c3313e487450d40ab9e3a160411d8395015602f478740ab815634b21cac47d279a22b4383881b02ce450210fd85b01130884109821f01120e547c48fa31bb2009cc488f1d02e602ac7b1827900fe2084440901506f268c21cac213043e02241108daf00c6084c110821f072a06ec2168f1d0afe30f40558f6904f22fb47c28d4e8aff009c2ef875f02e6087424591fe885b084cc48821e872b02246e78f91072a3c74bf58f5b2b0a41ac362421f84423ccc110821300c610b42bf871b043e378238dc57f0eee087c78e91430e3636223bbc9591bd51c6e2ab99068b0302ac7ad457f9e3a1eec03b91430afe107413c807d1042206c43388ad05b60a6436280270b0259b4a83847d184a02ec9f646c5aa1e57fc7c8457f9e3a15fc11d86c501563da2383c0ab1d111b1625a8027043915fe03b91431e3a3d6c7c880bd0ebe2b82216c22104265a6c6d782132d360884031857f004e1b1425a842d2c8239ec0b48f3a8d8b009c3dd80631f723adc2ef855702d2013c261865f0516646c8ff87b70eaa062c5178ad1144d1606c6d8fb88aff3e6c7c88e9b171e05a4456881b03162f4405d894c876f05a4b2043a1b36a3c3a11dc0ab1ee10886110823b0afe0edc3dd80630b023c641d08f19083a1e6456989bb0422536a2c0d85b044315fc1db82211e321074383823b059e1e6410987bb00c61c6c0448dd70d8a1554ac6875f123e4334ba6858102be1394d18812f01ee101c2248ad28e371e6438d821f1bad1c6e78c85d52b1a247c866974d12b21b1a110c707076e08ec109969b1b960e54229969b1bae15545b987bb0d8a2db45b7879900c6361432f828b32365af43db812113b22bd40f2804f09861274a8e8ad10c4e0a6458388f121b60d8428486550cae20d4a58871b04411c1e11d857f076e084c3e487770e0e3c621d0c7b7243650a43d88907066e1b7419083a08eef624479887990f76018c2ea865f0516646c3db8af50eee688c51947c9847615fc1db87991f0e2e643e48f192b1a666c866891e8f930edc3e483950f9b05a474b47c984761e6410987bb00c6197c145991b0f6e28cc57a8777843626ea2bfc3b70afe3c2a31ec4c3009e176425c8799116622aca8f88f51146189c8b384770922299a1dbc2130f76018c1db87b7100e071483143b78476084c2ec879915ea541ca8f862709390ebe1db83af0fa108ee11d863d0426018c3bb8f2d0bb212cc3e4821f1b651f2626988ad103652643e3c2791e411f0e0b9998c8eef616c03182130bb212cc796969b1b661ddc691878f8176413a3bbc4d3115a206ca4c8277112a009cb20847d08ba182c9da8f3f02d2323473f468988fa41ba31ec0631e2615fe0558212843f02dc49d4213843e3ccc652821f0c7a084c34487771c3a0a7cc2d8f19083a36ac13c857e8f0b1edc40394908eef1a24109821f1c3a1a2c78c8dab0e0f3fec798468b9b563cc41ca9a4b1ced1a2610f8f248427084c10f8f0a8c7b087c11d4633aeba3aa210fc213043e0a3449d80c10115181e012847d326a2cea182c4ad051a197c7f8869330421d2481d421f860a36bc109821f060a018c7a28f0f1c420a7c794985b1e3a298c20e857fa27252621facaf528522b0a182c06304261eec10f857f0f3212cc2ec81e507ea18cc6b38305053e134c45988ab11ea228c30346338966176426988ad103618cc70d94990cbe09dc5979a548c6712cc2ec84d31156) (ReplayFast.packedGroup 6 0x3e9c3cc8ac921ca391c0d49579149110963dd80631e32107c2ee842502e21a5c0318d4b03ce439472643c586ce02e405581551e32107c04487bb0bf6177403184250bba018c7d38ddd0aaa05c43af898e86cf02ac79241e78352575495e926682ab02ac05c80890f7617ec1b380630a5a05543cc85dd0f0a2bd20aac5dd00c63e9c7b38555252637740b78159283e1d5440f88532d0668b45ba8ea9033e04440bf80df2e12079c0aa83c5219114b62ee87bb1eae3e3421184258f320fd21b3c0890f7617ec05c85dd0156018c14882150f323e9c7c68367252637721b3c5550f321774013816f144e0d9c72680bd1a964e848ff881f0f82214c0bf81ff03463aa21b3d7fd02fe3aa210ac7bb07ea2bd42078907100e619caca82f683db43546114159804e53a205cc0891d8202ae04487bb00c6028405582cf02b212b405c8423042a1e640f685fb06ce68e4372982d067a0d242278ad286cf11342124215815602e40ac82cf0bb202243dd821506ce041426184ad0cbe0a342c58692820b041420a4367815602e40ac82cf0bb202243dd85fb05f74a4c20a4215815602e42118159059e176404487bb00c608542fd859f089a265c0688029178622d442a9953034606a4c718dfe842b018c20a89ab1586034483082fb2b12291c0d181a91bfd02e62ec821501720d9a1d1d82d0f621d342504367842a1e64044815901560b3c2ec80a10f76018c1b383a30bf6167c296841d1c0e0a7c4848d07090e541c2d6c8b3115623d4451873c8a5b0b3c22684ad084b2b4c1468bb6874712b43dd83f515ea4f4420e8bb7053e0a547034367859e02243dd80631c122f8c14f93d10bf61b942268f4f15a6201c55142158112056405582cf0966176405087bb00c63ba45ff821506ce1b942268edf083a265c05a86071a210d9e03185fb126e3bec2618453095a12cc26989ab027222b405a864d112a3444250988b29ee182c272868d25260d9cc76421580c62ffc25682cf0bb202843dd82150dca113476f841d1586265c06880290cbe0a3494782db8b2a1a4a10ac063059e1eec2fd9293089a1d6476f415981560b3c04487bb00c6056425482db084616b410a879930b611341cfc3a315a508565e188b510aa22b440d82cf0846085425485d90f76018c21284c30e0e616c2268dc9132e40e40698d8d090e158ca588abf094214b4291839f305a1a0458247078f760fd420a8ac30f2e1e24abf8af11b1a0dbc0d1844f07fe291a212c425293116b604480ab059e056403182db0846085479685818c7a2f0a27ac4f5094108562ec87bb00c60884067899720c21134a1482150f122be44dd89630a5a16b44d442db8966176416d85810d8a02e46d046c5a81a270a2c0c5d901723ba216dc2cf096617643dd80cf05b6134c456881b138636846b2837f8f320a7c4dd8807130d0b6e6cb8e091dd20fa414f898b2a0d056605582cf0bb202243dd80630bf608840ac8bc303da22b43cc881b1e5a36cc109d41f1e7d05662ec8ec9017318f4a8340ab8112084c05580b9302e1eec0318dc11b261e640f687cf1b2635a40678706817305648728089042602ac05c815906fe1f3c16d437f80c61f3c6d04159815663dc05c80ab042602240ac41ed8bb21eec1bf4159850e1eec031815909522edc3cc877682b312cc2ec8da11aee134cbf981a9116a00dc42a8cd502b2372420f92670402057c0b1811132ca363401597c501be49c20accb85036902e605582130bb2022405087bb00c602e43cc85811b6e3b3462086c503da1b9422695e315a6486c5448a4102b2068c74146e5b472066c14a93a92dc11b1676680631c5206a42cf844d2bc610545208a890a7d167e5ae819b052a613c068458180c6084c05580b90f9e018c0448213015602e4c7b87990bb21eec6b68d970352616c6e2841f07ea15fe29f94291512290229fca4f2af22b4a16dc0910952018cce997311f050416254859e8173374cc7b8f5e8157084c2ec80890f76018c2fd80ab01720b6c20a83930a7e1e6457a83f50f6e486ca1487b1120e041229fd2931b81105622695e315850b6e03187cf1dad02e62ec87bb05b610542ec80b91b650b6e25985d90f925e920f6c5d90f7607b46db8ecd1ebe12b43cc8af507ea2edc14a95e283db17643dd81ed05b610563cc837f95ea0fd43db921b28521ec4483841f020b10542068ab90e72619c0828a4685b7374c05cc0b9135507b63dd8ee91b2e1e642568293176e2bd2055c5d90f7615fc16d80aa820b068c0f6837f13aa21ec29a853f11822bac0828ae6815712cc2ec80ab1eda37047198ed70352134c45a929310aa4d3c78340ab9d92176449c86e50d2e02ac36285808dcb12cc2ec84d311563f6c45690cd127224dc6f28d770fa2320c09c81a928e20a446c6864d2c0915fe2ec80a10f7615fc3cc8af50e4a1edc90d87b1100e103436e86eb148e302cb5b801d0dc91f466f2988d1b9102ae41a87d10d2e37946bb8dc9035205c4055934e906b12cc2ec94ad115a22ac8668fdb2baa3954c468e388fa312cc2ec8d3919aa354c675841f02e212b4149855500e606a4d1f81fe8d8b12cca5688ab1fb657549498d768b034a4c66a457f8966390c6e98f951dd23d7c0d486971a8244d44158853269e4a4c7bf4213896617640448063042615fc36287d10f9e009c62e8ed709a6)) (q (ReplayFast.packedGroup 6 0xd9e799836701a6120c4ce85358902347a237c4832b85113e4d1812c86cf3ccc01691631d8a36bc79d827d0bc20d9a226cdcf009635ca1fec27704f6614478e43f5853e192a1ecc7450a461fbc3a58c2709410f162f9971a86cf05bcac595df1042206c245848d20fe22b4a22943086a3193c14f84bd29262d8c31a86a4867b130404090c285f74cd416dc82f061d08ee24194b08447096cd038a8082ab12948fd41058f76055408287970f7a2bc210fcb0504462be20aac7bb047504163dd821f15ed02e68e680ab81563ccc19e81550f76022418282fb01721794082965105b50bee19e830502aa02243dd85fb0bca1eec17d433d8156022476242db895a197c14682db33090c160558f3302aa02243dd8305067a0d442b18367089a578c4cb88bb019d0d460558155060a0cf42f280890f76018c1a883671e3a1134af18415132e033c794836d1b12058c2618a1b0b1a3fda1b6c16d06dd0d9ec2d833c86a317947cd8deb1d6e52cc40d88ad2ca50cf604481550f7617ec18285e500c602ac1a8833d044210541e29781135622b4069881b02fe037c9af940b06ce36f46f09a1b089e0ff45e34367a83e3cea19ec5e50f7637ac7dc816f067a10521a8c0890f7617ec18285e502aa105404481550f7617ec18285e500c602ac1a88221127212d479483671b7a37846c4842334362e3c0b289ab07ea41844568a272e864dec1ec9591098642fc34d868f20162bba1a8cf9b1bd63ee423d9272860b02240aa80ab00c636747808ed31dca0fa40dac4b500c105560aa98f7015606d47994201897a4c320dac1550156022403181b506a217941828f1d083e0db4237853502be05b406f97212162067c30584b51e3a107c2f29781116a2154100811105de334405e802b2f8a49c2177c02505dd14d6055835100c605540da83051e3a0db42f2841f08de5e0445a8855102a07fa237cf1d1bd6009c0b680790afe207a1b6c41f0bca373c7cd9781116a21542cf4305859e255c3c48291161a3004b0f83051006197432d8fed0e4e57ac2374351836a0554055808900c636747808ee5004e12d410e815f01be5c843058b3b08fa4ac46864305859e255c148853e836b055416789570156022403181b50bca0c1478e841f06a20db429a816d02c6362229ac4b51e3a107c1b78d890a8a35cc05e8cd1050e14d22a2c5e50342250cbc0453596f6009423e944d1676139430593b524a61d9a1b7c02727010db66f58eb72966207c429937d033e0684b788e5a86a3107c2f28dcf1f362c0c9c09781004622d469f8855017a302c9be4305b0b60552177c47d167506d66ce8f011dca2fd473284b5036a174410a8f1d02ce0876b2493fe842b12a43c48291161a4324ca541b5804e1c6cce7964082ab02ac04487bb178a17ec0aa8697052606d43dd9293005e3c7498f841f15860b9418241b581121eec5e280ab00c63c047778ef71dca343425a847d25260ef478e927d1cc905560558f33043a055404487bb0bf62f140558063036a12d410a8f1d083e0fd429a8de116ee05c4513879b083e2b0c3dd97811356641c45688b505de0b942a990cd10aa29cc55386ed2e724d3c10186a1046e0d441b7836d09ca03fc577846d11862baa29ac16d2c82009c794421580c602243dd8bc50bf6055410e8291042a05fc51387970f7617ec5e289ab0a6a0b94b7a4535958617040f989d5026614d42a294b101950f166e78f9102de0cf60bf8a26843b055404487bb0bf62f1405580631b3a3c047778ef71dca009c25a89ab078a087419e8f1c878b121c1cfc47b15ad0cf60db80ca82ab02243dd85fb178a02ac0aa9143033a289a0aac063011202ac0aa87bb0bf62f14148833d1f123e8c6ec83b902de009c1cf87bb00c650a41488a2707b21a3cc538af0873f018c148821502de2b0c3e091fe867b06d425a833d06ce37846c481650aae320c6b980bd19a2009423e94ad167622b430590cd0f710d9e013938102de3ab219ecdcf1f223a6c0b78c83270238fc01180bd1a7d06d67cd8deb1f72009c9cf881b115a636a0aac7bb178a36747808eef1dee3b947328027096a0eda055c155302e02aa05cc789125e1b9439187bb067a0d24392844f160902ae0558089017205540da8367078a616c3dd95e3089a1e642548063073d0f1603183c51bb915fe429859e878b018c7b383c51d52108c64c8c970bba15fc13b9499103e214c2c58f190b3f20549be458bac3e4ea4371457f88461eec29f8f19089a09e4546453f89521e24b0f8187165e1a3ca85871524e90f16b419033296506d60aa98f702aa022405580b9036a14fc1e2852d8ac622ea1e2c28730b6018c78c83c50f32107c25485dd0f7615fc031852c8aff018c5db8ac9296e5bc229fc063015602e40aa81b50112616c78c83c50f32107c2ee87bb07ea15fc14384a900c62edc40a853e8aff018cc2d8f19078a1e643dd8a7b1846076c14384a9176e27942ca8ab6884b14243138474878b107c2ee8ddd02da4ffc40f885326fa067c0d190b11d5106d605c80ab0f7602240aa80631f1a1e640da8f19083e0f14212852db1ca1272212ce3b035215fa1e2c0ab01721eec2ee815500c63e343cc81b51e32107c1fa41b598e206d20aac0b90bba02243dd85fb02aa105405c80ab02aa3c6420f80890f7617ec2ee8063078a12b41498bb7084a) (ReplayFast.packedGroup 6 0x39f209dc53507ae07d4083870b0a761bcc6cf8de32a2a22ac45188b310ce155437384850092324c25998cf09862d4437885090d72589c6c5813b04ee323c1c28baf280d1c5627291128a770f5c79e81f50e1614d41eb81070ba600b438a80cf044214ec8f74715aa2a22b440d95851e3e22ac45185d30966633c2848ec72c4e6712385c53503ea0f5c64981070e16378ca8a88ab1fb6174c8248d75090a1c5478f90b51616362a38acdf10bf204dc4ea8b7f00aa0e4c21e84d7158637bc08e93348e171c2c79e44d78092446cc32851309ad1c2e2aa85d30966134c45688ab1036228cac28f1f00aa04dc7a586fb83ca17e421e8ac313aa047408b835b0b6a20142eec88f27c50c0601183008b5717e47a5453583ea0f5c29a8107096616ac78f85dd019a1bec38a870b09a622b4455881b1fb6561438d45dd87ae07d42d58535020e177478f84b309a622b440d873d1bc6354413c8f728e7b3c7cac28cd31be21ce62408723890617e456b45ab87ae16ac06687068e37367c66995d51ae91c566f18d512a6e394a385c5f913551c1e12d946d12ed1bee6f88d5f2a6e39822d5c53507ae041c0fa85ab0bbb034c25984d31156120c451955f133a15542408d508b57120c5a880330a02062c097846901ee17fc38b972e8a6b07d41eb81070ba63cf2001c003000e04e2221cfc90b564cd21ebca0f07ae00b498584430bba36b2221c5dd08860f5c0fa81070ae214d4379c0cf0de647ba29ac1070aaa07d42e983d7090a01242ee84b3319e2d4428486272a2a22ac451853532d636ca09dd8cf0a320a6478182d9049604ecb7e46f3819e00b4373853b044117761eb802d26160f5c08381f5088609f42ee86f3103601f4761816102da66fa379c8ad17863b0a2eec27d0966577ca8a88ad103601f4ac295e5328e3af2221c3d707b714042ee43d783ea041c1ed83d701a6110c2378cd68887034c49289270966120c2378cc30bb62f0c4d588ad115617cc4518ccf0aaa110ca16955f19aa193465f84c10352461a373c5db31f10f5e08381f507b6034c1eb827d0966120c4ce84811a26176caef92951aaa008498543d784fa26040508483052e11bc37391170be6670c3c0860b1356057c1eb95750bb60eec68846e78966340caef8d1c8607174c18143db87b636d41ed81f5020e349425986e68de352c4b4f90628ddf062c84e43db820e07d48b685f909061bbc13e8033025e4c242808551092a11a48c88b5108e6033400c83db13011bbe12d9a1514d229cc2e98481199d0f7ea8983de8a0f141c9e446e784fa0702340c48119c918de3fc87db0fed137e02484df09b6236c00f45a98bee064c21e86e324aa4fca0fac1f51e69169e37785508a7714ec9f4849522c1162e26084830bf24c24280812f241612642a888fb0af31cd456243d99e0623fc1ec44d78ede55d21efd575044752c4a8485130edd07d63409a0704b607d4083848307be56b47e69289238e1b9c37985ff0af218dc2fc87350a4e135c53884750b52169c95b8a35081a088a1efd16d03ea1a0479c9a0704b6120c0f58a55052e17e426b8f3107be29b438584c3009e2d445de858b289515e67d492651e321e443b28a7e87bf15ec2bc89f307be29fa372c1732a42452a371c5f70f02631a340c50103ea177683d8489005a119424a90a30bfe45d409b93f506ce1c5cd2e891889af096cd038a7287b3130c02794b116a22ef429185290bfe0f64c7441f59d821a042ee8455020e1b8cad684f904b6681c26b86e527621bc44e481f503f207bc4f98a65146a066c89946f18a6629c42d385a9150228d4206976c8dc71a0422a81070dc6140479885d70dcb096cd038a7309af29b429585430a8229c44e484d714f91b8e50a85dc8d43129c8b090f31fca01a2340d3690bb9180e0d493c48bbb177406986028c0f1ae423b45dda2c614042ee9161092a00b424284691fca31da2eec4850092458424a84710a3200b423490a30bfe615c24c80cf1f0204ccb04823f130a096491b8b0925ee0dac48c80f90bf654cc3f8921f20c5135e26b86fb15511706127825b12ed167e2aa816f0bae50c22a2c1110626437a29ac4b9114622942d891a12ee1110e327892725e50ff65e289aa86cf00b48b08469092a464485141f7a40e15420f5c27d1b55041e7878f33020e0d9c0f58f9903ee355a0f5c367020e15140f542ab807200ec1f882aa86cf3ccc083825b0a8a120c29a8a6886ab5a2c79441079e863ccc0838451090e177456c847b1e51041e0838355020e3d0c0169049026e12247108839049601248e28daf1e8e30ac5b185f91e8a1304905911b30ca428c12c8735088611b491487f6820f041c7a141f7809600943f08e58820f167c76281070b82012c69f824f03d7114412d85dd14f1041e1b3859f1e66601c22885dd13621a0430383fd1536020c51581eb03ea07dc52589d7020e2b2a303c5dd0c0d1a062ee8aed0c0e17cc7a34607890e2b6423d8e3f1f22612471f8f912bd2320c74d45dd8c263ca22cfc36726d2167c2e0c0d104b615144bb459f86ce16362418fcd25122d442c5c5ff238d1516c658d1e889b148c29489d486cf3d0c79983670a8a034c2c58dcf089a597c668458b84fa454c69f95372012572c71f454586ce3ccc2a28dcf0aff11ec537848713391516799836722a63ca229fc6f1222d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc413343499b2e2c0c76c42678eb212cc13385db30320c62133c4d3115a206c75f8da931863c5a073c0bb03f61bec79740e381c600a4035958702b601ac07191510956026409d8107318a039c0ed8c0b0fde28e404189e104ce0d247048e3502c637e21a4d8c522a212cc1a484d3115622d47ed8855266a3ba474f965d1efd0d268a885db17be3ba4c0c874084cf1994260916f08a2154c5258a833032176c5e191871155039e071806b22a2638a071c15b013201ac2b8813b0eb2177405080cf03f626041c987ef027a158c0c38267214e0e14990894d1326039c07181e106920fb4204837b1d22449c43e87750dee245c1d389b88fdf076c60589628bbb17743198f2e8eb309f46d446fb8bee10f452c46bfa9922064a2d415b8df60266025815b1c4602640ad87590d7e34823f2c02512391d660ad8f4b0132041c0ad806b0eb2121c2f9839f0bb63b1a3edc5db07ad1d667a59151096611ec6d8802700c25134b5d8c8e859b336c0d18cd882b7056c3ac804b0276096c228861314f2093c66e415b820e02643ac84b302b6184c1778d2482b704ec035809902b61d64255804b08a25a2c068861304b629e419e82cd0f7b0a7c3a9475980961d643de8e268faf092c7c047bd8eb202640ad806b020e012c09d87bd0bb6114430985f315d91f46ac398e325451ef68a88e028eb31d6404c815b00d6454408384b3307a3b2a3acc10700d602643ac815a8f37638c43080968eb345442f984b30c2611eca51934d115a22ac00088951fb6116404b84e527622182336c0372fe5056e0ad8a6f02765a2a0adc09900d6056c3ac804b0c6619b23acc15b0132041c02587590966454cb438cbe8eb3012c2ee806a8cdb454c6bc45dd8ffa65da2d5c5f7031a410c27e812f14be1f942a5822708624792297c0012479056e04c8107009601ac09d815b0eb107ee14b946b1301056e3fe81fb0c6614bc0fd839300aa04dc2d5866d1302272c51c8211151a0d6c0f29043022e056c40285dd154119b60fd8137208613f4c6b463389fa4fca0fdc29703f516ae0d791531b1d07eea35986903f628e2297c27d1b69026604c8f3485ab429c16a810926410b560f0958904ae0b5204cc107027601ac04c852e8aff11444ef45378976156c0b18cf52cb90b5620482d48a5f012c22886130c66638c0ed8c23149502663de806b22a202646ef802729de208483f827d0c2665ea18cc451052e2a6a04cc13b00d6184c228915103d62a6c14b93f309ca117c6d5406b827601ac04c8f2a826346b49c99506813301ac79e804b00d604ec0838099063204c427b852f19d22a0cc45452f8ba614bc0d497a308f61ddc4d59273317a150c29b95ed19a514be35f8d0e826301ac09d813132790f5ebf895068263041c09d806b1926026418c857f090e174c22881310bf60e7a098c4870ba612cc23d94a31d8e30cc56c88ab02623f6cc1884ca826306a47c0848700921304905911b2b660964427833706d6549c78f819509ae148c0984319820e026403583190ba616ac1eb411dab0a047218cc06b020e026424385d31e9617e41cf41eda5d257b204ccf3500d704ec3cd8f27020e07b43cd813b00d6026433695151166219c45685d304b6114468c824f12ee24a44958a7914e60344a1698190cde295416f80830632150c29794b08cdb00a4c028e1b2a2a22ac2aa84b30d6a3cb4243951511561304ad98ebe8133041c0f6879b027601ac04c866d0f93096c2288d19049e25dc53c80b7150519b60608927124a04e401495290f9102660f6879b00d66024083813b2a2a22ac2aa84b30d6a3f6c2e9825b1e5a114433284c11a32093c01b8a7914e624ac04c8593053219b43608f2f0fae29fa3e4c5d3135611444d8866d137217e43c8479b83da041c25987c90f3665ba3e4c13b0f361f2427b968a8f931e6c0f681070276174c228861315da622c2fc8d248f371e6c0f647c1990639fa0f6c13b03da3c9216dc45305b646b20f6c1ed0f7b04ecd03825b08a2184c53c41ed82763c94798804b00d604ec0f681068a8b114c3e041edb01215143de81ec8f830b6cc1847bdb012151422886131d8243540d481db149515160148f1904f61d943de8e0b08364f1442288830a8a308a3decf190c063b023dcc827013507b670590d503da076c6fd8165032a27823a5d0b7212a573237dc13b1e4901ae37d874b00d61e6e09d8785890e1144a27477788f6267237dc13b0df636a23b3da611b051bee3a5806b020e04ec793827d00aa12cc2e985552a2a577c45688ab1d7e3cbc40d88a30256561437d8f168e9704ec3a58759a0ae5a2a3a5c13b1b52041c09d806b09661d2c2e98f268e974a5439ec0231a311c2e2e984b3135617e461b8cd680d736ac083813b0e163c94025806b0c6729bcb45406b9e62184c0f59499104241fc97d845f09ca1ffc23c8819009200ac09592352c1e01ac10d86331c39086e260920b223611cc12c836506e603dc10d846c8887110c35a470b82761c2a38dc4c133a914ee2fc853a8e17681c12d84511e4a415c30989748e0f12ec180453b82ea089a1ebc25b28da29ca09dca0f0276458c29d83d701a61c1a29dc3d7027613e488b84830bea1c1c0668b510bfe464497b8551042e167229ac5d30bb63be20fad515115a22ac7a48e2310363f6c14f93352b0a222c0cf8f1f25b2) (q (ReplayFast.packedGroup 6 0xe9c03580651e2a08fc1b3443783525e8a1b3c0d3078a0d9c21b848309ae570c69544378906570c682436786ce12cc26b85a686cf3b347688d05004e11f41ef423f876e0e9c083806b00ca3c544ab99a10c66088e24394b10a322d4478191f30a02651c7c0849920f608fc1b39609044623ec12c81dd086e1aec831463380963b3426b83c51eb1135e0b785db0966577cb208003b31a19c400143df8c2658a21dbc4d7020e0e9c259806b00ca3c542d483b71b76174c31b8db7090616a46dd85d30aaa17e421e89570dc60f7c49b86328dc7174c06689aa8c6f30dc66345a9a7e61b8c04c8bbd0b52013c06643b780ca3c542fc806b076e1776241818b261200cc0978501213a125423485510032464423943b780ca3c542fc84d700d610f408383b7074d169e8628f58876f12cc0c5812f07da08a482b80cd0376349c7ac8e830046174c1db44d7820e0e9c035806512ae3c542d385dd22c641242428dbb1ad215542e9807316ca10f42fc84d70c6724e465b8dc08bbb169c4ab8db7009635a4039804916ca10f42fc848709ae370432785dd02774fcc09d86e28bbb36dc2298dbb08f65efa2d3c5a701321b8c9f980491779169e1ed895700e210f425985f9090e544c26b90c51ebe3d642aa85d306a10fb609796be874f0194785413b977a026624a849b2b3101ae0328f15020e01ac04c813b074e0fb40698da528f6665a1f6cf0722c636dc1f68ecc874f0e9c04c813b0b4e36944ab947b042f128c2fb84f90906445cc428ff5052e26040668b510bfe46449cd821731d1169e2598db71a4e51ec0e043a78132458c1d345798e4e11d21d3cdb728f60e9c05d9996874f36dc04c8f071c521afc02a8571337904ee04c916d1ead02661d3813b0af2364c7838dbb02e2026478345799e0e0cf476883edaf36630a1d3c3a71b4a12cc783947b067a3d640e08d2b209238b4783833d0d7e2c2c74343a79eae36e47838f611892255c1d390491a52008c8f3858b1ecd0e9e6dc8f071ec205cc3b2947b00fa207c7fc95b909ca208483f83a71a52033414b9a0512cd0e9e8aa907a80d70194083804b00d60e9c1a48d931ad20f3e259983c874f012c5378db91c563b3ca3d81a90a72413c694406b80ca041c03583491b490c66309831883c711f48ad406b820e01946dc947b1e2a01aca4c881d112e078c8738d2883c73c1c0258e2b1b721afc742817b28f617dc0249499104241fc62489570c2623f4b22845f08f23d9c272911b0b3a144cc32956080d70194083806b02763c1c1a48d931b7605c404c413b9e0e3d846dc8ecf0aaa51ec2eb86e480d7012c0328f15020e01ac0f1813b1e0e0d246b48dbb1afe174c85a88c728450d2625990c4867b51ec16ac5550ba61b920f1c10700ca01ac82b81e30e1636ea0f1c4b31e0e51ec5f6815b1a55066e3b281730a0d04ee0358455095e012c78389570276066cc578e2d140635a20cdc07308a63c1c09d819b0c9e04e4b588dba83373db46e0815b8eca1f0a09dc665098245bca31856b0ada01242fc8137090e619488d920b0646146480c872f21c2169c3fc40998eca6632035c04b08a63c1c7b08db91c5615543b28173004e51ec25d807f1032207c4118fdb1fb23fe4187914b0b0e3d9c2e884e500d63a1447b81af0286002c1bc9115013901ae0978f0702e6310c62381e502ea583ca6b8d290aa211e4a65406582760264795806b033655ac0f18065027602640ad810700d6066c1028b5905aa0cf47758ea11e46176ccab8bc2867b3afc0cb84ab178622d442a88ab1146176c78184b30be64e6c49b84c3009e44242a98baf06a23dfc81c8e9e85ab066cb28806a8587158c25584c32212332a102c0d12021078e035819b013204ec0f18f2f0bee1e0421e87f5095656640c882890102486ca2f41e382760264797813b00ca0264035819b0956631468c833d0f92504c796419b80ca0264035813b020e056c0cd80d303c637546cb85db33d5078e083813b00d60264032815b0336078c06984b30986013c48d820521d60434a5884790e7a664a102c065033601ac069837103f5078e06987ef05aa07ea0cdc15b020e12cc032809900d604ec0cd86331a863754011827d03c5066e0ad81070966019404c813b13fe066c6a18dd50046078e1e78bca83370d2409d809903c6056c083806b040a066c6e98d830ab601d44ff84b305850d4649c8cb68587410c3aa93bd052e24b2102c06b069204ec04c81e302b6041c03285f713fe12cc0cd835102be67cc03e84791042219c47a82c312364fb45a882050532189c49e82d90c96626a161c4791e062ad410384c316a2418c31382470c6e0a64161864b18fe15e21a8c1fb0bee0a5c82184fd29b64a049d78a6a8693078c46b806a83c7056c032809900d604ec08380cd06920d440f18d431baa3a84722837babae04b20f1c1930bee1e0421e822b2d6a1fd420681e286a3033425985a91a863754722812d10323f6c99290a68693019406681fa84cf23d41a8419b858e4ce445c40e780fa0d24071c16116063a3a032c15b013201ac09d810701c6039c05a84ab22a2489c8a7983302be066c13b95dd016a249449382670bb62f0c45988b510ce2154261806484cf12cc7328ee90ab660649a240e781c6056c04c806b0276041c07382671d7e2f0c456881b1b52508473a426781ce) (ReplayFast.packedGroup 6 0x9c3ad8169247e2a9451885d50c9e1e2c72499251c9918c65f88e1c8c1362c46b745ab9f02410c4368b2086a33cd408e9331026e1eec5858f81049616a40c58219136a0f9425783511b9637646c28dd708a615540d7875b03d64cc46ec84bb16e6121c0248073277a4dcc6ee82990982446cc3286652186144c87186f486a3092c048827d16c60d421f2c18b026e086401585f509fa1cda1a8c35100fa52643e68f8686a3092c24393310092208440c886706a20b7c16c84c122366194905840f05321d8c28985190dea43f436088710f5a1d0c58483e48b532c2c08e84870f763c643ae85a90bea2c848188cb28b53047478c841d0f761e4436385a9129a26e40c587908b53270451845118c26193c43943a781820e9a21bc43508560d3a1dbc16913ee001482643678486007a08ed3310239099e1338820863f144487e4219863e1f6208ec06b023a030449d4217896e5d0208ec06b23ea047424397fb00d5047608e8db5023a121c03580631616085c79780271e9a086425a85d12e26590210ccf47073e174c7a04217890e2eb408e8f1500d63e3c7d78e4f0d16088a08ec5f9090e01ac1db811d042e36dc6de847b15ae174cbfd8dba842f121cbfd83b70bf2018c2438bad1616085c6e68dd31b9e360cc598d6c842f5e0c10b8daf073e528c2e988ab1ae2361c7ed928a842f37ac6f285d3073d04760358487023a5fec2fc806306ce0edc2fc8f07042e27e47ad8f590ba6289c243904f175a2c2c103947f148d085e1db85f900c6009c24381371f022eb4125847b042e12d4b0c960d17965134459860b04ee139440092150aa25504395948a842f38cc3188f70823b01ac2fc806306ce01ac24397fb00d60edc2fc8487175a01ac0318217026e01547c0904f1616092c21b851d023a38fc10c8f1c8a3b13c47bc81671d3113c60b99898823b04747bc8e3d043309e4a98411d8ba654544ea8a27115a0864103881b158604745234437aa1e390c74f8f9b1f2a321cbf2421780c6121c5858431096a085c25a839f00c2174cd264431804e321c03c881b115a0994a548e5a876f17e403183b71eae0d9c7b184872ff63c646dc84871ec205cc5d68e2b1616534c74243b78bf2018c1db8dd906ce121cbfd83f9890e2eb46ee84b91ade0a7c6eb8f191f022c2c12586c71b0a42d40d78fd710c64dcc00582dd072e68821dbc5f900c60edc1b384872ff63c6413c8f8d1f0e05cc2438f81175a092ca988e3a876f121cbfd85f900c6088c1b3c43d0efe1fe43fa872f24360a2cb1a868e86a339347548fa72eba3eb2117c43d0bf2121c09b8f8103162eb4585825920e608a2111cf1904f2009c24380631f022eb4585824b0d8e01ec40c82232a623872111ce4d1d523e9c85a8fac842f695c78e406b80ca01ac788413b845e10c41b34107820e01940358f651e2a36fc09d8ed5042e088c69780d32c7a3a2c16185f309f2538c647999685873d942ed89ef086e3d72111cf651daa176c8b18f5d14de17cc243847b1335085e032806b1eca36fc09d8ed5020e176c2598f6b0aaa085c69780d327424e8c180881908f25ddc718421780ca01ac09d804912ae3c5411f8f5d0a02413c7c0813320f6033c111913f194504ee03580651e2a041c16189570276458c2d48c8f042d04ee7b285f71b7e12cc4f78f5d012204ec69790570b5216ac6df802702f6078c40d8c8f1ee504ee7ae804902763c1c58596371d150b0e08380651e2a01ac1618f651ed6174c1ed87391a5d0b0e7b28f6b0ba607946df8c5518ae27bc7ae812f0bf20b0c697905708fa5e8ca7694ca85873dac7ae8dbf16163a2c23d84f080d70b0c507806a8587041c0328f1500d60edc1fc86090c66176c25989570a3a31047ac85f309561064102804f178624dc45588a305863a0c2ad962706a214247af819729024e6a161cc410585147608380651e2a01ac1db83f90c1218cc025851d0096041c0328f1500d60edc1fc86090c6610641e78e2c8c673b4476684b308325a1c68246099ec23d5c02582050833121c2f98197078a04cc659870d24f50fe603283f900963c221fcc10700ca01ac1db8f0b07f23c1c75d84190c6638a4bf9800d0c1118ce22983cf315e3bf486a8df48c1315542e98073196e320cb534419883214747148d27035212049c6451d89660f3cb438cde883313042598487083238a4ad9936a88330f3c70b43f98eca0fe4702817133190fe63b285d3096615541fc94fb219a2c7a1fcc0731d9a114c65b8ed707f230dc68243f99d9a121cc32847b0c262b8c7d08ad887b312ec2eb855529f60f64463864f2f0d0f660d4855529f605c446388cf1fb6228cbc38855256a069404d85b50ca607fc01f879d07f210621dbc06b00ca3c54083851d00620edc9858f0c876f3c2c2e987390062120c94484a71f9a13fc1ec83b719be01cc24192891f9a174c2aa85f906a234c4391825b238e29cc314863b15dd147628e810700ca3c247858d1509665a1a2d7c0b712364924841451db01201aa1dbc0c10d410e9e0c7984c86cf68bc938801d0a3901ae0328107074e0edc0358d9306ce034c66385af08de36da2d7c04b08fa169e3048d6886cf364c2ed84b309a622ac45188b311ea121c11f8db733a2458c2aa86f3319e1bc45a885090532189c2d7864b0f2e22e46e0423f94de413a035c3b7020e))) (q (ReplayFast.packedGroup 6 0x16a60b9858e8b2348bc455458fb1ce450227fd185103113c6256828b0cbe3fc434a877f0445137663e856902b911ce309845108e6277c041896088e711443098a3687fb088c2fd83fc88bf5a4c14f88eb10d244a220ec1710bae10721fdc3fb07fe56fa218c569200910760d4988f30610fe62eb85550c261d2a05dc67d0cf2182c24890d308d1011602280bb044600fc24485f9259617721f1c793219d0e5625f9312813305cc13c807d1042207c83f8ff901310d4684b84910dc904ee28295f481831d94410881f20fe3fe41f1913c813305ccae6979f3351011601f91cd007e122409b80bb044617e446484290d9e482cc6984c10a32428c80c86b10982428c244920b22c6602401688390bf204dc14b82590e6a1544c3084ff0f26449201fc78f007e04ec04c8db7018200a49a9803f027602640228db6827704ec91d8099007e369209dc13b007e0264c048d6906a236fa09dc099007e36e401480c126a600fc04c80451b71026604c803f1e1104aea3a8bcb023b12d4719409987f202ec111803f085204ec08e80990255047623d8e17004e51d4a3c865f023904ae09586ce827700fc1fc8395004e02ec111813b0d9e1dfc32f828b08f6385ca3784b7115a2cec40d860b00f21a547868169287e39c209dc0bb0276088a1cac3f9007e3c1c013847b1c2e51d4a379a4d115a05cc1ca43f9807e3c2a10bc4b3042d0f96404925a823b009c25b9475167609dc3058bf8807f00fc05d811d0d9e60e41114099826e17dc24388c909521df40c9995b013243a42c741eb84fa117a095d15102760a5c2fb804909821d8c332842931a6121cc3285192416550480c86af0d6209bc00b883904b20dcc61f876d0fe5047608e803f0cca17d4418977b164200748b4411d807e454403182970cca00ac3fe88dd31ea410a01fc03f018200a49a980bb023a010c01f80c112921b3a08ec03f018200a49a98045007f1e3c01f8f27023a00fc0958d6d03d6374c14f93311b9e222c5858d8284374cc46e741eb823a00fc0958d6d0176018c6e88223098212dc5b58429026e17e4c699331090e142428c8dcf2416550480c85d32a2a1aac35888ab1146584c0cf81af0452360c0af98cd2b426632095c11d007e04ac1f280bb0446086c13b827903d638d21f2c11d1e5609f410d412b825600fc08e933116163cb414f8e7511163ca210dd331161638fc6fc951520d646aa095c0bb023a00fc111812b009200ac998848722ea20e4585813b043613c427291131e510f6e2ef8b88879309f4133807a845f454ca3b8060836b3f7499a413b88520f2201fc13b007e018c0c580bb044654442fc904516164cc483b822e827704ec36780ba827700fc0c5812b005602ec111843d0bf208a458588392662121c83b920b04b100fe01f8dad023a00fc09d806316164cc42189a4d03690e9e13c966c807f04ec031812b0056047405d81e5044617e458588392662121c125803f164e528c45582c19b4e36bc6be90b51acd00fe0138041086212d40da82791e3a174ca8a85552c8222cc455847b1bee219c7ed991533d2273c14f82dd266a00fc01e83f2827745dc05d86cf0cca088c2578b0b22de1304024812b005617e441c84872662634c10d84dd24165504293856f250e1d14c30411d823a04ec05d89590312555c8dd413b823a03040149353027509863f3955c808b02ec11183a70d9e04dc0608029008904ee09b811d00520304a9480bb0d9e088c022c13b0176088c2fc813700520304a9486650852405c0c490f5008a2e7c92481c9058249c48db82611f2d04ee2fc818921ea492409d411d817604743dd82238daa018c369411d9e4a04741118ddf2662376403183db07f1088e08e93310446018c05d86d307b70a2c0f5c77f26623e04a928365045d047605d86cf266202ec02484c1090e11cc355911b0a261b54257842908a20f2414b8f19023a376c6eb8dcb03d6184c3b28a9d09421d14585856e823b047479243c98092121c88d87290a32482c80c85f90a26130423998650ede618439a9a5a823b531c78c9499104241fc79896071e6902ee08e91f501750e7e13c8590823b02ec08e933101110e7625a9a5681770f6c05d43558bbe17647db41f5896e12cc6b940bbb01202ec0fa8f1086a311ec25b934d09a20004455933116163f6ccf08dbc8633184c83841f581763c2405d8da50d5a0d4405d96b11c2d02ee05d8f2b017636c41a880bb0d5a0474c9e8487266201240138137096e693c7a185d908f61ddc1cf944d0bea1394a2a81f504363e0205dc319017636a20fdc29f0b5902ee1a88319023a07ec9988e1b01764ccc1aa802130bd07ee18c81fb06a204743dd83e5266212dc82084d31e523c9c455975d161639d218cc78506a107ee18c8da906320f241ce8e35017607ea1e4c351063227fc08e87bb096e0e74998976709a622b440d8b0b0b56147403e439d823a1d7420e831913fe1eec14b839d153e1ff43c84319a8d60c621cec29703f62a7c5468889079241741ce43519e160d4401480c12a520d448a885a91f4a04743dd8f190ebe45443c886088b530d4406085a9005254a2304c0c1137116a61a880c1023a45443dd8f190f225b221a8c3510b521cfc72545a9823a1eec2d483e506a218242d4827d023a04dc257802b03160864318917501761eec71d8e471bf6) (q (ReplayFast.packedGroup 6 0x1a640f38d651ad605c48e68d750eca66343d08d7283cf032c2d484830c9e19ac34c87ad03ce365478e91f90902570c6c0938d0d9a067cb7541e78d321e840f347ad80e604e424089228f43120ca6f95550026014c90c850108d1079e6d78d9116be2d6c0f3468f88ce12d434c89570b221a3c01191e70f42072478e85d32c82057c84c8df68f43008c8f384b50d3200dc0e48f1d0ba628ecb20815f278d1e7611a826e8d1f369c32786990eca07242418033025e140423491970c1619d416088e08b2316442d4d1cd1b6116462338483259616a478f446788ce032c2c8879d1ace12d401b8d912ac65fcc45988ab11ea3f6c04b819f1b5e193c33584b50d32120c8df868f2b851e7625a8023335a380c01b84b50cd61a6424182830902515cae1953505321b34125843b05e9164623380cb0b221e748e68d748f3b255c24187ad006e1a646cf85e109025fcc4ce899b1bd21a3e2f686cc8b23119c01184b50b2266b48e68e108b23008c25a99ad239a008c5fd8bf7090255942c895388b8b05e4acd44678f42193c34c89570906072423385c51ae6120414185d327921f246bc85f912621a3a2e2c64f0cd61a646d780730272120434791811269119e4ab8699039212d401187c30f39072624184bf29be14542f7955530ae004c02992190c5e119c375849722d617140e487b32d86048484f47c38f9a19ac0f287c30fb217e42ee47d9997632f43a547c389061f3401b802300e2193c3e185f909021a3a3e6c0230cd610e425a86990f7666c45c786cd04ee22ac7ed90f905320bdc125953a8f9322cc47a88ad20d2433432792972f4e459c272860b053246523cece210ba659040b4879d1be51f0e7a38a3b0f3a3a023d0c95709061e846d88d670f5b12d401b8b9316c222ac32f8bb28f4347343d041b1894a120c0d847a1896a1e84ab288ad1036282c3ce8dfc8f4312d4ab38037012e067c87c829909061a643d08f43097e14542f7954320fa5da23d0c037004628ec73e879d81be1bba3c9c5f907d91dbe06298528ca319445c9419b83361e4c3b7917b0c123b223c9c5ad033645ec3ce8793009e571cae08dae8f271e4c25985e1057a120c37888d531b91e4e02795c70f2657046ce479d8c1257047628793890652c428482bd20c6067c19f88d511625f9a3c7c75b331902ce26482bd01661e1600d96dc8eef018c7a1438d8ba612cc40c881b114622b41c686f08edf43946d94739803a1bba19fc4b30ba6584a153c6252461066e2d68a0f067e1dbc0cd8c351b6607940fbc4810eea1d2c2e9855533d106c625f985715f902e605c8f2283370cfc39c819b12ae018c0f28759036207dc2408023096e41b42e98f4283ef17e424186c9088a55d42609857241609dc15990cb20060bdc3d087d50c5250640fb41b1986230b43618f4a83371ce419f8023006e12dc0f284812cd2515c3ba88ab2a72066c2e9855514763f6c126825133d2025c0d883f7054e217c4068ba7161e06e460646c38902008c25b85df0d86242a3acc4c50eb2120cc2b4775804600dc25b84812cd2515c45688ab13fa54e440d8fdb049a282c04b83f701fe213239cc063067e283c3ba8db1096e12042688daf115a22ac2e990cd1fb6527c6be87771b6a1b2439c4777b07e057c84c468f8ba64f24499868e8eeb0cfc4ab84b7006e120426888ab1fb6025c0cf85ef2ce21d623b7c5ad067e283c3b78e248dcb09fc372476f9ace255c24184c130ae1d640118e210966174cb20815f006604bc280909d232e0074b6e8df68eb3120c90584c10bde1454aaa84630c520484cf395aa8e8b018c7634743a39a37ba19fca0f0e860cfc61a87451b422ff43a5c023006e12dc24096692a6a16462c889fc8e8b12dc5958db28a8f14542f68546867f283c0658743067e1d140118037096e1204b3494572a6a22ac4fe8251049a3f6c04b83f701fe5c8a3a2c4b716550cfe6c885e10ae212049c6819f0902130424195c313361b242fd85152aaa1abc19f85ce8e87283c3a18d670e8a282a3a1c7431aee182470947438e86358c3048e648e8715c43a183931ace38343a547438ae21d643a195771c191d663a1874ba2821d1640d88ad3016380a3a1d5771ad51d06aaa805324311cfe24192891f9a129caaa9925210d1cf67e690872511079e0b881e707b11cde01893068e4f129c393414d850a60bcc1a814d21851c9e1428665305e60d40a6916e8e4715a425f985726391a8645690cd20d222da2d6cd190b5a46d4350470b818a5f02350c5ad21ca1a8237dc4c3009e146428a90ea8def00bc98f46a19d7e16b43508e1b23f239d2379c56925491a868728e1b006e04f475f97f30d411b8e12596c08dab1554bc346bbb43e1aae25698b725191a86240938d033e64ea347d42d115916b62d68da88d1705e4141953c8cfb6394b4a45ad8b5a346231dd21b0c670a1cc1045ad8c6616b42d48f168c6716b4319863a8ce317bc8b5463b9e5a386c03184b71e565e440e046338b5a008c7968f1700c60af4b1d81731e56418c75f97910eca178416a91ff1e52155c0e88e748b5b34642d684b5165618ca31bce1b172622b4455881b1fb6282c5218e7505326762319cebf172622b440d8a0b1cea305c0dc45ad8b5a3cb43189577334622b2318d6691c3516b62d68609a742206cc7045ada2f63afa2d5c8ab2c39) (ReplayFast.packedGroup 6 0x36940f28e170d3230140fb419b819a4734367846e823b12dc08e415b82e21e3c1ec40099fb6079a001c19b0b5a002487285ad0336056c00495c1000506c640d883f2cde4e7a001c1b100120af4b1d8063012216a4001862509ae0e82312c04f1f9e067c0318d5719fa0e349cf80052866210c41f88b10d41000e2b88cef0282343c7328d0d09660e34b208003235516a662f963b0282013c0318cd11982334c66184b302ca54543c788ab19ae228c3648bae8363002402782bd1f9e0744b1d80630b5255dc2b881b1092234dc2aa90971aad06c60a0862503621b94348c4d71e39189668386e51a1d16a60a0806319a2334c66184b309a622b4866919882b716b40cd85a90012056c8bd862519aa570468880090ae21a446ac84d71ab91896ae086248e2b39941ab8cfc8c4b056c8bd85710d2217142b88cef18be05044018d5719fa343c0d1979d000a50cc42188b12c39171666983571985056eae0815a87cb130c3e196f082b745ec1f28d39239a056a1f2c5711af647342e283571a0e330c68691e700e20f922e2c091331516a62d6819b001216a4be580088b5316a4bbc8d3902b619ac0d845a9aef245ec0d883571a0e330c686807102e6479c1f2c00729f106c626196f10f863482004c957001206c42d491b307ca2c6466d85c532fe0a3c2e6815f09061cfc944871519cd17163128b190eca05c4cc6873f19cd0f968d985a907ca0a3c80e85cd02be12dc2e284c109a622b486684832512615c272873f18be160a1f2c4b7236617142d480630e460f922e2c5c502811c8e39385a88d43234cd324625a366018c2b88727239e62f22d4cceb096e16a43128d390ede40746888c8319fd18968d98d110bc21a84ab145a999d635749128d1119065a0467f41b192ae00240d891cd0b52032c691862519ba12dcabb82b32dba0a0c11996250d921af426988ad219a33c468197ab1a491896abb868a8b53255c00481b10b52348c66e81c90c4a347a389c5d10bb91896a8a88ab2eba55dc67845a992ae00240d88cd5197e16a40e48cd08b531554a8a88ad115620fc7ed82832aee60bc6608379035e28f20d8d1cd0362345c66285a91a42425c13f848d2bbe0b541a88d0d17e61af22d4cceb1aba344425b827f220906c68e681b1197e3384674827f05aa072467341b1836207263ac81c8836312dc2b897b7036233246798f1d201e5f920d8c4b72f6e317c019857102b606c40b985a904fe1b94c3d85d1184a11e436484450a0211a431295748b5305cc25b8d570f9a33f20d8ccd319a216a4660415b99aa35740ad8d58801306c4cba80088b6b00d4a6f4009836212d44ab91cd001216d48d985c507cb1a2c1f287128b8b17842e28b23090655542b3873c87cb134c45690cd20d20f92389d97f1a0e320c679468b8d1633a21f2c8b707c91a2e6878c8319f916d60d891cd0b6a00222e2c4bf0ba21af45ce8b2d090655543d1873c8b6b129c4ab84830e464a22004c737001233846738cd919d216a63b2816b3319002639b91b3028212d42b884d3115a22ac8668009325239bc68383e5a8463992004c14118be15c42c1858509ca4a2423c98bd0eca002468397f31e39079e0d481e70da906c64ab81b10b690916241868a836316a412285c52b6206c41f285e11a0506c60d882448b8b091434c81c887cb12d433484d3000e22ac9318d20859b218416642458fee05041228c5f0ae233bc40184832596343c67487ff1aad09163fb85a90d320e14141803302fe037cb7a93fb27d60914157849b093e5f140f08cb51f8a09ca1f0c17908720a0c1c285c507c21c4c1f247f78b5200cc0c58483213a4b2c9848501025e177400c849508d20864ccc88e88d1f174c6ab466989a622b440d8b7d19e10f963c5866907c91a2e32f8385345609cc24d8235286916d665f89570b521a642da8cd30c9e1a2c668868f1982320c0e48cc28d1f16a465f89570b6a334c327868b19a212fc34c8283070a120ca6f95552a86014c30282728d1701cc09c9515001a22acbf98fdb198648f4a4b8cc105321a2a2dac4a50b6a06c466845b5896a174c2aa95151156228c32f94c519ae506c3cc8cc10b6a067c0d49571198516a666285a91406345a2d4c7f7198a00cc34c8571090614048e685a908d233a468787ff0d1e355a3ffc4b503525f8a3fbc7f70ae25edc3ff8a03201e33cc2ab88030ba65f8478e480380e212d465b80072c811ffe6648cc10eca05accc697e119a11fe632f97528fef5edc25a8571239a33a46698f1f19fa3a4c3e697e11aad1f36a6481af1032231c1db8079320a00041d29a2083cf2d3ca38419b8b5a066c3e681e68fdf414419f4691890652c428c8b512b82130c14887ef09062d448c79063056a1a423e4c7c92e5207723f8c4a529d51f368bd87cc8fdf07741a2862f0c0a18e493047d985d20bac1bb4691894a486430286908f9b120ca58851916a2570434c80330a0211a42ff96f12c1607741a2862e8f930d2c08684770c5e1814d0847c3864e47acbda47ad864e1e860a997b48e971bac8e8474191c619d2347c74129bd079e50781e68b23604c73d45659d8e604c73e44678062197c8fb84a7097e498498985651efa006c11a87630de9079e347846703ce15c42c88e0d0b1d1646233868f03ce008c25a859123ce66b45ee8bd90e9516a68e68edc83cf)))) (q (q (ReplayFast.packedGroup 6 0x1b8caf5957f2c2e587a389c0232c7a05849c08f9c8dc73a6c2c08ea08cbb130c02796f12f1a06dcb9482432eea07722c7c4b51dca3bac31e9564842b1b2c2f9821481c712a425a84c31e06008c75f80e30ac6138c250865b0cba49d499d878315be2bfc0af85d12c81038e071858e8dbf130cb78832723d63fda277c4a90986157427d890f0cda5b7c250927503ae13bc3d944398dbe1b8c38983571f32160421c47138dc612d477295650c7a0f1477546e3896a008c37183571f323c7c373c5db02da5902371cee71db209fc0e046df896a130c0278f032c865a54487866d09a2189c0e88797115a22cc40d88f522821a8c354815f1606193432782991e3e13f496146cd817e2e0421f8a5e8a433e5425a9565115a206c8a0917b1dc64e1c1ab816d18c23e4a26acdcd1ba645ec6cb83571ba212a424085211b9e176c26a863d1baa1a063be86cb0ff1148625484c316d61574b6f84a10cb6179c28a933b2706148217bc015000636a417b86810d4238f47048b93115a206c8a0816d02c238d41b88df88d43168475f46819f2a390c77486810f3e05b40b08f7f06e23a7a340c19f0352243c7cd466d8bce554a21cc3c51f3d0f960cf890e85ef00547968003002a3c9c6d49a370902386c9e688ab1fb6008c25a8bcb04ee54e41258a4305320f9421c954505ee17dc36643e59e565e44b364015802a000c1f24651896a4632312c4b52c810f968b683e48a7f52c423c96e331a11416241853e87cb1414ae0862522f60f9461e80231df23edc2cd963d1d5e590431cd7cb1db918966f195c107cb1294261804f2de245ec1f287ad0f91141679f835722f63b0a00ac01500061412304cec30b4312042bcd6ed28dd14162828c2f1c3d141661785048a47006499045058a0a255c79f81c909024f34b768ec28a0b30bc6d64245ac4635d200ac00312ae091400a43e78946141488b94f10b4109168b68e1f07ce091433582170a4615e4241860904ee10e433586cd090200dc011953927b25d84aa246098872008c7b9974f1042206483f8fdb14860a643048fb919523eec97d96910f7e182c3e58283232a2a3cc1683088c1319ac2ec949f07c23aca291c3e7048a008c10b843b0a4609dc30480cb0902515c37195388c1310ec2fc84812a89148e10b81c087cf120c122802307ce148c71b8e551cae09fc3f14523848a19ac10b85230af3032c5e285fb0d9a26aa291c66b0d9a120401b802327b254d45e58299049609dc13f97572ece2b5a1f3c24507ce38dc72a827f0d025f3a1f3c245042e12041f3440984fe3c6a1f3c02309a227f45e588ad11565bb4088827f10363f6c76d8f1d22822d9c22285f902be5aca122c2171ae2378424080372fe6366c26888ab1fb6527cbdb8d8682131ca42bc4057a436371c3bf83e6802b015c00a91cd021245b43044109842e45b47298fb71d5e527c7ed88ab0e26134a00ac283002a008c12285230c12429c9909189081204240f046099ca63edc3368ef88a4756ec14181792a7a0a6410b8e532ace43e2122c3850506085c25299590cbe5ca4a628273003a005c11a91f7048a2f14b20815f2806267c1a68322848b0e1432f827300360914d15849b0ec500562918de3264200549854523b2b236b202bc0570b5a45b429145ada2da36b22d5c86116cd148e10b97d522823c6c0b38e7880af5edc02b85230ba247342cd856d894615b22cdc5351f6d162eca48ecb0bb23b122b6c5050b35148e01182172c82148c8b68edc8a47085c26988ad10363dcc13b80232c82057c25285230ac613e498584e3222e168400a80170c32185c3b8879522ae621c37a45239e3605b47614475b2ba36742ec8da288931b9c6f0405780ae367c6ba866d1bd1015e143865f1b5a13e498584e30906445c0098017249609cc3f8838f08ea1ca498b40038006015c68a4225801216aa105c4c303a215a483185cf0532545a02bc00300ae3c220cdc175025e46a43fd8227044a126c2fc84492e6603dc00985231721015e001819b0416015a164c2230d5e1cd4ad2420b8906013c50a88e50a02120c03184c3009e04bc105921d2a3a03dc2ee9746841704bcbdb850109062854a58851916a257040318f0312ae0b24358806b0b16177c8578f070ebe082a237c74109a9119e6e0863d1b79041e78a875b1b8605a47454057820e015c1ec444d82e205ac73243d9890652c437d8a1501a5015eae081070ae22c6c1ec84670d9e01ac3dd85fb09062d44a588fcd25122b5cb04844d00ae29ca233c9571e06130c1ec803180624a3c146865f254a47dc7f943d9820e15c406991cd043d0c5e1458466843f1b3c03587bb07f9041e18b83d9043e570433586cf020e1eec2ef875b041611bc01984830a022d44805846888df130c027951d0bb9082e2b898450f222bcc1058a30843f0f64ae084c3009e491c33586cf0ae2041c3dd85df0eb6201c10f87910986013c9238c8d0ada1e2c59886df27f1087e261804f15e62b4410f43d987b211bc6df8f750ca23a2a237d5c108dd16a6252865d24d2675a237c4c30ae2120c5a894b12a86144cbda86390ade4fe43a8827488cf1ae4805998287b3130c0279247346209ac4e841f7b21e527a0cdc003141e066a0f3c28d08cd066e0f3819b1b4a07dc3048e0483ef12dc595869917a607da1d0cd691afe677ca4f41e78336) (q (ReplayFast.packedGroup 6 0x934bfb96810b21093601b84b700e6009423e84532c3222ac4578fdb060e204c89a94972542518415182a101fe0d7c1974231acbe00dc23e9619115a22bc44a88130aca036e01795c88023000c00a81d5236a597c00880db08fa5a0476498131cfd036e23e8f0530264e34bd88eb88023000c00a81d5236a597c2d28037096e01cc012847d08a6586484888ab289a1f94c218011226a525c2738251049a03fc14c82a304960cbcc0996811756036c11891c2865f2f3c7ef424b9d8e604cc9c938c83ab387c0ea80150006092c01b847d1d865fdc79d432d9df25fdc7db41d580060054125814f03aa3cf470f84ad1d864244986865f1fde39e2125c0c508aa075435d8f3c83ab5a1c0a7c4b7096a395200ac00308fa255c00a8063029e2c0480382bd03aa45ec125832d27420e347a1432d88fa018c580802504bf115477f98192c51092e4ab8003002a053c0ea847d00c6401c8bd82bd1602115483181d1152243dc939981883ab11f40319007160258ec0ea832d09663eda0eacb0100c611f4803963b1df20af48318f03099207440ea9695152218b49ff92eb103622b428a8f771f7e1b242f691ed08821cd42dc414f800600540a78063004a11f4125825f2c765e1418c832f1bd10c66012847d06310cbea0a9628854b5a5c6ce425f80c600946f196971bc1092e0318db104be4de426482bd004a11f4b4a862721ce4d3430993db11be226c246907104ee092c83f85e10bbe19d46d196ef2775097e9bc84c900c6009423e8de31b365a54b4390e70c26189c246889b20e241fc40085d10bca19d43228de70eaa1cac12f414f802a018c001814f1b6206ce0fa9686829f0054001814f00c636c4031802508fa2fcca0a845d112e22bc485961b1af1053e00a8063000600946b8961b1bc500560d9801500060a940a7917b065e0ed6261804f2de20c9cbc6865d080a54cc00b82432a861b6423b85332f5e03d219fd64934490cc628a85ce829f11f40a7833122f63c140b784cb21ed0cc60a7847d096a4e8c8bd8ec6829f3cf48bd832f029d08f6012960c829f130c02796f1064e5e34202814f002e090c36c84770a3208f496e81dc865b10fc2cd94ad115a206c31c93fe854b06cc00a80031b5a0a941968db30986013c25a832f2f0a52b445588a31b5e5bc4bc6819f0486553c19f432f898619f2196d17b03650a96012847d1bde12d48bd8d9f271222b444a941508b906ce00181b3054a3cfc7128c35096e424489a819f08fa5c0c7648c390d8653340978f4d27fe057c61042c18fca5cf4c2142a59b6606ce25a80150006009423e8453058201c480380412c3258343078615115a22cc5f6944d103623d49ff83b5274650040b984e70af615d443a86570502216442b889f1092217438e871f065a0cbc19899e903661aa4bd182a4876b11f4b0c88ad10364ffc25a8025289a22ac7ed90071c3e057c27298431486044414c93cb24950b066b38037000600546d682c108fa0ed41edcd912fee36ba1dac003002a36b416080cb0b4a14546d88037096a009423e84d116761f94c21801111560d7c7ed9135292e03fc14c82a30542230c31a89a70486492a160c6051ace079425a802508fa134459d87e53086004416088b3212218fc12683db114e2d7c6da8daf226a1e641da87d2858336c425a802508fa134459d98431156182c088909111f20b0489a8175033e3082302cd67096a00dc28a85ef097e009423e845309a22ceca2698431156182ca0a84e502223f6ca1d854b226a19340cf916b0b92125c3a68f53195a1a34b1c82ed045900560018015160211f46d9845306ae36b46c897cd2fd635f200ac00316022c9cb434003802a000c784458d8cd616322e2c58100d50206251804f0cca0b1c4a499691cda034c0408223221910e631e8f0e83cf12fc01881e6800745b400a80031e190b2e74389031da206843cf426984d20b2a00ac015087234622d6d7f300025d3a290d17b0dbe588c32e4439802a000c8b68d1c881330bc6ac42f7997e171466a4015802a000c5078d3d1e4d09a60c2856309c612ac25f85150bce3fbc1348b9d265a4ca2165c4ab097e14542ae8ba1121e19b42509065081a61e40ec834b0c09038e0c299910f29005600a82f701c6255c001840900c658ec2d682cb1dce3e64240963d2b5e3a74456881b08724502165c5ad2c763afc16584812c763afc30485212aee5e42165c481059618262ed8f288597423c16545ad857a418c0278f030a2a596c9a092eb0a2a52049a08f270cda1eac2c7c5e725564b1484486f48a4352ec7b942cb9ef6133a071c01508120bdc001895722f6018c0278f030906542490580e3059603e60198501258a037c23480f90e2e187221fcef91d5e58f47db40e3857a418c21f84a301c510fe15e9063090652c428c95c103ba2e2c761843f103622b42409a62887f618c7b9443982da6702204c2f7002a000c4ab84091c361a8426a8e1b1e4e1204c2e84390bea12dc260855d121e14540878b9d03864d041a7843f2a8913560318f2a88735e4479486312aee22ac5998e7488130bdc00a800322da10243048e1e881345b470f80631e7a617413b82b30cca09bc39c840885ef000c2d68da881c74c2c00b82bd32d25b748559447249d00560018957002a0bdc26a85211e5a3c0c366843909de038c10a858f0e26) (ReplayFast.packedGroup 6 0x4ffc22e857510ea19bc4f78c5718aa1b0a152c6d1054a2674b2385410a8614ac27389b7127a26a408196ad06c110ae001801103663c5408383ab88aa018c160c6d3060907de3098f6a820f00440d98003004a11f40838dbb1e2a177c2f781e50a2a04bc11189d515d6591c08184e5023e152c8188ab2820f0044001810703ee3db403188cb1ed65ac471641f7989a312c0f2847d096a4f3445988ab11ea3f6c7f082c11c59041e2f7801103663c5400184550bbe07dc2579057054a64942f783ab204204bc0c5821912961e2c08389ac87573c54c9b8f06854b1b444d541f78bbe000c23e85ef0022009403181f7019a0474a5688ad103622549ff845b02be05cc2728f07048f19040978ba307d907de0088003004a17bc0e381f71e0e59c42638957025e2e340c5986d086e10ac21a92cf048e5a52131c4b5279a22cc47a8fe083ef177c17f855322d506ce0088da500223c340d981f7054a0eac131443f80c63c4a1d5c77f087a17e40088003025e062c1f6822904b606ec05183ab02d239c21d5c47d27fe57dc1c684e5319627b2131c0111b4a00447838003036607dc152806312ae0eac6278f6d098608740af81671d0e11840dd85f9025e68c406f822904c63ff4b5e901887570fac1d54433a9124ffa1f5c4b509663dc2152c1f7036600440e385f1054a0c5e26380631eaa45acb4a8497062d0a960088da51e1a004478385f103ee071c0d9800308fa255c0b995f721ee1394305812f0a2a3d548b5907d0b92152c2b386b305490eae0b993ff103622b423e84d0854b17c40e39671098e013c28a8f5522d6172423b84970f52091c3468121242e152a0fbc1b30022000c06683ab054a11f478381f71c5a35a47178173308107de78381e508fa07dc02083eb02e64ffc40d94cd115a4f2462943eb80823134d26888683ef11f46dd8dbd0ba607dcbd18d7f067b067c0cd42a58be20a940319021067a38b46b48e331bee087219ed0211e0e11f41f59845067a36921f5cdbb1d0e059c19ed70527fd06ce008800320ae06cc0f2833d075710f43c9433d809611f422a8f07067a3dac6df89ef18ae31547b7817329950cf6012961b1e0e38b46b4833d1c5d06ce001801120ae17c40d982a5887a0fb20d9c0110006079422a902103663dac6df89ef18ae31541d58e8a836700440019057052e1154228861312fe51ec6d240118366439400841d78d961df4bdc85f30d26432432185990c0267e2008c1b300220a940eb43db8e42589a196c4b509663f0a152c0630a41075e00180110366075c152847d065a0f6c7a1963d2b5e22b440d93ff02da3c7cbe88e7c87b737a4a0a8f82865b0cb43098f82865b2c046d742a5854a66e4763431f8326130c7819212854b2c0401288f3017e0a920ebc1b31e06004462c831f03ca131c001847d12ae0ac447996f103ae0cb413b828305da1d2c9ed87611b6243dc9ff881b115a0f6c3a791c90466170c3d5858f31e10f6eb0c84ca865b06ccb7881d71e06004462c8957065a06641ed82b11e06131cb4a824304de126433385e70f0d0f6e0cc82b1098e1574b6e90c3003a005c11998f1063610cc9ac859707d50cb60d98011065a0ac42639695048619b47e8826c865b60bc7e8866c863f06cc001895727323b1c5808d9085473f6c2d541b383660a1400892ad03650916255819120ea4fbc38885eb0aba13149e98b9d063e42ea0d9c011000611f412281b3200e018c10b82a3065a0f6c21f8e132b5e176c456906f103609dc9ff8c6902da1e2471c443f88fa401c03182172c3222b45f6881b04ee4ffc63487891c0605b470c43e58bb663ca1edc063042e11f47078e5b2c3222b45f6881b04ee4ffc634816d0f123c72196d091226a067c19690b10b550cb62d08ec4854711f4d1b90068367359c1228003036600dc23e83da836709140088003036612a401b81f5004a11f42fa84d1289a22ac2728fdb276636bc91e8d7c849712a434041b38006092c1518003048a06ca125d6851b610916008800308fa0914b119006848b092c008832d04890cbec5092fe865b004400184b721220f9489a42a39b620a860318db284a359f4456424b80062c041288d66802b3ee40318fb680230054872801083c7013c48d86fb21d611dc12191e88023004400a800303c6092c1508063236a38442f0802508fa115454190708543092c0f18011002a000c8da82a10c26009423e845d2c52225c70788af30150a868da800308fa009422a80631506117444b88af1216602c5f98e148497078c008801500060944125425fa1224c948b5424b80c646d401b847d0542097cbfb824a84bf009423e825e854311f42d2824a84a3597c00141e3802200540018e1f006e12dc031802508fa078c8da934d0659078e25b806303c60934b2f8ef91d5e4244986424d896e009423e93a7033e52d489a8111104e4d94af641e380c603140c481d51e7a11f47ff41d5896e009423e8897112a22bcb6681e28023075400a800300220934712423d88a652b411e88ac849b08c414984ad236a00bcb40950302be12d4012847d08a6380c2f09389115a225422e860b1be608f6866855726ae4dea118c455150608f2008c1d5002a000c23e8037236a004411882511e0207dc9e4824d1cc9094601b847d302656a4bfb8eb7049b22b49dc88ae846300dc001847d0462))) (q (q (ReplayFast.packedGroup 6 0xc076804b021e03443dd80db004a11f422a80eb086a01ac182944d09a20bbc5f684e5115a206c9ff815f03560e4c3c0859d0fd61f7c3f6812b0ce626644df835d137904ae76a82c31edd03ae06d824d021e004400180ed0096009423e811d047a04ac27294f72bee225c45794ad038603ac76b96851da906ae783947b02da3b52095c0db0bd2000c00880ed047a012c087802508fa11540d6859d0f0206ac095857928f63b52072c4bf0aba146ca7380e5299e40dc2e341ad80060044076823d0096047423e815f086506ae0f181aa821f004400180ed01b6115408781ad03ab10d417786131e2106b6255804b004a11f44ab93ef0dfa139412281ac821f036c2fb87bb0022000c076802508fa115482b810f086a01aca2684e52bea1fa452f80da821f000c076801120ae036c08784e503aa093628a93ac83ab53dc44b88af009611f411e95f702be07540e1d3cd1c65043e06d800301da004482b810f0386063409782608387574c06d410f8022036c00180ed20ae255c1268891038617dca3287a5021e1314b01818d093261d409096a8849b000c00880db01da4fcc2ae85f70096009423e8455023a08f4268812b115645ac9ad81e2847b3704b428dbe83c735a4a3d89ee835735a4be78e3281db03b40d580630022000c22a8f150da602aa076c0030022018c0d583eb01b603b4177860b08fa0094a2684e50efa0f4419240ed8022018c0d583eb01b6000c23e845501da078c182823d04990c166de85a71b2508f63be8063004a11f42688afb0255078e031845530720932076c0110356000c11e80d306c2246c02784c31e0606ac03180db0022255c3be830521d63fdc1e284fd03c615847838391068e457c07683ac860b12a42b1818109ea58aa126c2c11e2908f600881ab00c609347b88dc107d6036c001802508fa063446b823d1d1a3c542ec86892c825134177827702ce1394305970f1e0d0936008806303560fac06d8003004a11f422a818d11ae08f478a8305279a5134177863d115a119c272860b1d12206c9ff949929e6059c13b99a6847b17dc3be93612be906b608e944c8357588c06d41078aba12a4336890f2ede13f419740db81b6041c0088003047a012c27b81ab1ed6597c71641ab809611541268b1b086a52b445682a508fa009444a845d08aa10d40258453035638140d68df4854b00bc0be9573010e125c0ab424d804a115415285e10742093418c43a18bc211541d084b706330c644f743a1804a11f422a8453271222b444a845d035a5a1c74541ada19a17842ab981302ca4dec0d689ee854b012c702961b1da908f606d81070022000c012847d08a6018c11e8ed11eda12d41528b1b1ed252b47c188ad1156225422d8f6900c63db4625992f0e06228c25a80750dae15642fe83da847b000c008810701b60a9458d92931e0e32bc226847d004a018c1f594ad115a225422e860b095a0a3432f823d0d2a3a243aa850686bf12b4146865f26a662acada8bef04e6004c1c0959708ed0cfe263804f0a2a181c831433d80c6013c263851508ee090c25696df051a197c48a8307851a5af42638063009e145423b921909e10a9606d8107002200bc88e92932b8a12b426396df00c60a3432f96bd122a07a600d81b3846a4caa06dc0db00223c3206dc2a5020e0044001847d08aa06cc21a84d1115a22bc44a8813004a11f4183803701b606ae738803708aa10d423e81e918a2314c0d58f6e860f115421a934d13dd0b2eb17891a854b041c008800303660a942f785a503ca009423e845312ae14549a08463059601cc25b8037067a3c5411185df28ca52b49ce97a3115a22ac45780ff112a3f6c183881308b6525ca3084e5046e0fdc1af811f118604842a5903115610cf625b9385033e424489a42cb8bde145423193410096009422a895713de2e5418c934d21ce184c2ef848d11363c5483f87a5270a19d40e18755069e406488f42a588fa40841528515009604742f7802508fa062409784d1289a22ac2728fdb01ee152c89a9031033e17243ee8228854b012c22a845313de62bcbe68df48367041c4ac801132e1041e0088da50022041c0d980031e1a009423e8455054a018c21a93a31daa0f7c76942a588fa01c458d802508a6255c1f593a30d1252b45eb8ed304ee22b440d942d344a4ffc32681731e0e0946d09838528b906ce008810701a6000c0d980111b4906ce22a81b304a2018c02584af1c5a4a6c16542519da23db412885a11c59094602796f92c3216f474341f792064ffa0d9c02508fa07dc0258251023a06cc9d185d10bda0a92128c04b08fa1154128970302de4a7c4f742518d3216943ba8e04836711f408e81b327462f4a0fbc47d004a018c02081b30ba209449398ed70c4a013cb7c9078836711f40fb81b304a304749d194ad17aa381445588af006e4e44a6c41b3804a11f493981b31dad07de23e80250bc23b5c5ea84b503663814a6693ff0af651320d9c51526fe0cfa083c011000606cc78a8107167e07dc6dd8dbd04a2012c82b83a11ad20cf4bd1425180223c541d5800283ef00440d98f15020e2cfc001802508fa09447b484b3295a22b444a845d03ee0d861d58f1484a300440d98f15020e2cfc0f2800308aa10ac21a94ad06c2094221ac4b7096663621b0c071004a11f422a84530d1252b4456881b112a) (ReplayFast.packedGroup 6 0x176c1668cf512be254c0ff85950762259208ec16727fe20641b0811d19fe098467d411da7fe2064254811d2ffe0db40eb8d5a86c3336c73290131a190886072801100060d8411042c38cb20b0a1b0c06303550d760319882858755446644221821e01bc07280110006088404884530dbe0bdc19782c319fe35746ac94b32d8e12cc2ed881908f2228cb4e94b0865f01c46888d071cca343c68684b50c9e156c935945a863333cc6648305affe3c72130c5db096a009c0b396408443043c03780e50022255c1108d071a720d5c78f8f0309dd0886048810f00de03940088003121a0bdc0b393ff103622b40728011012201bc17b810f00065d94b6381cf88f2443a087c011021e3472095c6270d05043e095810f00de03940e790e503c5073e001801101ca01bc087812b039e255c14282b3224a0e2c8ea8233002e0074262866528fa018c5f987911a06439422a93a702fa067c0e6834f26b21394110997f096e2624a4d422182fa4e9c8ea801b0bc213140b882210eca28a42dd8b90844305c49d3819f23aa006c0318ce9096e590c11041cf8256043c03780e521ca073c0f1c02f01be05f49828497274a4c8c99e41cf83c6000c00880e500de043c09581cf21ca0c1469c8ceb096e05c49d3819f04c10c160f1800300220394037810f02560a140e785e121ca00bc9d3817d033e023c24a8499063205c41824319850a12d4cbf9507115614547ed809b012e0a6401a92d104dd0c169d3819f096a098623d82218bc24e2445688b5219a225442a81fd022257b4272953f08b633a4000954a83c70394087855f0255075623c982b2c85073e8728cdb096e01cc6888caf1a1e11ec26881518ae622b2095c06f0022000c0a88d0b199e009cb8093ff103a225c0958063290a3542095cccf1a165c040954151821e01bc0728011000611544ab8151039e341c6648ce10cb25c0a0e7c15108aa073c0318665095e3fa40f181d5162a2c446688cd302b632fa0eac17103a9078e661817303ab11ec0ea41cf82a2078c0b88cc502a2073a0f1ccc302e6073e23d81ac82a311540f1822100c6199426484af1fd2430caee815119921a4478f415182e21324aac866505625bc40e78153142e0544228982f1d225cec17482ed0646072cb8687310a4908860f182210562024417b941f2de20e340e88d5906ae355a110c2b12f1a006ca3483b483c70ac46618d0702e65bc40e88260829f12d49e1410f802201bc0728003029e078c872822108f6043a11eccd919d23bf4675410f847a62f4087814118be0c143b285851ff222c4a50974a860b341c679981332fd08860f1828521ca08f422a84ad0dee091411a847b0442043e6858cf91a9e043cbc442218cbe018c0a08c5f04be22b486685850eaa1fe434a86cb05e618849e785fb0f62088438487b483c708f40ce81e3059b032c0ed893f059a343467d81a119cd078e11e81e303550b0e38a83572ffe355a0f1c063064e0de40f184792de252c4202851903b909866618d0d071a4ffa0f1c1e3115a097c68595af1a9d097e0a093c92d4a133a0f1c81b107e4ffc6608cd10656330a0a7c01100de039400181e304be11ec87298bd029e347430986bd20e2000466e8d0318ce33c20a7d0e517e6053a11ec23d1a6a342c0b18cf8847b1134c948d06829f114c2f6823d1aa633940a793cd0c9e12fc28a88ab300250ea11ec23d08a612d49e697cd115a3364039857284bf03940f1828500c612b437b8245003608cc0d94245a4960b9cc81423d99d633fcc098d108443344c67698131a01078e03780e50022000c23d81e3198a009cb638d511e3e33f468785570bc24f0c17f84b51abe2fcc6ae41e39af6018c0768cf1035a333c0e1ccbf3026330a0d6c21d1aa633acb818d1081db0a1c031978d2d7a07a2037c0ed01ca4564001801101ca03b40d6847b310601bcce3416782ce33c20d6c1ad01da070c07241d5a00e018c10e8d22838766e4cbb41ad81da03948ac800301ca06b4008805b198906b607680e522b20394008800312ae06b4669939912a906b6b1180ed81ca46d4001801101ca03b40d5c47b310503b607280ed018a000c22a86aa825708746a940ed8022000c076847b20423314031812b1a3a05cc68b412ba7fe087440d8d531442356208ecceb20263562087cd4f20263392076c011000633c403180ed1a46087466240edb08e05a40b58cc881cb004468a40db804e1df42688afb179500460018455002203b40ea8011000603b406d855d021e03942559921009606aa072c0db0bce000c00880ed0096039478a810f023a088c11085e51c0a5ac46c9411d88fa11546df89ef1daa12dcb7685e52959043e06d855d12ae17ac08784c5173a047425593ef324a6624250411d800603b4008905701b615742f580e508aa0c5422a89ef096e097a087c0db0bd6157400880e5000603b4025802508fa0474a2684d109ca22b49f7881b047a4ffc0af859d22d6628433640e58022000c076802508aa043c0728435269a04aa075c6cf00d5039606d8011000603b4025810f01d612ac4ab855d0bd203940d684c511224eb43d293d3173a043426d85270cc255b43f9932907fe44c20d6c00301b60044076804b021e03ac0d5c95704d1039606d855d01d612ac2f485990ef2004400180ed0096043c4ab84bf01ca2e7488c40eb8022)) (q (ReplayFast.packedGroup 6 0xbbc45682770c16206c8a0815f02ce034c0c983fd0efe58e4a01416788fa00449e688af102622cc4008025096a5134b3681510216013c2618f03059e19ac1a081e502ce093c86391490072047c79d863d27ce19243138b5108ee14c428c827704b6197cc8d96bd2da229720b3c1e508fa00449e688ad1036450445788131166200425a82ef004a513438188ab008201c422984e7141615d42bd88750caa195c12790c7229200e40d5863d33d24f9c4688649117e14340b341abb12239ea0a8c04f00ee0044167847d00c60544069891b2df2067c0c981ab1df63ac40b094b3049e092440d848b290d06ae008847d049e52e473f4193804a11f425a93cd2cda22b41f4881b274652cc73c4151821601dc00882cf038e17bc18b41358e3a1c7c354410b80ee0044167806302a2034c9f6891b0532067c09a819318ca450440f881b10a622b40d5810b04f240220d5d4ad096630f478e95271e01064e012847d096a59b413c83e927463c6a09ac07700220b3c0a880d327da0a6402784c300c65be428a847704861ae49fc86eb02690546008806303ca05440c981ab0f8e50aa0d5c04108fa018c3358f1d002a32e4ac28279049e44ec40e924d082e1044409803b00720cccb3391488327009423e966d04f23c7423e93cd0c7a22bc40988b3100212d4012944d2cda09e445581e5009e130c038824f218e452401c93e70c92189c23b85091e36059e22992f30ba6155434d93dc82a3013c261807700220b3c0318f55038e0a648108515067e30a423b8567048604d648a82772011023603a806f01ca00440018957011a03b40d58135198633440a88cbf08f65fdc000995f0a3d054609a8cd11986018c66a84a9052216040eb8cd6826b1e24148813508f6053e0318c69115a56bc9e68d58826b1e24148847b00c63444095cc692f2903b6046807500de039400880030356331423d802700c604ac0658d03029e353c6a980ed19ca1eec2fd93488257009c03181350256053ea0f906b04bd04d60318d0b04be22b440d81b7344904ae6a78d530b0203b66a78d5530d6147a046c07500de0394008800312ae03b42ae8515121e067cb11812b2d8a04d423d9007011a330c65f8cd7000212dc9cb8f76826b14549a0866d0f56243c2068725009e4baca40858e8257588c33687970bce14542298135029e334c66a82f7164e193cb0c84bf116622ac47a943b02561a8a0a7d00708f2443c29188ec826b1454048804f26fe0bdcb2196c71a1e357467e85bd279903b603a806f01ca0044001895708f6145422a80ed095e059c09a814f200e05446618cd30c2624147f785e119ae19343ad846e82a3401c65f8cc3302633020a7d2ab0a2a4d0425f8f03009e551cb2d82bd21de4b14a4098f10dea0c6c28187330fb2530c895413582ce04d46618cd319aa0bdc25a807302a256a209ac0272d8e343c0a78d5c81db56c403180ed1a16333c67c8d5302c204d2076c06301da33c40e18cef035906160e8891a82cf333cb638d50826b0dbc87b986b1aa904763478d50821f12dc087407580de03943858074821f12cc673407580de03940088075165206e203ac00308f6255c001801101ca01bc03a835d08f6043cc4181930f1258c414891f108f6085c678811d115a22ac44a8c691fb65d8c65f852f19a10476b0c84cf1ab217646b0410f817e130c02793ed174a0ad418f407580de0394008800308aa0a0c03a80632dba1304c1784af0036430c1c3988308f2590c8ed911a811b401c65f961b19a501d60088003198a33c4691821d02d23472037c10f023a12ac0728075030a60d44ab800300220394037810f00ea047487284ab030a0a14982808d0042005c09a8269042e4d3469041358ac61154b11926d24960b9c0558d24823b0474031807500de0394008800308aa0b0c09a8167198904d6159804f28d204d4662806308aa05b49ff881b115a08845e1918284435b1ccff413580c6330c68683491a1d04760088d1700060044072806f021e01d42b181350442047413082cd060a334c1e78cd0860b000c008813501ca01bc08780750ac6088408e826112a90b3610b8cbf19ce009c373426181220bdc013816d27fe207444b82cd290a357208ec5630dbe0a1c93680cb04c20c1466a8cd119ae11d40d487992f020474459815f114e407cc1183af13050c1613082cd1ab210b46b042cd82da0872130ccbf19d60db46764221998634446868027217a343c68884b51a0e1b7c9368cdb1a2617643cc8374826b01d40878957097e060406f973f24b619b42f384e30a2a13f439287b30b3a1de43ea86f50a9604d4962862b30f1073e2548fef0cb612fc33684e309f61c94488407581ca043c69e8074823b5e0487f926680eb01bc07280110006088403a811d00c6059c6618cd119a60f3c65f416780c6255208ec0750442043c03780e50022000c662806304c101d60378221021e0394008800308a6255c08e81cf00ea0cbc0b3830519e501d66608cc319aa334466980750ab6176c65b416788a60cbc0b393ff103622b41668bc319f50b3680384552ffe460a0e7c95700060044072806f021e088408e82611982330c66a82f719a62c9c0d081cf279a22b445588951fb6025c000948484c3073c803411dac46047418c8d06823b0a1c10b81db019604746608cc319a232fc0b1855b0346) (ReplayFast.packedGroup 6 0x7f46b0842102062f0c6ac41038b4a14542f689a50206046c2874135811a0b3c06d80630112047c66a8d111aa6507c40d88ad01a6067c48d94a919d5047e04682cf01b6034c0448063096a04d4254811f198606ac45581b7114633243c4819319a2176c1eb8cbf0986013c48d816708ee067c284810d0b6243ac2a981872fb506ae04480db023e330c09a866b06824f345e18479035633420dbc08d116a2154b118cd10bb60f5c81c8cbf0a5a330208fc135023e1e2423d81508357073c887411f811a036c0448193023e0e746838f1d0fb6338208fc135011a0b3c06d80d30986047c23c94b11fee158c37d411f8112047a0c9d623026b0224662808d096a036c0448027026a06ac18181b70d8904d604680db059e04d40df847900c650e40c941bf804e12d4044966d07d206decd68d1c826b0224662808d01b6022423d8134835b2f2435e97268357353ccd68d0c826b009c25a966d022a0fa4cd68d3481b7018c06d80891a45036e06d9601026905ae5a881678516656cb5e921882a3009c9e68afb2cd9036e0448cc5026a023423d84b5059e036c08a9623044602e209ac1350112331209ac135011a059c0b5847b01122ca40a8416b82d611e4167806303270a2c476865f0036014c13992992b6905ae9e688ad103602240df8cf1280234720b3c47b1e0604d41318151896a009cb368277011219ac1a0865f1a3e34742e982510cd104d623d8089011a331408fcd17022b009c1d3410b8cbe5a3a044c089302e0452044c0890542042c00881350229042e08580111212047a085c011022a042c09ac2cf096a0bbc305865f051a2fe2085c011096a0bbc3058115059e04d413b810a826b013c261847d00224f344598867004a12d4a2684e5022a022448681ad1b5e18f46da85f70efa167412781932439047e0448d66822b04540a8811f002209dc04482cf011605aa08fc0890022242413b82cf0116359a08ac11f252606ac08f8011059e12d4177860b09e2059c00884b505de182c08f82cf09e211f40088025096a513427393cd115e204c45988f510ce22b441f811f02a209dc04482cf036e034c9f6891b0532067c09a8d91049e096c02e805f05ba002c01d8039022a104c0f994ff128205fc37d89710a1a23145aa8878836f11f401284b5289a13940c58f030cd60d0432f991b2d7a048407b831b2d46420c7fe834e823f018c08f8f3f023e054400881ab04ee0ef4167806302a60cf4305988b1e8906ae04482a0823f00440a8811f04ee0ef425a82ef0c1609dc1678152823f047c0b3c0891b59047e00882cf02a2047c25a82ef0c1609dc1de8153895a130c031865f067a4a940db8694823f0044167811f01a64fb414c847d279a22cc4338089049e0b746d3841b1b21047e0f2847d0022009425a944d279a22bc40988b311ea0224167824f04b63f8402e805f1b5e00e42e9863d27ce36d408f85f914b61c3453a415182a2054c00882cf035603440318089247200940b341ab994a0224008816b804a018c0b3c7e11aed054e008890902a2022416799711acd0546044806302a2059c0a992931bc9054e0a9816702a20224031929300220b3c23e80d31b424fb4840824f053239020b3c15100c63cfc0a8801108fa018c12781670bc2394420d8f2082cf018c0a88ec902a705440448959054105460a8847d00224f344598867096a0bbc3058089059e054c27881aa82a75a6c6d6828b08fa12d4012944d09ca013c261824f2cd60a6490e93ed2a3a491cada98210afa4f94baa415182a211f400893cd1166219c04482cf02a6400426193ed20c6034c14692a523d660820a9c1671b4d054623e8011279a22cc43384b505de182c0a8816b0986018c32f81ad095a0a349528695036e40048318153304106de3a3804f09863df42b784e125a106b616781ab81a640049f64193853259aa0b5c47d002202249e688b310ce07940a884c3059e059c0b5900108c105ae23e93cd115e204c4598867115a12d41778025289a114c6d78b5b1b5a2d7c6be84e702d64deccc686ff049e431c8a4883b05be00e41ad811882cf130c05b82ca82a311f400893cd116623d443384b5009e130c28a84770c4e082c167833d20023d52085c65f17f1022600880630112042c0a8819300c6588c10b8bec82a30b3c012847d279a2424b3688ad04ee31a43c49a5482170224008866b0682018c78184c30216054413c84ef1e8a12cc0d5816707d106ae13c802508fa018c2fa944d09ca251c79041679f0658f4305995b1fee158c74a4151811201dc00882cf02ce034c0a841678cd60d04781806309de11f4a3384e5009e130c03b82cf08aa2fb40b382c10659059e8af92232439042e0448011059e009423e93cd2cda22b413b827918d21e243be93470c7a588c78e408980ee004416780630216033404481670327389423e84b728de1f9445582d12e31059e23e8063004a51d47124089859e009423e93cd121259b4456881b34aa387c9d089c308fa4f34456881b2282057c4578813096a0094a2684e512120b3c22a816722920444a0782230112389a0b3c15f0bde091a0a8d22327d9042e0b380631e7e059c0a8810b1e0600940c982770cd60d040318f450966174c32f82512c8205a473f419388fa018c7b9881b115a67220b3c151021601dc00882cf004a11f425a93cd2cda))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc046803d1c863e5402794e1030a02b4240824f1dd23a7c0cf816f291900f6b11802300c6004401e80890c6e38f2044c4b50022000c02794e1030a590c9e6966d115a0fa440d93c3270e01e201ec0230022000c01e8481011100f6008804f030a590c01e906b27990236b1180230022000c03182cf019a034c02796431e5a16949e6966d115a09e440d8079011a5bec7bc40db80463dcc046cf27273e2df4cdd83e8811338d41d38e4280eb00446d4406faa1e2f2a01ec51d2281004608e8075011a036c25b801102d6561a008c0e5023a023406d8075096e004401e866510824d34a518d1f19e20004cf2403d81b601bc16784b7002200f404486cf1a723564309806504f6612a072c075011a12ac2ae84bf2186046a046c06f059e01d404680e5078a088a072c11d00de0224167905708aa5a2a046c0db011a03940c396b101b6004466883cf19850396037808d01120b3c82b84550a2a01d407293ad0629039606d8011007a040a046c06f01b612dc0088089045e334a037c0ed00de039403a98ff011903b603780e500ea036c25b8011007a02246ae96b1269a335401098fa80eb004468e847b01b605dc25b811d09a222b4834807501da0044b038d031a2e604cb4c4177823601bc072807501b60044abb8d03302633c203ac0111a3a11ec08e807501b612dc26888ad20d205dc0768011032606ac86a96071a2d06ae08e80db096e13444558fdb002233c4297934c8327004468f41778bde05dc23c811b098a047403a82cf0112115428a920b30ae555423194950c52048456295ab0a9e406c39a897b0446184c2ef8aec82ef046c2f78515023a036c25b84d111563f6c456889501da06240978613269a116400084e5012e152c07b819f270a40c208dc03d0022348a076c0db096e004408d811d030e03b40c9811f09a622b4455881b30de330c6678cd10e3605da0c9c0ed01b6061c08e811b08aa02242578011032611ec06d84b700221344456881b30de330c641929b1981064eb588cce830f047423d807502ef036c25b801109a222b440d986f1989047604480111a41046e06d8011007a02246ae8103ad62335206dc0db0112004408140db8022039401e806f011a036caa68cdc81b75f0c6754011804a00443f080890022036c08d82cf0096009408e4141b1e60f942f28e5c823b4d342598e208237004425f80db08fa009428a95cf0c26093c01a82a881b7022400882cf1ccd00f601e80da82070b3cbdd40db82060224167804b01b6337208bc8ed2aaa00d43138feb261e0fd201ec1030f7a022408182cf0096036c674811d1aae00f43ed8d0e807b022406d8103059e012c674803d09ca11ec08b403d81b602240a08cfd007a529c08d414181b6022408182cf009633a414f811d1aae4a0c7ed9910823b00f406d808902060b3c0258b4502361a64134811b007a12ac06d808902060b3c02584bf0aba1284674869927de13940ea8117896a6454000944c807b040c04482cf0096036c674829f16922d1408d8d51007a04746ab950707ae222c4558d0f19fa3f6c99a8feb033e00d40bb802f01be4e94d07812f2fd100f606d808902060b3c0258ce9096a00f408b847911da408401a8d0f272a3faa08bc03d0112040c167804b01b633a408d93cd11563f6cbd89334807b11ec08180db01120b3c025868b03ca33f42d28ce916862d1c25a869908a64f34c8a88ad000200f49bd8b3b289a195432b870309ce142c36d812f0a2a20ec367811713a5040e0a084b500de046c072828f020627ec0b5c0212699040e037811b21aa11ec03a810302d601cc0a080db096a4f344558fdb030e342c67c98012715061e0a093cd115a12d42b9416b81b61a64044845319b608f46724141828201bc08d80e5051e4ab20a0c06f0236435404480db1aa201d434581038206046a08fc3030282353a06dc0110112036a08dc11f198a022404682cf0096047c08d84b508a601c4013816b0c9e664ca77929508f2208440c88f52886154c13384b519b617942ed8ced19ce2cb48bf955482d7009c044808d059e012c08f811b096a343c67499ad053e35440b58cfd08f62f2cb65975f298d05aea5981a10369047e25a808900222424167804b023e5a1c6ba414f8be6266a08fc2cf0096009423e811e8237022403a82cf029e012c08d8cd30f7a32fa0a7c47d279a22b444a8909059e012c0a790e71ae9053e484802508fa0b3c02584b5023f664c711411b88f6009c25a80893326348206dc2cf00962424118408981b602240318d2281b7046cc0b80da8237046c94980da8237046c06d814f023e05aa0a7c11b029e0b3c06d845509860a349528caf02a768640a9414f8236047c0a7851501b612fc37980db059e034425684bf2dbe018c1af416b859e034491c414f823650e423c84b501b64f3425f804f0a2a11dc31382cf116623d4105833c826b090c48a411f994a036a08dc0db252601ba081d0e501c9036e044806301b6047c66a8d110206046c69c8789026a356425985db029e11e40b58ceb2ffa656467f414f804e0224a5f814e826b588c081411b80c6022408f8cd5011a09e4a4c881b115a046c1328d588237018c044811f19aa040c5a6866b068213bcd278cea8207018c044811f19aa036c688808d059e034c6a9941f02de178440f881b10a622b409a9a2d03fe) (q (ReplayFast.packedGroup 6 0x1c03782cf0cd630943dd80ea81ff120c5a886272b82130c0278103006203b432780070ba20044001807504fa01bc167866b00fa0eec07f88210c160a6483f88f5222e627c33c86a3184a1d543cb86cf0fe9040e03a80770022000c16780d301da001c2e8806f02064fb4282811e8207131c050807500ee004400182cf01a601bc0188f0327da246c29f8185053216fc28d80ff02be33bc251983b27e103fe0088003006209f4cf9807d08f220845a888f516ad03b603780110006001c16780310cd65704040c0ed1ab1001e0378007010212d425995c11ab102060038011000601d4018827d00de0b3c2698103115a22cc2488553103641a443388f50cee19e403e87550aee057c098811b05320474008800300ea01dc16780d327d9001e008800300ea00c413e806f010222b4455881b20d23f6c03d807d000204d403780310022000c040827d00e222b440d807b000e03fa09ac15f0922154c33c857702623fac1f38ce482630f9c6a9411d8986013c03b8f552a3a0474230855b19e1047609d8d4e82370044001803104fa0b6431a864a82070044001803100ea4a54003807100de03fe65b8d2281db176407540e59fb6110a06dc117162d01d65078cc500df036c0088003006201d413e8023025a207440d8813115a01bc1278481227654dc80490c71726017c1ad8b9b172e0aaa037c0310022000c03a812d103a204c40c8fd9104241fc011827d01b601bc16784c3049e120489d81c1089e4024863805f06b6122c24684b31c020a641f8800b007200ec33b87cb20c63d542308611033e31d463c8e9b0492051c43c94330766245c3b4407580de01d406dc06f0022000c167824f0902036c066925081b712040088003049e01bc01882cf0cd6570424194b116a2146406d920b2a1252c4289851916a23c0c167825b01ca25bc21482230d62034c2fc901920c6295c53081c5196a0b4c164829714a5036e367848f00d629a43dd82571fa61edc1b583730f8902de167968880df0044001806f095602dc0c880db096e093c24087e109a2008445988ab115e023c4338fdb102609dc16f85a300be103c0cf81110bea08a205bc06f0022000c16780b7040901be06d84b7141e02dc0378011000600c412780ed03ca1204a2b87e109a20a6414d8021058a304460b8c15116622ac45781890cca219c7ed88130b46017c07f811107e60b7c13b98c5224a4d9c13740ed806219ac22880110006093c167825b006e034404689750446606479385e12fe625cc2f68f2881b702dc50780111c3502de05b810301da12040088003049e01bc01898c501b6046c08e84b32cd60a644c68ebe823b12ac0378011330e3b9206dc011000602dc08184ab01da013c0378031264e047400884812b5e3ca205bc10301da004403780db18263afc05b93ab0dd20c7a08dc4ab009e4c9a06dc0110006040c25580ed049e013c037932701b62f0c4598867255a0f1413b94251e5d040e076804f02060044037811b18f63afa08dc011000600c408d811d9166219c8598f1682370044c058f26820700440018f0300de0b3c08180b7031e1ba404684290b5e088a081c0ed0022013c75f801100de040c456883f1e4e0b1c73690d50512067c73a96572249040e0ca802f090200441049568811309ec04440ed8b1a00c2037ca0f00de00c4335801100060b3c367825b049e3cb449589290c9e1204b1693cd0aa622b483484fd211901be50780ed006219ac0088003059e1b3c12d824f08a23cb453c8a83006e01bcc8a8479022d03b6018866b0022000c1678a0f0d9e096c127808d08a224ac49480b714f2606479385e114e612743138f2d0c9e12d477e8b93027222cc06d88f50a2a082c73a40e5859e398a037c01100de000a06dc0111e5102265e6817111cd02062699507007b12dc6754031806234848e680111a3100c601e8a0f00223cac01e801100060b3c1468031011501be70d8f271e523cb42e98130806300f414692ad007a3c0c4ac84c30682004400182cf00de00c41ec406f8022000c167806f0102130c95290d5343213c2040c28d077a130c952828d0022000c167815280df130c256828d0cbe018c0088003059e5a541ca8fef060e04d201ec06f007a36c2037c01100060b3c04080cd00de0222046c2cf0b810206044803d0022000c16784c3009e02341638e6d1eaa11840cf80db0022000c167808081b7120412780db28aa52e473e40db932a12cc3bb408d8986022401e801100060b3c36780e50946023403287bb0746036a072c011000600f416786cf0046023432880650f760d542699641115a057c40d8f7304ee531c6e380db859e093c12d8f432e2a3d22046d5c1011300f40088f2a807b004400182cf007a02440668c03002236a40089537000500f68e6803c80df004400182cf180500f61a08075007a01bc00880632a1e000c0448e1b0022000c03182cf0986013c9f68ba51fee0afc2b1808d02ce11dc18f86fa811b0ea40e040899c363c9c03184c3009e02b40cf950f004666b40e083e90376093c7948e75090215547e5406f8022018ca87802300060b3c066808900de3cb2044c01100060b3c06684c301a6018c044985b02ce1b4c36c93f28113004400182cf01a60ea45e584792ff501be031806f31ce036a037c48100460b3cc4e806e807b018c00880032c46) (ReplayFast.packedGroup 6 0x606c5234081a226289c0c18eb480d312149448fcd0092428c23896092be100f6001806f000e028401e806901023be2034c00300de02840408069007a000c05e8031042e01bc0038fb70b36394c0d484d316823b74ca38a9080d3041401ec031000601bc00380a1007a01a407680811e0903b600180bd010205bc02484851cbe3f0493c84e522c212545bc847080d3000c03780a100d2020624284a522fa186430b8155300601240848ded005a0a1c26f80db0dea5b5c294877b05c20bc431987490ff101a6034803d000602f4018821700de001c0248e111dfe14d426988ab2eba39940769a6080d300f400180bd0062085c03780a100d2600c272808102de444c71040818006600c2729279090a12948be86190c2e05bc02481092ac6320c5a08e7b033e0c8c06f92a7176101a600180bd006201bc0038e23000602f410b9563115600247a1403d800601a403780070e8600c4001806900de5e1405e8217000e02842428049021202046cf8d9d1bda600c0aa84a509ca45f426988ad219a205c3aa87f9050e0bc406d803c810300c4001806900de001c04080b7a3ea000a040c003017a37a41128d7480df000c024956f0089001e0378031042e001c33580811636134c45690cd20d2087c06786cf00d602dc3dd8f6d1ed238b476885fb0f3206a45238a8515e902de33586cf00d6000c242928909ca02dc94b8f70816f19ac00184851f9a1b3c30597a700d5020605b8f3f016e3b0c08780b7006202843358003090a316c79d80ed0bb6020413b80fe821f02dc082c00300d236b2081cc5b01da09ba05bc06f006202dc0818ec909ae3d12081cc35000601a410b866b090a0154bc28deb33a636845c181a902b6372462d84d311563f6ca38829901da5da205bc0030062028433584850206041462d810f016e09dc07680fe821f174c7624105940605bc26b85e110063c742a9855727f639ea034c48501863f340349288820700c4050866b0006121462d80ed01fe09dc1429785016d03fe242804902124a1413782af2f264ae4170877a81db121411a9543092a284206dc243250a486205bc00300921214bc7860b22fa543405b849509ca1dec8f7847105d20bc454940b7809212148e04011ab16206c45685e109a6122c24680108103000ca83978f115a182c40d917d00fa630c24b816100eb3c6c9fd8e7880df001c3358003017a240401883eb0d9e2c6c269806b08ce01bc7b88f6d09ae3b5a037c003017a2c6c269866b087201aa003c66b059e00c40038075059e001c0378031042e19ac00184851f9a1b3c305806b0f762c942fd84d3115a41a44078755020901be0038031059e19ac0378075819e087a037c031000e085c167866b000612147e692890c161394367806b0f762c942fd806f1caa3ee477d81a9082a62fc523406fa3be1d6caff8277115a17348668588807b1dec29496d6800f00c4167866b0006012426189010d9e01ac00384b509665e0c61e8f0104fa0aea003c0310cd60b3c367806b0006240401e827d000e1f3cb6d8f3a807b00c433582cf0d9e01ac0018901007a37946cd85811bc100f6001848516a2189c480978509a622cc45588f5114636cc32786a505321bc46d74031a662000a008c003005a562c0b79440800f36cc79f95df1d91000e001801100de3462001c03d096601bc68f8003094600f42589955000d000e01e806f0006020405b80db021d000e01e84b300de000c68f95c101b5000e241803d096612c40038011000601d4018827d00ee01bc167866b01a603b40878d4f1a1a013c5a893ed21e21ac403540ed807a12dc03a806f2b82537c6728cdb002605bc01e848d091600440018075006209f49eb403da2da01d4018806f007a174404080b701b603b46728d4f0cd61774bdb8d350d7e33e2076c03d010202dc06d80310022000c03a85d10ba6120c33580330bba026478e40db800e00440018075006209f403781c929be408458b8b3d02962c7401a94971fba46aa05bc5d1000e1304241985700de02840d6811f0f4a537c28a9555165a004c45e8629092e5ef2040c5d1000e13042419857241600440018075006201dc03782cf0cd6013cae094b116a2542408f8c250a32144c3dd806b08521ac43579019015e418c10690830e6a0b243f985510e220f8a01ec4d3007a0204bdb8011000600c403a827d115a206c03780b681030044001803100ea09f426988ad103601f494a800100de33bc040856901b6339468597f31a9d036e0088003006201d413e806f2bbe340a040c06f0022000c018827d09a622b440d807d19de020468593fb2e0102060088003006209f403795df06a257ca01ec03d0022000c018807504fa134c456881b000e01bc04080b799e246ac68e4081809e0ada01ec011000601d40038077016d001e03780ed000e12d401e400781da00440018075006209f4040800701b6040c98591170042429206dc48300de0044001803101b60722003c081090603b4003807500de00c4008800301fe445c305949319b903fe0088003006209f4037811f022e336caef8ce48103001c037801100060b3c018866b169603fc68881c9010103fe0038011000600c403a827d00de577c2ed84091aa503b607f84b501d903fe00385d1006219ac2418b5101fe057c08d9117212617fc97b411bab82040e00880030062))) (q (q (ReplayFast.packedGroup 6 0x43fc87d40f98002000c03682cf008a3b1a036c06d03ca000c00880f900ee08fc07c800300221ab44aa40f980023c4403680030002001cc9e800301f2004423d8001000600449988de9282a5292036c00300221ab4036895500da000c05080f98186024a050c0011b6101b60008003008a3b52008c001000e3caa000c0010022454c036400180da11ec008806d00025b1c050406d81f2000c0008007266201b440d88ad17866512036c0f9002201b413e8001000e000ca10958b334a3c9a08dc0071e5903e608d806d8002008600390b900050006048801100ee00041678003008a6682000c011096e431400080071e11000600896b1000200c40088021000e3ca42ed85ac80430004018801100da001c0018f291d7e031c8ba8ce30042212c793406d8022000c31180310002001c0018c171e2e3ca475f82d50d7e031c09b84871e4e39d48eb806d02f606f43ca40018062004400397911e52001c08e8ebf0bb65fcc00080f8823b45e400140f9896e001ccd696411e4e0584be340b79cca156c17d40a1800e000c85c86ad1c2d01d63e08f3e80df3c84b2e98e31cfd01a635184250b6d00460188075002201bc309800708a2028400186ad08f601a41e78e17016e387c1fc84871c3265040ca993f02ca287a05bc003008a00a43e8406988f6184c0018045016e01a42e993c9090e22b456c8ad51d76380c83482230fda1fac3f395cd157a2b6c56e86f90ea502de00180451c0612cc0018045269a528c00088ab1fb61e6a037c0a100061ab407c8f3b1c4202dc0378f1d1906435473d406f80de3c3a07cc0030d5a028405b804501f212dcb0d94a3000222acc718fdb089503e6ca18002816f000c0228ec48023000c03a86ad006200441678045016e36ba008cda500ea000c35680311b5e004405bcd67079e3642008c07508f6000c09b803100ea1ab4a0a80111b5e07d40018dad1ace15549e480730a2222b46d9883f112a117422c82b3000a0084272960f1afa06bc856989525a900466d28075282a000c35680b708f636440088d66816f000c040c0c7239501d601880b70112000c003980701f2020408d811d00ea386c00390d51cea320c793411f800e3afa040c00301f200a408d8081023b2f0c459886700061f5ca80411b8006001c1678117808a3afa07cc0071e5102de04480071e12028600180978186413a044c0071b510206ac38075800e3c5a037c5e1011101a600180451d85019614d8fe2802312dc59d84d1000222ac7ed80972716658a003c0030102010c24280072236018c01885192a1213248518109241601a42b88075002201140508f810266140412c837308da0cdc07c85fb03ba1eec83186b100c901a60038063000601a40374075800602040218011006201a400380631ede121488d91630a123dacc99811a80d302dc0018011008a001c0188485022e01d403480810092446c2849663033e3b1408dc7ef2a2901d600380630006130485186291422125c0188117016e458c08d8f3b0966176c5e19295115a001440d883f23a6630c03a411b8006004402291631d85045e0088031016e000c8b18f0d022e135c78741178006043e0228eba81ff000c9989784816f03fc45588a30006004402280811202043c0189785090a001c6d784b3016d03fe07f8003010224040188bc31b5d03fe0018011008a0204480810f00625e14003848501fe3672087c0030102458c4808dac81ff12cca8a88ab114602de16386f08127413c0014081800e000c26090a30c521214008804500c600b47f28a3f094e033a008c003017a004400380631c4602040018049090a0424003911b128a00b407680fe8103000c24280070982018c024911b0a12020405b80930ae2004476e874511b204169988f42812700440038063000601be8b18f3c8023001c00896dd003603b40018945005a121488d810901fd0046037810f016e000c05e96d301020044701406f896e043c05b808100de024caef8ebc812701bc0408007056602dc087800304ee3af464184d7266266da037c081016e043c037800304fe0d442ef81052662024a087c10f000602f48b18e1e821f000c8b18f1b0006458c05b84b724563b0cc61881b115a5e5c5e1810526623eea082c003000e0acc33284850092042488d84c1128a00b436486c10f4e03fe28c8921180d02de003800331a6146405b8049091204244a280ff01da248207fc003016e001c4a2802d180e03b61418381305d02de0019303000e018c6d88da7000602f4040806f1b5a4cc46c88b5b16be359c0ad8dae810348ac001406fa2c6000a003c00322c6001a034c27d002100f65d88fe70ee60e22003c0b700d201bc01e8031000e3ef47db8ef901021b3c2e2408180de00c401e8069000e3ef47b58ef91f6e394cc1886cf1fb601ac455978080d34734034806f000e3b1a034d1cd00d201dc037803d0062001c10f80cf0d9e01ac7a185811e9101a603480b700de00f401880070006121477f8d9f1daa3c1429a89010d9e541c03281fb1c2101a68e685e100de00f40188007000601a46f789010d9e397c0358c830f763ae42fd90d5082901a6018803d00de001c001806912021b3c2e28de880d300c403780070ca2178401e8003090a087c26980cf115a4a2436790cd09ca01acb2a87bb0bf61054034849b0102057c2e6815703b6) (ReplayFast.packedGroup 6 0x545e1906b042500c600380090022000c05e8021266200a423d80270002018c0508f450966176c28f99ed00c25134b20860b1e4209dc272815f2e1d00a600180450002018c76b83e900c212cc9988f008043001c08d401180060024003800100c6601c6d94009800e002400080631c49001e01484b50006004405e80450042001c013847b00c2586408a944d07d222b42729273103652cc03a80290042001cb0c88ad10364ffc0af84b5004e11eca2684e52c1a182c0308277022a000c00880bd000205445fc92ef22be5c3c33f80b8800f00a40018011017a0114021800100c64cc424384c32962550c284803f096a001c001811f006222ac4518f271e521784b13802b341e39d201fc003090e2d4499884c3007e001c00180bd008a01dc00080631e522f0c7fb8167115a158c1d4881b01cd00fe0038003017a045a010c003004211ec0148011017a011401f8f0d24e63aea01fc0032662008400880bd008a00a425a81051d7500860018011017a011402184b50002018c0038ecd2662121c2618f5b2962550c2ed8bc30a1222ac451962734c23a0a008c02900ee000c00882cf008a024a008c03f00520024010847b002203fc9398e1e807f00a425a8021002201b4001933108f6000425480090d02050426688ad112a62b43058bbf209e0bc47c0402180120082014c029000600048818003266200a401f82cf008a0124004800101fe4a4c65792a28053012423d800300d2010c01f82cf008a00a425a800100c64cc424384c301b652c4aa184cd0a1222ac4518daf1b22589c0159a0f1af900fe0008003007e440c044403f800601a405e8da4805300040018029220600a402484b50002000c01f961911564cc424384c3114636bca5885db0a12589c037403f800600a405e80451b2100a60248089059e00fc084800326620004001802919620b3c00498372545042600182cf008a03fe0048e02807f000c02280091aca033c23d9331090e35cc4ce85db007d0226034800300021a5c036c0091c2d012600080030112440c003808900da000c05e8049008a010c25a800100c637340189331090e130c07f88ab1b9e52c4aa188a30a12589c3b340898012001c70d406d8002000c0369103011101b6004800700da35b203acf03000219ac1a0800317763c6a037d9dd1fed01a60048d66803f09cc904801e8093000c02280090002001c70491031b2d00fe0a782228063001c001961d17864cc47c84009807e0794048800300d20124084803100de002401f84b70002018c0018db31e7e01d47a280290bc2558cc5a81a9116a64ac790406f80d200fc0f28091023a01ba08dc00100c6046a037c1090062002401f81e50122000403180031b663d140148cb10bb606a45e190ff00dd04260048069014310fc000400980d200fc0f2809100060024024c077334100260848069007e12dc0008003014200a4004829f0fb6012499884871e76178464195631cf622cc45a98b510ce215478e841b02e20b74557820280130424034803f096e000c7869563266222ac0048f0e821304240488069007e079408ec0770127033c049410980d201b4050c00326620282082c027000211ecb0c960d179622b43058277103631a45fc93ff0efa1e2433f816d0171028601f8da50fb636ba034c03f096e000403180a100d2041401399ad1e7e02840828069007e0004031800326623d14bfe87fd1cfd0416034800300021a5c15040db81fe1122034c105014200fc25b8001000e000c0848027335a012499884871e76176cbfe81a91786590473c806902da69843cc8f1b0266036c7a04109820a000c0008697007e12dc6d69563115600249988dae820b028408280032662009c00084a9059e00fc0f284b70cd60a1c340858b09a65d3cb2088ab02da228c1408859110a009c2b884b7000211ecb068615289a04ac27594c10f121364b8e8f1c820b0004254868100061a5c01f84b71b6a0124b1184870bca5e046d781a9020902860008063000e028479641058f3201a2050c0a1007e12dc000866b0682001c0018c1700924cc42438f290bb606a45e18b4100d205bc0b687991e4e3c5c10a8f2e814300fc00180010d2e001c0508dd50bca012425b9331090e373c0d487992f0201a645988ab11ea228cbc580688143001c00180010d2e12dc0508dcd2ac622ac004821a81f312a40eb403f807e03e400884b7020a3aec1f48060820b004400080631d9200fc07c8027096e000c23d944d043a13940af810520aa04fa082c00100c63b2410e815f004e583430580032eb6644c75e40f98022047a06dd67f11f102861258000807f00c4008803f01423b140368001000600a4947815f00c63aec7648ec3053e444c44584e5321a3992050c0111b2101b6c0b8000807f004400080030d2e3642008c007000600fc0638137090e46e4b6c800304a60954024848702120004335834100c6197c143924b05c60abc5628921242a146406d96d68003000c008806d059e01140008077047d00060008003000e64f407c8003023a121c99880a1026a2f0c45580030052000408284c12b0e56cc79e411d800603e40008f1f266202840368001026a176c0d4811d0a6e05c40988f3c826b00047a14131800601b4167804500221ab400098e31cf904160368001000604143ed8f48823b01b42ed8bc30352)) (q (ReplayFast.packedGroup 6 0x6f204bc08323b200c2041c07500c6025c04181f303b2015427b809c83b34cc427b811383ea02763098348810b511c8f481d88107025c018809d03e601241509121007e044c1298e690eca11443098115034208dc12e86c90f2226cc5268085010662ecc928a9d159a0e441cb8aba84bb0a8408982a4846f28b4110cbf30f21044e89082a1007e169402a802f0122065414797c1011e125c08a81a102ca14549a096c508a2184c4ef8a2520ca09744f88a2b05ce0bcc5028a19046e0d641f8822100d2230c2f1811301ae20f2150c1f300924e9c0e681d302fa00bc89082cf061a14549a08905007e0a84129879102e21d944a78a3105e6287420f80688543037ca048015069d027601880970546027499881f4813b448499880930172039c30982a10d920284bd588cd118e41fc7ec83232e561234005809c85434cc404980e70342184c167830d01220a84152d1c9050a6402150c5152682024c89080b901ce0594131802f032a0a3c047849709320b0c96282191456278430d906505410a8e01896f700c102760d08fdb1fb20274a6a829906f20a14892409780c6025c1a68351054a061c15181ce854b0244152805503c603421a8c351012d0d7e0ed825b052e25421a8c06f06be07ca1a6cd91012e36bcaea8827112a0b5687382308547439c151889283c3114c8d140f382fe051424f970926460784249834d021a086463990fc812f018c16a80910062025c079809303ea061418280d1011206a430182a504a6076c073819502ca24fa079c699012203cc15981db06c2075c0e7811b038606d425d83990ab605942eb8253202633d4bef8195118e07fc1a889dd2caa548c1ad841303aa01ac3f587df09d2278c4f2886b0e590d86024809101e6076c1598361021204d40c981650c260dac1b2825286d706542bf436181e60d841298e6906d6180ca7d920501b50dae73482530122076c15981bd06cb09ec2394361812203cc0ed82b30266065401f85d708a2184c52589df138e291454a937481e705f4099802f01be03cc7c083653489025e0488097012607d40c280b90352175c1b081db01ce05941b58253032a27742fd86c913c10dae0b2855529f6231c7ec828533010d8604881e3855e078a16ac2d5006240440cb998f09ee121c27e8197026603dc95690112b1e61fc2ce85f320690b560189011032e663c27b806b0f76121c0cb813309fa03dc956958f06ca61fcb46959305a90d7e8ee95d486bb5f4c09843558f4a1b2426286c130ea5c1c22087352cc90d460d4964e8693114414b825b12e90ace89682b28687605408e43418eba1d940d5433f82aa605409a433d8eca09fc03f8aa5103e12447fc914a86670114044432f808a061215bc27f056d0cb6011812d049e451ca3043238eb619d218fc453084d0c66c8f84a0862f0594bd5883734590c56c0a80b8862312643318661240e11aa175ca9905d62b1a15bd57704a5090632f828b070a67641208c6284df084c01382b6808f09bc48a8403008e683a183c8a501c90c16068901101710c0e0b2816f04150be6098829f07d2244a157c283070a4fec0bf849f028a09cc00b828301be4fecb6a923302fe0e1424f856b055e267c9f58273069a5cb2136c2730d7209b217bd2bf22690bc60cf837908610bbe86a825285c74dec413938a85570aac10942dd8aae0b12072c4bd01c9023602a808c848b0a1c12242d9a39a177216ac49f10dd0b4e1199284821712b408542d18ad65392166c17105f109461b8825085971294d0542c986225a8a162c4bd0d690b0e2628756858305a427f8b7c8577479c12942b781120f240fa42b5833e42c443042b390c2061a155c1f500b6060a063c0c7009101fe13f807e85530d2c317945885430d0c1a7400180021b1a14bc001340d0a4600083b88503000453d426980024972133c001166d09960008fb084c7000459c426180022ee212fc0011929095e0008c8a84a7000478c424980022dba123c00116d908fe0008ddc847b00045b842318002376a117c0011de508960008c9c8443000460c421f80022f9210ec0011839086e0008be8842f000464d42158002327a109c001199908360008d98841700046c242098002377a102c0011941080e0008c9083f700045f541f5800235220f9c0011e69075e0008faa83ab00047d941cf80023bc20e1c0011ec907060008f56837f00047b341bd80023d820dbc0011bad06d60008fa4835b000464441ab80023ea20c9c0011f4506460008dd8830f000477741858002351a0c1c0011a7505de0008c6a82d70004637415b80023e2a0abc0011f0d05560008f8882a700047c7415180023b820a7c00118d9052e0008c70828300047c6413f80023eb209dc0011a9504e60008fa6826f00047da413580023d8a098c0011d9d04ae0008ef4823f0004776411d80023a5a08dc0011d4d045e0008ea8822b000473b410980023a92082c0011d4503fe0008eaa81cf000467b40db80023a1205cc0011a8902860008d4c812700046844089800234a203ac0011e4901be0008f3280db0004785406980023ce2030c0011a3501260008ec0807f00047984031800236aa014c0011e6d00860008c1a802b000460f40118002372a004c0011b71001e0008b7280073874000c0070002018c33580030022002405e802108f600a401892732662) (ReplayFast.packedGroup 6 0x32404b808300a2066c07d812d04fa20844338515185e24141279425035503ce079808281f7027404180f30379025e02480630106014404b84832aaa4a248a28fcc812f03ec04e8063012e020c02882310012082c28a81a1062e082498484972d8906763b281f282af145448281258446023207dc03101062e1c02840978106014404b81b704ae06b439f40c184f60b7a04ec049013a01dc028808300c60b3c2238091018203ec129828102ae15c40ce93310196049412f811b1626120ca6f906501fa006ca23412580ee15c40ce82810196094c03187650249055e028806302ae014413f807d10323f6c7ec9331029e06840cd873b012a122c0a1c29902860de486b94de833730bc05c41938aae05bc2f1875b2d5647fc46380051fb25caa0abcc2f0369053e6178104828b057c0b08105094646c2089d163007d030604e80510106018c2b481132aee094c06480c103ea4e84a6f85151042207c00c801b120a220442981d52bf60b32060c0832aee094c04e811302de15c403b827f2b16208440f888110a6053c04180c10e52241410240c1813a044c02880832aee094c13f958b104241fc3b280c9059e111c019814501821934b5c8310828b028410a8144829f5d64178934e829b16d49544113810600fc079d9f700a102760288083059e111c04e81fb0e7e083204ec051141e03cc04e857100c6020c0488231060603ec129819d0eca044c06581258442253a089c051005a1224280813333de41ec15080f481f70144041878529bd03ce04180f300a2129c262814c81e7032404e806300a2020c0488007019600cc28080f317e608c4129876502e2037c2b882090f22178c20f89ad129e26641fd94af07a503ce06f8501006615a416784472e6a05fcb84840526b2426c07d81cd2e0e4b141e183cb04720bd2064d331010503061518904813b014416784470106025c0db82570e7d025e04184c532ce0142041c04900de020c03b8051012206a404b80cb0192076c060809d02c2045204ec4bb127e0274031819904a607cc25d86bf0e76039a064c5010066024409280c902de00fa064c1a909760274060c70700c1027639d80b8812f020c0289163007e0144016848924f2139423284952e16634a041c051141e00c2028c07500c607cc0418051013a018c04b9331204201dc02d905701820764c0a92e101b5030612683d4812f4cc403b809703ea0ccc30995d103d611e45f0409d80c607cc060809d067e020c060809d00a20154031807720ae472c06480f3006e009c51d828e81e7064c0de837b0209032602a807720ae066c0cf80c90a7201ba064c27d00d9027604180c100c60272060c06300a2020c03b8097008a415c0894097a2f20aaa028c08300ee024412a8051018214549a081570192060c031814b029e054426a81c101e60cb413e824f227612bc23c8865084623b412981530026006c04b8085810a4e120abc09104aa014406081830a2a4d04041807700c6052c0b5814f02a2135406580f3095e055c9d081451032207c1298fdb1ff2025c08e81a12f5602540a982990d922644b6240978ad25eb404b8383258903ce0318515268213f42f3824d0cda243c3d587af258a152c818949d24f6094c200988127be0eb2060c08300a203cc0604145a742207c7fc881d102620647ed8821110205bc011803704fe1d9484b848d09221cec0d381a50dca161c0f881ef07820164382835281e705440aa81a909761cec180816d02c2055cbe38252818309540288182813b0244bf6405180c607cc041809100c6014423c90070549014602882550122020c03b80cb00c61304c2b80c1095e03ccaaa8629324a02749558027059e5b1c1a1830d344a1bd440f85031ff205144bd81d32f560d320e9d7d301cd0516397854681e7030402882550122020c03b80cb0982076c159895b028a07dc40c81d901e611fc04941458122076c03b80cb0566256c2608027059e0d0cd128819069a03cead9847f0309030604182550122014488781db00ee032c159895b09fa257422b896100c61142028c08304aa0244031814500a211e480382f280a3018c0418077012209540a284af0982615c90580c10ad214547f7955511da241435b801300a2173c0e980f3044a0c340d68bc117cd03ce95580df258e0d3c962831c818302440418255028a009c079825304d201fc410907f06920d4410d821f023e024c0c3813129960304ae64351804e09a403f881f1ff20764a7d833f03090d261678349069b0d7404940f38106024412a817f01e60d34049818709760d44098827d122614e414c819f2c990d46167835c869b018c0418077012209540a280cb013a0d262608343283e206440e95b3112e439c0c24343afa602e20a2c0770196018c0a28479200e02720a2c1810ac64c8c0a290b109fa1304c2b920b2b4e03f4962866d176a0da493d425580ea413c04180770122033c2438f81209e4cc404182cf04aa0ba43118bdb06860e2cc17434380de031cbfe8114864705b4bac4315a25e124419140c188ae0302179c1d92ba204c40b7929e824b4aec09294728587507c4e142a5aba201b2151c51706a90a8689f936c83ef009ca7781f684bb024c05c8bc10141025e955817f04324b1a041c083012e097403a428f8686036a12ec06303e608dcc0a806c846f011403041d9862a)))) (q (q (ReplayFast.packedGroup 6 0x3f6c87c82990199038608084bd00462df440c8fdb21f20a6404680530d32031c03580d78cbe0a1c16980cd83d2492a046c06d0046040425e80c700d60a7c8d68913104e206c5be93a107d2016e810811480a70334046805b018e01ac04881c300a630bc0ad40539926014a066c0c700d6016c2b880cd0336023406380cd0112255c02d806b0122060c029d00708f2014a066c101019a031c035805b0c9e008c03a85e709fa1574251911720464bfc305815f03321d5403c825301ae2082066c0c700d6016c2f380cc80a7179c27e98850aba1454476916b0cda1524029840d2589033622980370202193c25e80c700d612fc28a943b1ea102360f98101097a0a7c13e89132926182c16780c700b601dc88b826f0305016e08080c70122016c06480e10d3201dc06686cf01190386036805b807e016c064c0c700c1016e0f980c900b6031c03585ef0202008c09780fb0a024a74167895701c20aea07dc0c700d640840f281010c9e008c25e8699023a05dc0b58b7d0582206440d83791fb6043487c8479053212fc28a8e9101f5032601181010192689440c8fdb022a080402440c9818e008c080806b2b620aea063c101002604942438f81209e0ba41708103209e050c0968125007e01d406480c682874cc40374103a596040a096d16300ea04b499887fd022a5ff4037412d824a020402440c9804e0322092c04500ee0244cd0410d804600dc408882726e100662798018819759ec128406b80ee02440658125019a472c086806f00ee024409280cd035e01ac1af412580de0184086949f1056214c413881b019601ac0808091024a094ccbb945b009207cc1258a7700d1049600a82cf12ae527c41588d5078a01a4acf80492c0207cc070805b00e904360358114819701ac08a806100de008ca28803e80d701bc0308101097a01ac06580df056a4c84129873b02da0122065c1010d3201dc04885f502f6158c06f84fd25ce42c459091cb20864c8c46e90ed275e0844afe80cd0f1a005cc54922080d700fc0308023020212f434c807701221554383806b04a605cc39d8079033e206440f88231fb63fe492c91ad33360a640868125019604ac0a1830f025a18ec0e7414388a605448e691e7039d04b625e8073061e22a40e7869f0d9626ea092c0610e0e05cc0118079103e3fe4ccd8125042e0854bdb815312f6532a092c09100ee01843838101097a05cc39d819f004601e440c8fdb235a207c7fc999b021a05d425e873b033e04b2086c0cd02623c54097853a80d701843838101097a043417c810100c201dc04880cd004600dc34c8179025e503c120806b301a01b2086c06102021a6403b8091024a067c0a1810d0f3217540a2817918c60f820a2c0cb0bf648cc3d889ae828702441578179025b04bc610412580c2040425e8b6710562354079810d025a17e4092412d81220aba092c10100c212f45b3882b11aa03cc086843b07da06e4b6a82e72a250436383812b040a06e2079c5552c210386280812f0dde0a0c0c58219003a038406e80f7220e579c18d80f28203004c01440c9a73e032440c40fba63611c2079c2d3069d035e83f867a8193228c7ed84bd0191033e0739331021103262eb855503521b54abd936e80d7004c368806b03860dfc0eb40c188a60c3a05dc28b0cbe1294ada83092781027606f82b1050e0c9cbc696f12d7a072c0a4801726b1025e106823106ae08fa04ad7cb04a5020e26183270f425bc2033cf0309860c9cbc696f1080a077419d810d048661e202cc2953401007e145801e80a304bc28084a703124e3c2e680f7052e096c04a401380c607cc00980512fc20162032c045128a019a02cc06f0106019412980590d7e0452041c06500260144377801d012e020c037409784fa5b740364083812e06bc25d808300ca0edc01f409780b20452042c283305d0196031801300a2021402280650bde00c48b88501025e06242e680f704b60a5c01f809593da0f74153406580a2283c0098085008a0164048823d048e082c0c88009019a084ca4f8827105a41a441f8867025e472c0db824f00ca094c0c5940f0249019625d81af04f6030447b95cd227a4dcc208841701b2035c30686110ca60192042c01300a246cc0184083a2da014202cc0132f6e014200cc51305a1004e04b809d0106014403180c9003202140e7821b043e04c4732809307d200dc011812d1042206440e881f20fe3f6c7ec88131ff2120ca6f8c2f0026047c1278169201244ec05d809900b20a6c14e835b0eb604048c940858032027404b806301060144042811b038606840b08515185e06d40d88851261268b424b96c503a9021600c8091010601440678095034e537c28a80130036021204ac097019e0064064808300a2053c0a2819b03425084011814d1032122c7ed8fd902860252067c09700320274041805101b630bc0de8193261250bc78a40198192025c03b809d0122033c04180190262055c04940198192025c03b809d0122033c031808300a203ec0e181f501e6537c28a8023036a0064482939f02de0754111881f0bc6108c4a688531356265c0ff905f033e0f1a07dc0830192027404b805101f606940d385151209069e04b8571019201dc04e8091019e049412e41a582de02249d0848329be1454410881f0026241483f8ff91e2a4cbcbcf831481f7) (q (ReplayFast.packedGroup 6 0xde0288037059e011c02a80130016024402d8139202213f4068959d32f10146028805b808e00dc006864f00b61e6416785a5010d01460098053047d00de064800b007e011c01b800d002613f4ace8d3d012606fc03580da808f011c0058051005e01cc28094fd0172065c0324073801600fc028802f008e12ec2d2800d002601cc04881972022023cc7180650186043c0df80db0382193c2ad845310ea234cacf84191e29019625593050111014602384bb001a004c005805300e608fc0db82130012193c3fe808122c6082c10680110ab6114c43a859311a62384acf8209078a094c140920f2c8a0e9402840478016014c0238a0f036e458c1094047808e0b3c00680130016014c11f81b7042600443fe8045041601941064047859e002c0488047011a0c12023c2cf0016011403a804703520ad408f4047816e011c3fe809a808f02dc06081972ad6011a060c00d0026002c09c80650209011e04885a5059e01140ed800d0cd6004c1298047022e058c36789e0816f003422982cf008a004c005811f045e6544b2880b681430304006409b8016004c09c82ef008f003420d804681275f5c0e0408fa2a24564044408d859e08da043c0130cd603aa035c64f063d01962ad8544808f09ec0069059060e218a01ac053006e0192007d29304a500360f9800b007e014cc0b80308017032401a91b5006a00bc007800b04a60654be080c30092435408080870019006e07a80f701ba5b42006c101097a07d408d801b006e05940eb92c925824c5406a933e8017002c0b8804880170124080806b00160454006808d020200bc01a84bd0122037c0f193052116067c89a882b10a64d3c0238b9f0bda0812023c035008e0402046c0352bb60182043c00b022901ae006800f006a01acaed81f480d7003c00d81d70bae06a40068101097a575417b8827022243340f6801b03ae06a42eb95d51056214c0ff8037006a040425e80910236076c8f18397050a276a028c613101d00360be800d022a003c01a8101097a02442ab800b034233d400d828503ae076c2eb901312a607fc463806a801b05f400780350202030c04380e703ea002e005800d00a1021e0be800f020212f401b80870236006c2ab81a10402075c67a91e3104e175c8668a08810f05f40808037022a014625e80510015003e01a802f2a06057c14983bd2526094c34b84ad0cd6040425e8073009204540308557034233d4100803700364d3c41392c900de01a400785d70d964efa035c3b12a4500d6080806d053e12f401a806b010e4e9c0cf809b104e41a4b4982ee810f01ac01a806d020243541299693010e117c4708307030d01ae01a8caf03e500d60368101006a094c0359693010e117c47082dd1cc901ae00d803504a6031c03680a103ad00d60639293012600bc0ca8289011e125cc0880c7020201b414f84bd0c9e0454035808d02aa00d40a8408d80da04042ab84bd0c9e031c22982db26f60bec4778fc90f2e023401a832e811b067c04682b2818f01b408084bd00e60334413882f20d2031c06b811b0c9e5a4c0f082533022047206bc013018e1694080806d019a20ac46a84bd035e03cc07540cd853e46b499a928301ce011443040c780da4a4c129866b01433294050400b8aae193c25e82e3061e002c423972a81430404024841d003601ba049c01b03ad021e080969311c23f6c45282c501ca46b499a8fc90aa60cbc0cf8797011901ae035800d00a3003c964404781920a1400d805104a6117c4ab81710eca12f42b4866b0ae200bc9d392e501be05f49918093039a0e3c0438299055a0b949fb8047258a4d6441384e50c3e433450e89c503f254fa049c2850ad24aac01792e501be05f4991838f260a022c24c871905a64b12045d1070f3a1bd2028d0d50191011e98893a6803707cc0648047195e197c064828d01220154063808b05a612b40179353048a006c00981b2808f01440648101018e197c14684bd0026024406692ab005e024c34b91f50142011c8ae80cf8dba1bac310810a8143014406484bd018e02449558093014204cc8fa967f0d2e088c7f840a1846a04cc8fa92ab14a217b4ca6967f0ed6042a049c571012200bc9a98e6904a60a3452884ad04c6024c073808b0aae06841228cf5269e08d405086cb2f321fe43879724819b32bc06440c7a5260322035c1a126f61ee2032d331042501460648035994a01ac01a91b50386193c0288045011212f422980732042019406d406b802600d48da81be806b00d4028801308fe01aa01ad021059e0114028845300261694048813b019e12f401a937b0c9e65c40fa403580260b3c022813b053e12f428a84bf0bde209c4778feb266a00d40cf84772a321722035c025104a00a2032c55725be21da028c07500d603242f78065018e19ac2b88050818f01940098053018e08fc132922500a665cc11f40c7818e03260298030818f031c65291b30385031ea0980c719260722063c2770b9a063c2f7900d040e59c401081e680d701d403282670391016e01b829f0d4d014e02d80c700d6014c0808699020e00fa02dc05b0191023625f833080b7031c035810100a6023402d80cd274220647ed84bd21f20a6434c80d680b70384063805b00d503360708e65011a008c0298101097a1a64063806b0122197c14382d3055e094c0b980791032) (ReplayFast.packedGroup 6 0x3c0c30b900b055218bc2479063068a0b2c0ee4019a142101c2e54017802e0112007c00f000625640168055003100ae017802b000625640078131005a015414692ad003206f2015d41d000500762569308802f02f40014005805a094c0308003000a02d402c86ad31be01d2002c06126620014030800b09ca000c016825300860e14029803f02de016c32f896b33b20a2c139801d002e02a401e807527fe57dc900881f08f2182c7fc802b00d60fba01ec00312d6005401e405b80c2002c02d800280a7000c8b1806480870184005807d00a500f62448043007a3f9c05d828b2d7a102c053979280fb09240308003000e001401682530d5a0a2c065400580c2002c00284fd007d0016018830300c2002c272807d052200140408582800b079446388cf1fb2208c00240818bae01ba03ed33100c101ce280800a80d7095c43f820280cb01d4cac86ac805b018401684fd001500b60058003007e00b4018910300b71ab4029c50100e900b600180bd00da002c27282790b3e050a013c16d02e206da005c003017a01140058048803f0604105400b808e014c00f82530016011c018802d004e057c9ff882110ce007c129805308361f5c16f402d805a01d200fc027033200b400f80748057000c35680bd008a197c145815d09ba154cb1c87550efe2f140ac401f80061ab414596bd017a04cc013817f0056016c01f815f00864ffc40c8fd9090e40a408a8557003e462ca61405b808e00c2013c02d00ea011c013803080a30c6c03540278006016c09980f7007e1ab4957801d20aa010c0158ca702460144032831b00e6155c01380030d5a010c01580bd008a689440c8fd9003f197c00f407384c2197c035d1373191019602d803f04a6014c0018051026603dc957801d00ca106c3568279004e0c4c194837904ea0a641cf4065800602f4022804880b7000c05e80450092000c35680bd008a011c82a92af01aa243400e805b000e064410580651fb2213c03582530502068c023926722be0822035c65f0516598416440658346156c32f92d7028e0a041bc98a480b7000c35680bd20aa4abc06a890d005a009c03293fd22be016c07f406580061ab4486806e80b7088c0554053800602f40364051800602f402295e504d2592c1294047b00e000a01ac1cf0bae075a016d4fd000600b405e8045022600d483d84890c1661cc018806d03e609f402340358062122400180bd00da018c0f9827d022600b4234860b008a01240b7807d104241fc33b8491091a2064451809904a6598c0cf86652ab20b1c01a8fd500a2014c08a81d1070a01bc748973b0bae16c430e92b90a12083c2a64053800602f40228043027a537c0ee4051800602f40218345066e09648144047809207cc014816f077500d61a5833b000602f4021812904b261f2005c2790061000e0058002800b6894002811525ae01ba00dc0bd0ae2079400c4011817a15c403090e503ca006411893a1103e214c40c88a31fb200341678011008e0144132801b006a075c08d8bf3233e07541bc934f010a094a028d5c10476075c28492da806b02f42b8806121ca079400c82312742207c42980472f96094c9a7800d04ca006c01a81d6808f067cb78403597e601a200dd3a1103e3fe442988191fb2175ca91887f0e02006c13294fb04a65f2c08b91d30656068c06c81ff09da560c1be401ba742207c7fc952310323f6400d819d04a5006eaac82b12f960a0c04296af06f2067c1958013023500460a5815102b6070487282b10036004425783572742050440f99691ff2154c897815317e600d40aa4019801a473403a400d801a018400c806d009601dc06982c31042206440f88671fb2214c0248063009e130c0578299008e09dc14582530836093c16b404782de008402784c3015a067c781804701965be4129806f0bae0cd2023c04f098602b40cf86fb022a11dc8cf824306f209b200cc00d0096006414680308033012c00c84c308aa011c1358031252632bc7be92a4808f00640318031057e013c32f8273046a4cac4b484c3195e4a940238747019d011e261804f0ade1b84121902e8033130c32f93ed20c6034c94992a5051a47ac138400d8032013c78182cf12ae0ac402381f32f1a0c9c1438233046a4cac0068066808f018c0f9401980c2006c00c881f11324ffc33590e505a9006e872801b041a0c0c0b88094803705cc04a95e480333fe4030801b08aa439433584af059e0184023996917e6154c028912f00310146be98208808f19ac1df8096803719ac872801b2fa6025a01bc18706ae04fa00dd0e500365f4c0c84035a9f6004c129819f0165006eaac82b121ca0b3cb78819f002600661ae820c802719947fc8853059e255c2eb94fb240607f412984e502220a0cbb4808501da0b4c00b94c3079a006a006c019013a0e3c281808a8017002c01b800d00a2011c0098053047e00d4327829f0d4e1e5c336403780a200dc029819080a3448401b806e808f014402380370269014600584fd001603242559301008e002c06484ab020212f401b80510bea061c0c2805b226a067c071912c80b7011c064800b006e0034413889521ce5f5c0aa4051808e0324080800b006e4ec40288553030a042402d80c5030e080441780a122da055202dc0c92022002a028c0c9001612acabe404781924484005c00b007d))) (q (q (ReplayFast.packedGroup 6 0x5c01a80008037005c0308229081e44ea000c01b004600ac108802d007a094c000897d13d6279c3438685094227d48f5839b13d100f62fc802105161dfc03180570079010e2fc812f0042018c13b827904a610f4a1b877f00ae006c015803d977a1fca00ec01700c2003c12481df139a4022008c0090bf204bc113940f0016003c0168001002e0042004c01700c2002c00780090086011423f94f5113a208c4ab801528ce57dca00827702e600f40658252801700bc007800b03ca001402a804f003200740268063020e00d4cb08063002600640f2808300fe11dc043825300fa106c4b6404d809645b403a401d8016093c002400b801e13f48b6800b00c201d4025801d009a013c106922300cd01368b684fd00ea012c0318107031a6094023c04d015601a200ec4fd04ee0074029818d025e5c44821401d87d20832007c00f003a012cbeb8074803b605c007c089194a003c0238060801f007403a80550116003c01f408b8006047a044c04b141e01d2006c04b00e9000e0068002800f001c075405180a2000a043c1670005021600383fc81071bec0014081800e0a5a03fd0eb000501f6003834680ef39b4001406d96a2000a035d4b10005012e00180070095019e9f6800280b754740014059a43a000a029c8d70005013e00380d2809b001c1114045800e0702021c007037900f600380da806f0b1c0014035800e096a017c00700d900b60dd80028057027c0014027838a000a011c0a30005006e05280028013001c00440198986000a009c04f00050046003825b2fde0182003c00322f6012400880070229004600980630021004e0f980110032058400d81a3000602f403080192fa601d40018015017a018400c802300f2207c15e916d002600fa00dc01b00dd00460148003003201dc003869906ae009c0158011023500ae001848316a2001c11d86fb0a2657042618015059e255c25285a924c200b488b83190d1a0bb4b1c4011800600640b0807706ae1a640178011005500be8b680278006006403b835703e61a641678957004e000c0038066804f000c263801900ea50e4b4a84792d8e07cc001801b31c9007e23f80608037018c0f98003003602f403080192fa62ea403a401b8006006405e806100365f4cae080748037014c0014019805e00c2003c02f0062000c00c802f00b6094c00380bd00c2008c00d8063003e01d401a816d00f2207c4298027033e0744be981d524ce075a013c0032cf2006a00fcb690005006e001802f004e06ec01b801b0a5a007a00dc003006e006401381bb00ea07440cf80bd00c2008c017805b04a6130ccb0801b006a05b4b799266806f000c00c8027037601d405e800d007d009eb78800280335edc8b680030106000c00380190ba22f140e8856922d50066001802f00b6094c00380bd00c200dc0218019035601141044019800e016c0178019006e1e44018800300b6094c05e8061000e00bc021841f0682009c011827f00fe208440f888110a60c8c0ff8379033e10c42fd82ea806f000c02d8253005e009c03581ce8033000c02d80070f22094c0178027017a018400c803d0462073c0ea81b5006e107c3af8553129e266488586ed06c6044406f803326a9006600180070ba22f142638018807b000c003804d007a17ea026c00700b6094c1a097f88087009c1068043023d009e13480270419007e00180070256007c09b4037804605cc62282ff03a900ae02c81b4803f0d5c0ea401b800600dc0eb40078006006c2f9802f000e02fc0dd817b235d001e00d85f3000e15b403a40078006006c01587790eda007c1678957009a001c04b86c909c61bd487e862922c9013600f8003017a0184be981f28057006c2f9802a806b000c05e8061059e08341ae81ce805713f4a47401f8036158c1678957027a00ac36580f9064a20a4450827709ca13e4305815f00ea509c00f401b800601f4001801b0d961b2401a802f017a018403a80972fa602140da401b810201340f98003007e006c0244085800601d405e800c8103000c03ec0bf037611142fc81750455013601a802f009a000c05e806100ea5f4c00681b6806b000c0178081090600d4026807d21820af400a82cf12ae08ec90590630a1214640e58441033e1cd4018803f00de000c15b80bd00c2008c03d881f1ff2206445180490aaa05bc2eb95230b661d5497c4081800600d4026807d00a7018c0178231036a073c0b78010809b000c1678957017e06ec22285f9009a544c1168053024101f6b05800280d700440da4065ab82000a01ac0032b8200d402dd7cb000500d600186cb0d9200bc12997b7012e016c01a81b480b7000c13480bd00c200dc011807f103e3fe402c91e729f608ba02cc003023e0d5c09c4035800609940eb84b9017a01840e78035274208ec8c788190a12067cbb94053800602f415c842f05f900660e880b1057a0062022c1710087008c19e403d83a2131c8d2402fa1ca000a010c003119600bc01081c7009e191c3d985670ce100be0e385ef0a2a1722010c0210a2a071c2f888cb098e41f42e385c92b6e125c2b387a9005e013c83195c108ee402c01e80750a96012c81386b30d1900f6adb88cb038e17c4831804f098e11dc9fc862b24fe096c476802f2ce214f45c6913720320ddc078986c805f071c2f885c90f52131cb388126805b) (ReplayFast.packedGroup 3 0x9e403c8821103a219c409808105ae104420b801f00ba017c01d8039023220cc10e880a800300bc031812f000203dc1858019002a00242fc801108f201acaa185510a26146439a872f24ea014419040118016018c00080090bf21eec00b8075010200d4008827904a600fc3bf89ec8023005c040806100e20094229802103ca002c03d94671042206440e88011026017c02e803f005201bc01c900925e64f9c34e86488013008402340018042018c0048001008d002607780e900260d9c0044001801e0004018400980260064ac0400189ca0024008800b008600542798503003a49d42fc801700c204bc007824f0036)) (q (ReplayFast.packedGroup 2 0x11a2002c501006604bc00c8013090601b4234900b2432016402d833901ee0b649ae400380da17fc0098019006e01dc02d802701fa53749fa40018002473403a800b000a000c01f400580020014024400380aa000a000d1cd001e00c400b806100ea010401281e50032004c000815f031601641298299005e) (ReplayFast.packedGroup 1 0x180010096019403a40038002012c03a80730002000c005800f009e019c04287bb006e001a001c001001a04bc00a80330a0259d400284830006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45686 : (runProg 6 (evenMask 217) (s45686,get4 s45686 0) p45686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h52 h56 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s45686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z802 u8 8),(R Z5098 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z6345,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),Z7067,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z285,Z3603,Z285,Z285⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z5414 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u52 Z1837 52),Z6564,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2784,(R (R Z7319 u18 18) u82 82),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z520 27),Z3854,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1254,(R Z5859 u56 56),Z1254,Z1254⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6778,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2952 57),Z7481,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4809 u8 8) u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1475 85),Z6094,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2350 u38 38),Z6921,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3200,Z7720,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z821,(R Z5153 u56 56),Z821,Z821⟩,⟨Z1623,(R (R Z6377 u18 18) u82 82),Z1623,Z1623⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7090 u18 18) u82 82),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨Z332,Z3663,Z332,Z332⟩,⟨Z1167,(R Z5505 u56 56),Z1167,Z1167⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6628 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2824,Z7361,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z592 74),Z3891,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1355 u82 82),Z5970,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u99 Z2214 99),(R (R Z6803 u18 18) u82 82),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7520 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z726,(R (R Z4872 u8 8) u56 56),Z726,Z726⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨Z2380,Z6944,Z2380,Z2380⟩,⟨Z3239,Z7768,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3445,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u91 Z973 91),(R Z5264 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,Z6456,Z1650,Z1650⟩,⟨(R u52 Z2663 52),Z7134,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z390,Z3719,Z390,Z390⟩,⟨(R u85 Z1187 85),(R Z5721 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6715,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2856,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z640,(R Z4752 u8 8),Z640,Z640⟩,⟨(R u91 Z1384 91),Z6010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),Z6846,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3117 57),(R (R Z7556 u18 18) u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z755,Z4910,Z755,Z755⟩,⟨Z1526,Z6282,Z1526,Z1526⟩,⟨Z2424,Z6980,Z2424,Z2424⟩,⟨Z3268,Z7846,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3542,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5363,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1752,Z6494,Z1752,Z1752⟩,⟨(R u101 Z2738 101),Z7171,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3810,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1233,(R Z5783 u56 56),Z1233,Z1233⟩,⟨(R u121 Z2102 121),Z6737,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),(R Z7445 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z673,(R Z4778 u8 8),Z673,Z673⟩,⟨(R u27 Z1404 27),(R (R Z6048 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z6883,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3175,(R Z7661 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z775,(R Z5069 u56 56),Z775,Z775⟩,⟨Z1547,Z6310,Z1547,Z1547⟩,⟨Z2450,Z7022,Z2450,Z2450⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3340,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z806,Z5115,Z806,Z806⟩,⟨(R u91 Z1596 91),(R (R Z6355 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2537 u97 97),Z7072,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z295 u69 69),Z3615,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1129 85),Z5443,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z1859 108),(R Z6606 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2797,Z7338,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5871 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R Z6785 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R (R Z7502 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4826 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1483,Z6106,Z1483,Z1483⟩,⟨(R Z2355 u38 38),Z6927,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3204,(R Z7743 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z826,Z5176,Z826,Z826⟩,⟨Z1629,(R (R Z6383 u18 18) u82 82),Z1629,Z1629⟩,⟨(R u99 Z2632 99),Z7108,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z346,Z3670,Z346,Z346⟩,⟨Z1173,Z5587,Z1173,Z1173⟩,⟨(R u101 Z1939 101),Z6656,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2831 u56 56),(R Z7375 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4297 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1368 27),(R (R Z5976 u18 18) u82 82),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2253 108),(R Z6821 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7526 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4879 u8 8) u56 56),Z733,Z733⟩,⟨Z1511,(R (R Z6238 u18 18) u82 82),Z1511,Z1511⟩,⟨Z2389,(R (R Z6949 u18 18) u82 82),Z2389,Z2389⟩,⟨Z3247,(R Z7807 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3460,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z982 91),Z5297,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,(R Z6464 u104 104),Z1654,Z1654⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7147 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z400,Z3743,Z400,Z400⟩,⟨Z1193,Z5737,Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z6720,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2894,(R (R Z7409 u18 18) u82 82),Z2894,Z2894⟩⟩,⟨⟨Z647,(R Z4759 u8 8),Z647,Z647⟩,⟨(R u91 Z1389 91),Z6020,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),(R Z6860 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3138 121),(R (R Z7564 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z760,(R Z4948 u56 56),Z760,Z760⟩,⟨Z1530,Z6289,Z1530,Z1530⟩,⟨Z2431,Z6990,Z2431,Z2431⟩,Z3277⟩⟩,⟨⟨⟨Z190,Z3551,Z190,Z190⟩,⟨(R u85 Z1077 85),(R Z5378 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1762 u97 97),Z6513,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7297,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 Z492 74),Z3816,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1239,(R Z5813 u56 56),Z1239,Z1239⟩,⟨Z2134,Z6745,Z2134,Z2134⟩,⟨(R u121 Z2938 121),Z7451,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z680,(R Z4786 u8 8),Z680,Z680⟩,⟨(R u91 Z1424 91),Z6062,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z6889,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,Z7673,Z3181,Z3181⟩⟩,⟨⟨Z780,Z5076,Z780,Z780⟩,⟨Z1551,(R Z6319 u104 104),Z1551,Z1551⟩,⟨Z2464,Z7028,Z2464,Z2464⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5127,Z811,Z811⟩,⟨Z1608,(R (R Z6361 u18 18) u82 82),Z1608,Z1608⟩,⟨(R u52 Z2552 52),Z7079,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨Z1136,Z5474,Z1136,Z1136⟩,⟨(R u37 Z1885 37),(R Z6612 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2802,Z7347,Z2802,Z2802⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5953,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z6791,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2978 121),(R (R Z7509 u18 18) u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,(R Z4838 u8 8),Z712,Z712⟩,⟨Z1496,(R (R Z6116 u18 18) u82 82),Z1496,Z1496⟩,⟨Z2365,(R (R Z6932 u18 18) u82 82),Z2365,Z2365⟩,⟨Z3208,Z7754,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z830,(R Z5188 u56 56),Z830,Z830⟩,⟨Z1642,(R (R Z6391 u18 18) u82 82),Z1642,Z1642⟩,⟨(R u52 Z2649 52),Z7115,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3692,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1177 85),Z5625,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1958,Z6678,Z1958,Z1958⟩,⟨Z2839,Z7386,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z605 74),Z4561,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1376 27),Z5986,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2257 108),Z6827,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3091,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z742,(R (R Z4890 u8 8) u56 56),Z742,Z742⟩,⟨Z1515,Z6250,Z1515,Z1515⟩,⟨Z2404,(R (R Z6956 u18 18) u82 82),Z2404,Z2404⟩,⟨Z3258,(R Z7815 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3470,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u52 Z1009 52),Z5316,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1658,Z6473,Z1658,Z1658⟩,⟨(R u37 Z2706 37),Z7158,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z404 u104 104),Z3750,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1202,(R Z5748 u56 56),Z1202,Z1202⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6726,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),Z7428,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z657,(R Z4768 u8 8),Z657,Z657⟩,⟨Z1394,Z6026,Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z6871,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3150 121),Z7638,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z765,(R Z5017 u56 56),Z765,Z765⟩,⟨Z1536,(R (R Z6296 u18 18) u82 82),Z1536,Z1536⟩,⟨Z2435,Z6998,Z2435,Z2435⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3572,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5393 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6540 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2762,(R (R Z7308 u18 18) u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u74 Z504 74),Z3822,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1246,(R Z5847 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2145 108),(R (R Z6765 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2942 121),(R Z7465 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z687,(R Z4791 u8 8),Z687,Z687⟩,⟨(R u91 Z1428 91),(R Z6071 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z6895,Z2329,Z2329⟩,⟨Z3192,Z7680,Z3192,Z3192⟩⟩,⟨⟨Z787,Z5082,Z787,Z787⟩,⟨(R u27 Z1558 27),Z6329,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,Z7035,Z2471,Z2471⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,Z5142,Z817,Z817⟩,⟨Z1618,(R (R (R Z6369 u18 18) u82 82) u104 104),Z1618,Z1618⟩,⟨Z2584,(R (R Z7084 u18 18) u82 82),Z2584,Z2584⟩⟩,⟨⟨(R Z323 u8 8),Z3637,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z5492,Z1148,Z1148⟩,⟨(R u101 Z1892 101),(R Z6624 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,Z7356,Z2806,Z2806⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3880,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5960,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z6796 u18 18) u82 82),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4857 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1503,Z6130,Z1503,Z1503⟩,⟨Z2376,(R Z6938 u104 104),Z2376,Z2376⟩,⟨Z3219,Z7760,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z964 91),(R Z5218 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,(R (R Z6395 u18 18) u82 82),Z1646,Z1646⟩,⟨(R u52 Z2656 52),Z7126,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z382,Z3710,Z382,Z382⟩,⟨Z1182,(R Z5689 u56 56),Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z6683,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2845,Z7395,Z2845,Z2845⟩⟩,⟨⟨(R u108 Z610 108),(R Z4659 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),(R Z6000 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2261 108),Z6837,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,(R (R (R Z7545 u18 18) u82 82) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z751,(R (R Z4899 u8 8) u56 56),Z751,Z751⟩,⟨Z1521,(R Z6264 u104 104),Z1521,Z1521⟩,⟨Z2412,(R Z6974 u104 104),Z2412,Z2412⟩,⟨Z3263,Z7835,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3530,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5341,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1733 u38 38),Z6485,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2729 101),Z7164,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3757,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5775 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2070 57),Z6732,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2925 57),Z7434,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4773 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),Z6042,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),Z6876,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3168,Z7646,Z3168,Z3168⟩⟩,⟨⟨Z771,(R Z5053 u56 56),Z771,Z771⟩,⟨Z1542,Z6305,Z1542,Z1542⟩,⟨Z2443,(R Z7011 u104 104),Z2443,Z2443⟩,Z3294⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3579,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,(R Z5404 u56 56),Z1109,Z1109⟩,⟨Z1818,Z6551,Z1818,Z1818⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7314 u18 18) u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z509 74),Z3835,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1250,Z5851,Z1250,Z1250⟩,⟨(R u108 Z2154 108),Z6773,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2947 57),Z7476,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z700,(R Z4796 u8 8),Z700,Z700⟩,⟨Z1447,Z6082,Z1447,Z1447⟩,⟨Z2341,Z6900,Z2341,Z2341⟩,⟨Z3196,Z7691,Z3196,Z3196⟩⟩,⟨⟨Z796,Z5090,Z796,Z796⟩,⟨(R u27 Z1571 27),Z6338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2480 108),Z7058,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z803 u8 8),Z5100,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z6346,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R (R Z7068 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z287,Z3604,Z287,Z287⟩,⟨(R u85 Z1123 85),Z5431,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6566,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2793,Z7333,Z2793,Z2793⟩⟩,⟨⟨(R u27 Z522 27),Z3858,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5863 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6779 u18 18) u82 82),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2954 57),Z7482,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z705,(R Z4812 u8 8),Z705,Z705⟩,⟨Z1476,Z6095,Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z6922,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3201,Z7721,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z823,(R Z5161 u56 56),Z823,Z823⟩,⟨Z1626,(R (R Z6380 u18 18) u82 82),Z1626,Z1626⟩,⟨(R Z2592 u82 82),(R (R Z7092 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨Z1168,(R Z5538 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1936 101),Z6653,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2827 u56 56),(R Z7371 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4011 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1362 27),Z5972,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2250 108),(R (R Z6804 u18 18) u82 82),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7521 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,(R Z4874 u8 8),Z728,Z728⟩,⟨Z1508,Z6233,Z1508,Z1508⟩,⟨Z2381,Z6945,Z2381,Z2381⟩,⟨Z3240,(R Z7803 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),(R Z5273 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,(R Z6461 u104 104),Z1651,Z1651⟩,⟨(R u52 Z2667 52),Z7135,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z391,Z3722,Z391,Z391⟩,⟨(R u85 Z1188 85),(R Z5734 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6716,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2858,(R (R Z7405 u18 18) u82 82),Z2858,Z2858⟩⟩,⟨⟨Z642,(R Z4755 u8 8),Z642,Z642⟩,⟨(R u91 Z1385 91),Z6017,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),Z6847,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3132 121),(R (R Z7558 u18 18) u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z757,Z4914,Z757,Z757⟩,⟨Z1527,Z6285,Z1527,Z1527⟩,⟨Z2427,Z6981,Z2427,Z2427⟩,⟨Z3270,Z7848,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z185,Z3545,Z185,Z185⟩,⟨(R u85 Z1070 85),Z5366,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1759 u97 97),(R Z6501 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u101 Z2740 101),Z7172,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,(R Z5784 u56 56),Z1234,Z1234⟩,⟨(R Z2112 u97 97),Z6738,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2934 121),Z7447,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,(R (R Z4780 u8 8) u56 56),Z674,Z674⟩,⟨(R u91 Z1421 91),Z6054,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6885,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3177,(R Z7662 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z776,Z5070,Z776,Z776⟩,⟨Z1548,Z6312,Z1548,Z1548⟩,⟨Z2451,Z7024,Z2451,Z2451⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,Z5116,Z807,Z807⟩,⟨(R u91 Z1597 91),(R (R Z6356 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R Z7074 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R Z296 u69 69),Z3616,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1130 85),(R Z5450 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1879 37),(R Z6608 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2799,Z7340,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z555 91),Z3863,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5874,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),Z6787,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4827 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u85 Z1487 85),Z6110,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2358,Z6929,Z2358,Z2358⟩,⟨Z3205,(R Z7745 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3386,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z827,(R Z5179 u56 56),Z827,Z827⟩,⟨Z1635,(R (R Z6384 u18 18) u82 82),Z1635,Z1635⟩,⟨(R u99 Z2636 99),(R Z7110 u104 104),(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R Z347 u69 69),Z3689,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1174 u21 21),(R Z5594 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1940 101),Z6662,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2833,(R Z7376 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z602 74),(R Z4299 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1369 27),Z5981,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2254 108),Z6823,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3052,(R (R Z7528 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z735,(R (R Z4885 u8 8) u56 56),Z735,Z735⟩,⟨Z1512,(R (R Z6239 u18 18) u82 82),Z1512,Z1512⟩,⟨Z2398,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2398,Z2398⟩,⟨Z3251,(R Z7809 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,(R Z5299 u56 56),Z989,Z989⟩,⟨Z1655,Z6469,Z1655,Z1655⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7149 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R Z401 u104 104),Z3746,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1194,(R Z5739 u56 56),Z1194,Z1194⟩,⟨Z2016,Z6721,Z2016,Z2016⟩,⟨Z2900,(R (R Z7410 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨Z648,(R Z4761 u8 8),Z648,Z648⟩,⟨(R u91 Z1390 91),Z6022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),(R Z6861 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3142 121),(R (R Z7565 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z761,(R Z4962 u56 56),Z761,Z761⟩,⟨Z1531,(R (R Z6293 u18 18) u82 82),Z1531,Z1531⟩,⟨Z2432,(R Z6993 u104 104),Z2432,Z2432⟩,Z3280⟩⟩,⟨⟨⟨Z191,Z3563,Z191,Z191⟩,⟨(R u85 Z1079 85),Z5383,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1763 u97 97),(R Z6537 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2753,(R Z7299 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z501 74),Z3817,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1241,(R Z5819 u56 56),Z1241,Z1241⟩,⟨(R (R Z2140 u10 10) u44 44),Z6746,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),Z7452,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,(R Z4787 u8 8),Z681,Z681⟩,⟨(R u91 Z1425 91),Z6064,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z6890,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3186,Z7675,Z3186,Z3186⟩⟩,⟨⟨Z781,Z5077,Z781,Z781⟩,⟨Z1552,(R Z6320 u104 104),Z1552,Z1552⟩,⟨Z2465,Z7029,Z2465,Z2465⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R Z5134 u56 56),Z812,Z812⟩,⟨Z1614,(R (R Z6362 u18 18) u82 82),Z1614,Z1614⟩,⟨(R u52 Z2553 52),Z7080,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z318,Z3632,Z318,Z318⟩,⟨Z1137,(R Z5477 u56 56),Z1137,Z1137⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6618 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2803,Z7350,Z2803,Z2803⟩⟩,⟨⟨Z570,Z3875,Z570,Z570⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6792,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u121 Z2979 121),(R (R Z7510 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,(R (R Z4845 u8 8) u56 56),Z713,Z713⟩,⟨Z1500,Z6122,Z1500,Z1500⟩,⟨Z2369,Z6934,Z2369,Z2369⟩,⟨Z3209,Z7756,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3432,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5189 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1643,(R (R Z6392 u18 18) u82 82),Z1643,Z1643⟩,⟨(R u52 Z2650 52),Z7116,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3694,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1178 85),(R Z5634 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),Z6679,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z7387,Z2841,Z2841⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4563,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1377 27),Z5990,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z6829,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z747,(R Z4892 u8 8),Z747,Z747⟩,⟨Z1516,Z6254,Z1516,Z1516⟩,⟨Z2405,(R (R Z6957 u18 18) u82 82),Z2405,Z2405⟩,⟨Z3259,(R Z7816 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3472,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1021,Z5317,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6475,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2708 37),Z7160,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z405 u104 104),Z3752,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1203,(R Z5749 u56 56),Z1203,Z1203⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6728,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7429,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z660,(R Z4769 u8 8),Z660,Z660⟩,⟨(R u27 Z1396 27),Z6030,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z6872,Z2276,Z2276⟩,⟨Z3155,Z7640,Z3155,Z3155⟩⟩,⟨⟨Z766,(R Z5032 u56 56),Z766,Z766⟩,⟨Z1538,Z6301,Z1538,Z1538⟩,⟨Z2437,Z6999,Z2437,Z2437⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3574,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5399 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6546,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2771,(R (R Z7309 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z506 74),Z3823,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1247,(R Z5848 u56 56),Z1247,Z1247⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6768,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2943 121),(R Z7466 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,(R Z4792 u8 8),Z691,Z691⟩,⟨(R u91 Z1429 91),(R Z6072 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,Z6896,Z2335,Z2335⟩,⟨Z3193,Z7681,Z3193,Z3193⟩⟩,⟨⟨Z789,(R Z5084 u56 56),Z789,Z789⟩,⟨(R u27 Z1559 27),Z6330,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2473 108),(R (R Z7054 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z818,(R Z5144 u56 56),Z818,Z818⟩,⟨Z1620,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1620,Z1620⟩,⟨(R Z2588 u116 116),(R (R Z7085 u18 18) u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3639,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1154,(R Z5495 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1895 101),(R Z6625 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2817,Z7357,Z2817,Z2817⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3881,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u74 Z1345 74),Z5965,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u99 Z2207 99),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7516 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z717,(R Z4861 u8 8),Z717,Z717⟩,⟨Z1504,Z6131,Z1504,Z1504⟩,⟨Z2377,Z6940,Z2377,Z2377⟩,⟨Z3220,Z7761,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z5258,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R (R Z6399 u18 18) u82 82),Z1647,Z1647⟩,⟨(R u52 Z2657 52),(R Z7129 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z384,Z3713,Z384,Z384⟩,⟨Z1183,Z5696,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z6685,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,(R (R Z7399 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u108 Z611 108),(R Z4733 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1381 91),Z6005,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2262 108),(R Z6840 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3106 57),(R (R Z7552 u18 18) u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z752,(R (R Z4900 u8 8) u56 56),Z752,Z752⟩,⟨Z1522,Z6269,Z1522,Z1522⟩,⟨Z2415,Z6976,Z2415,Z2415⟩,⟨Z3264,Z7836,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3531,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5345,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1734 u38 38),Z6486,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),Z7165,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3763,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5776,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z6733,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4774 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),(R (R Z6045 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z6877,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,Z7647,Z3172,Z3172⟩⟩,⟨⟨Z772,Z5058,Z772,Z772⟩,⟨Z1543,Z6306,Z1543,Z1543⟩,⟨Z2444,(R Z7013 u104 104),Z2444,Z2444⟩,Z3295⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3593,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,(R Z5408 u56 56),Z1110,Z1110⟩,⟨(R u52 Z1830 52),Z6552,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2778 u38 38),(R (R Z7315 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z510 74),Z3837,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1251,Z5852,Z1251,Z1251⟩,⟨(R u108 Z2155 108),Z6774,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),Z7477,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z701,(R Z4797 u8 8),Z701,Z701⟩,⟨(R Z1468 u21 21),Z6084,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2342,Z6917,Z2342,Z2342⟩,⟨Z3197,Z7692,Z3197,Z3197⟩⟩,⟨⟨(R Z798 u8 8),Z5091,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),Z6339,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2485 u104 104),(R Z7060 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z5109,Z804,Z804⟩,⟨(R u91 Z1591 91),(R (R Z6353 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),Z7070,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z288,Z3613,Z288,Z288⟩,⟨(R u85 Z1124 85),Z5432,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u99 Z1848 99),Z6568,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2794,(R Z7335 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z531 27),Z3859,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5869 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2161 74),Z6781,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2956 57),Z7486,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,(R Z4815 u8 8),Z706,Z706⟩,⟨(R u85 Z1481 85),Z6096,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),(R Z6924 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3202,Z7724,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z824,Z5166,Z824,Z824⟩,⟨Z1627,(R (R Z6381 u18 18) u82 82),Z1627,Z1627⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7093 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z335,Z3666,Z335,Z335⟩,⟨(R Z1169 u21 21),(R Z5547 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1937 101),Z6654,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2829 u56 56),(R Z7372 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z4033 u8 8) u56 56),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1365 27),(R (R Z5973 u18 18) u82 82),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),(R (R Z6805 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z729,(R Z4876 u8 8),Z729,Z729⟩,⟨Z1509,Z6234,Z1509,Z1509⟩,⟨Z2382,(R (R Z6947 u18 18) u82 82),Z2382,Z2382⟩,⟨Z3245,(R Z7805 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z5292,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,(R Z6462 u104 104),Z1652,Z1652⟩,⟨(R (R u52 Z2668 52) u56 56),Z7136,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z393,Z3724,Z393,Z393⟩,⟨(R u85 Z1189 85),Z5735,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1998 101),(R (R Z6717 u18 18) u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,(R (R Z7406 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨Z643,(R Z4756 u8 8),Z643,Z643⟩,⟨(R u91 Z1387 91),Z6018,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2269 108),(R Z6857 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),(R (R Z7559 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z758,Z4919,Z758,Z758⟩,⟨Z1528,Z6286,Z1528,Z1528⟩,⟨Z2429,Z6982,Z2429,Z2429⟩,Z3271⟩⟩,⟨⟨⟨Z188,Z3546,Z188,Z188⟩,⟨(R u85 Z1072 85),(R Z5369 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1760 u97 97),Z6509,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7293 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,(R Z5785 u56 56),Z1235,Z1235⟩,⟨Z2117,Z6742,Z2117,Z2117⟩,⟨(R u121 Z2935 121),Z7448,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,(R Z4782 u8 8),Z675,Z675⟩,⟨(R u91 Z1422 91),Z6056,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),Z6886,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R Z7664 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z777,Z5072,Z777,Z777⟩,⟨Z1549,(R Z6317 u104 104),Z1549,Z1549⟩,⟨Z2455,Z7025,Z2455,Z2455⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3343,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z808,(R Z5123 u56 56),Z808,Z808⟩,⟨(R u91 Z1598 91),(R (R Z6357 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2542 52),Z7076,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3617,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1131 85),(R Z5460 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1880 37),(R Z6609 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,Z7341,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z557 91),Z3866,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5894,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6788,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z7506 u18 18) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4834 u8 8) u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u85 Z1488 85),(R (R Z6113 u18 18) u82 82),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2359,Z6930,Z2359,Z2359⟩,⟨Z3206,(R Z7746 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z828,Z5181,Z828,Z828⟩,⟨Z1640,(R (R Z6389 u18 18) u82 82),Z1640,Z1640⟩,⟨(R u99 Z2639 99),Z7112,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R Z348 u69 69),Z3690,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1175 85),(R Z5604 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1941 101),Z6670,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2836,Z7383,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z603 74),(R Z4355 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1373 27),Z5982,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2255 108),Z6824,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3075 u44 44),(R (R Z7529 u18 18) u82 82),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z738,(R Z4887 u8 8),Z738,Z738⟩,⟨Z1513,Z6245,Z1513,Z1513⟩,⟨Z2401,(R (R Z6953 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3252,(R Z7810 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 Z999 52),Z5301,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1656,Z6471,Z1656,Z1656⟩,⟨Z2700,(R Z7150 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z402 u104 104),Z3747,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1199,Z5741,Z1199,Z1199⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6723 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7424,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z654,(R (R Z4764 u8 8) u56 56),Z654,Z654⟩,⟨(R u91 Z1392 91),Z6024,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),(R Z6862 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),(R (R Z7566 u18 18) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z763,Z5005,Z763,Z763⟩,⟨Z1532,(R (R Z6294 u18 18) u82 82),Z1532,Z1532⟩,⟨Z2433,Z6995,Z2433,Z2433⟩,Z3283⟩⟩,⟨⟨⟨Z192,Z3564,Z192,Z192⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5386 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u99 Z1799 99),(R Z6538 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2758,Z7301,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z502 74),Z3818,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1243,(R Z5839 u56 56),Z1243,Z1243⟩,⟨(R (R Z2141 u10 10) u44 44),Z6747,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2940 121),(R Z7462 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z685,(R Z4788 u8 8),Z685,Z685⟩,⟨(R u91 Z1426 91),(R Z6069 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6891,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3187,Z7676,Z3187,Z3187⟩⟩,⟨⟨Z783,Z5079,Z783,Z783⟩,⟨Z1553,Z6325,Z1553,Z1553⟩,⟨(R u108 Z2467 108),Z7030,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z5136,Z813,Z813⟩,⟨Z1616,(R (R Z6363 u18 18) u82 82),Z1616,Z1616⟩,⟨(R u52 Z2555 52),Z7081,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3633,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1141,Z5479,Z1141,Z1141⟩,⟨(R u101 Z1889 101),(R Z6620 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,Z7351,Z2804,Z2804⟩⟩,⟨⟨Z582,Z3876,Z582,Z582⟩,⟨(R (R Z1328 u10 10) u18 18),Z5955,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z6794 u18 18) u82 82),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u121 Z2980 121),(R (R Z7511 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4847 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1501,Z6124,Z1501,Z1501⟩,⟨Z2371,Z6935,Z2371,Z2371⟩,⟨Z3210,Z7757,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z88,Z88⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5204 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1644,(R (R Z6393 u18 18) u82 82),Z1644,Z1644⟩,⟨(R u52 Z2651 52),Z7118,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z380,Z3696,Z380,Z380⟩,⟨Z1180,(R Z5659 u56 56),Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z6681,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2842,Z7389,Z2842,Z2842⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4575 u56 56),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1378 91),(R Z5997 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z6833,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z749,(R (R Z4894 u8 8) u56 56),Z749,Z749⟩,⟨Z1517,(R Z6261 u104 104),Z1517,Z1517⟩,⟨Z2406,(R (R Z6958 u18 18) u82 82),Z2406,Z2406⟩,⟨Z3260,(R Z7817 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3475,Z141,Z141⟩,⟨Z1032,(R Z5323 u56 56),Z1032,Z1032⟩,⟨Z1712,Z6481,Z1712,Z1712⟩,⟨(R u37 Z2712 37),Z7161,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z406,Z3754,Z406,Z406⟩,⟨Z1206,Z5768,Z1206,Z1206⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6729,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7431,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4771 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),Z6037,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),Z6873,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3158,Z7641,Z3158,Z3158⟩⟩,⟨⟨Z768,(R Z5038 u56 56),Z768,Z768⟩,⟨Z1539,Z6303,Z1539,Z1539⟩,⟨Z2438,Z7000,Z2438,Z2438⟩,Z3291⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3575,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5400,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6549,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7310 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z507 74),Z3824,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1248,(R Z5849 u56 56),Z1248,Z1248⟩,⟨(R u74 Z2150 74),Z6769,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2945 121),(R Z7467 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4793 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1430 91),Z6078,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,⟨Z3194,Z7685,Z3194,Z3194⟩⟩,⟨⟨Z790,Z5086,Z790,Z790⟩,⟨(R u27 Z1560 27),Z6332,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2474 108),Z7056,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z819,Z5146,Z819,Z819⟩,⟨Z1621,(R (R (R Z6371 u18 18) u82 82) u104 104),Z1621,Z1621⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R (R Z7087 u18 18) u82 82) u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨Z326,Z3641,Z326,Z326⟩,⟨Z1156,Z5497,Z1156,Z1156⟩,⟨(R u101 Z1896 101),(R Z6626 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2819,Z7359,Z2819,Z2819⟩⟩,⟨⟨(R Z590 u44 44),Z3883,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u74 Z1349 74),Z5966,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,(R (R Z6800 u18 18) u82 82),Z2209,Z2209⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7517 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z721,(R (R Z4864 u8 8) u56 56),Z721,Z721⟩,⟨Z1505,Z6146,Z1505,Z1505⟩,⟨Z2378,Z6941,Z2378,Z2378⟩,⟨Z3233,Z7762,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),Z5259,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1648,Z6449,Z1648,Z1648⟩,⟨(R u52 Z2661 52),Z7131,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z385,Z3716,Z385,Z385⟩,⟨Z1184,Z5711,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z6687,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R (R Z7400 u18 18) u82 82),Z2853,Z2853⟩⟩,⟨⟨Z618,(R (R Z4747 u8 8) u56 56),Z618,Z618⟩,⟨(R u91 Z1382 91),Z6006,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z6842,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3110 57),(R (R Z7554 u18 18) u82 82),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z753,(R Z4901 u8 8),Z753,Z753⟩,⟨Z1524,Z6270,Z1524,Z1524⟩,⟨Z2418,Z6977,Z2418,Z2418⟩,⟨Z3265,Z7840,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3536,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5349,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1735 u38 38),Z6488,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z7166,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3794,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5777,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),(R (R Z6734 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),Z7441,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4775 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),(R (R Z6046 u18 18) u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6881,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3173,Z7649,Z3173,Z3173⟩⟩,⟨⟨Z773,Z5066,Z773,Z773⟩,⟨Z1544,Z6307,Z1544,Z1544⟩,⟨Z2445,(R Z7014 u104 104),Z2445,Z2445⟩,Z3297⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3596,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,(R Z5412 u56 56),Z1111,Z1111⟩,⟨Z1831,Z6558,Z1831,Z1831⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7317 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z511 74),Z3840,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1252,(R Z5853 u56 56),Z1252,Z1252⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6776,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2950 57),Z7478,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4798 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1469 u21 21),Z6090,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,(R (R Z6918 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3198,Z7694,Z3198,Z3198⟩⟩,⟨⟨(R Z799 u8 8),Z5093,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z6343,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2493 57),Z7065,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z805,(R Z5111 u56 56),Z805,Z805⟩,⟨(R u91 Z1592 91),(R (R Z6354 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z7071,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3614,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1125 85),(R Z5439 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6605 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2795,Z7337,Z2795,Z2795⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5870 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2162 74),Z6782,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2973 121),(R (R Z7501 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,(R (R Z4822 u8 8) u56 56),Z707,Z707⟩,⟨(R u85 Z1482 85),Z6098,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),Z6926,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3203,(R Z7742 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z825,(R Z5174 u56 56),Z825,Z825⟩,⟨Z1628,(R (R Z6382 u18 18) u82 82),Z1628,Z1628⟩,⟨Z2594,(R (R Z7094 u18 18) u82 82),Z2594,Z2594⟩⟩,⟨⟨Z336,Z3668,Z336,Z336⟩,⟨(R Z1170 u21 21),(R Z5568 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z6655,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2830 u56 56),(R Z7374 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4035 u8 8) u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1367 27),(R (R Z5974 u18 18) u82 82),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2252 108),Z6819,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7525 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z732,(R Z4878 u8 8),Z732,Z732⟩,⟨Z1510,(R (R Z6237 u18 18) u82 82),Z1510,Z1510⟩,⟨Z2388,(R (R Z6948 u18 18) u82 82),Z2388,Z2388⟩,⟨Z3246,(R Z7806 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),(R Z5294 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,(R Z6463 u104 104),Z1653,Z1653⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7146 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z396,Z3742,Z396,Z396⟩,⟨(R u85 Z1190 85),Z5736,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1999 101),Z6719,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2889,(R (R Z7408 u18 18) u82 82),Z2889,Z2889⟩⟩,⟨⟨Z644,(R Z4757 u8 8),Z644,Z644⟩,⟨(R u91 Z1388 91),Z6019,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),(R Z6858 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3137 121),(R (R Z7560 u18 18) u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z759,Z4931,Z759,Z759⟩,⟨Z1529,Z6288,Z1529,Z1529⟩,⟨Z2430,Z6986,Z2430,Z2430⟩,Z3274⟩⟩,⟨⟨⟨Z189,Z3550,Z189,Z189⟩,⟨(R u85 Z1073 85),Z5375,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1761 u97 97),Z6510,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7296,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1237,(R Z5798 u56 56),Z1237,Z1237⟩,⟨Z2122,Z6743,Z2122,Z2122⟩,⟨(R u121 Z2936 121),Z7450,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z679,(R Z4784 u8 8),Z679,Z679⟩,⟨(R u91 Z1423 91),Z6058,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),(R (R Z6887 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R Z7665 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z778,Z5073,Z778,Z778⟩,⟨Z1550,(R Z6318 u104 104),Z1550,Z1550⟩,⟨(R u108 Z2462 108),Z7026,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,Z5125,Z809,Z809⟩,⟨Z1606,(R (R Z6358 u18 18) u82 82),Z1606,Z1606⟩,⟨(R u52 Z2544 52),Z7077,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3618,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1135,Z5463,Z1135,Z1135⟩,⟨(R u37 Z1881 37),(R Z6610 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2801,Z7343,Z2801,Z2801⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5898 u18 18) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2195 u35 35) u44 44),Z6790,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z7507 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,(R Z4836 u8 8),Z711,Z711⟩,⟨(R u85 Z1493 85),(R (R Z6114 u18 18) u82 82),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2361,Z6931,Z2361,Z2361⟩,⟨Z3207,(R Z7747 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3390,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z829,(R Z5187 u56 56),Z829,Z829⟩,⟨Z1641,(R (R Z6390 u18 18) u82 82),Z1641,Z1641⟩,⟨(R Z2642 u116 116),Z7113,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3691,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1176 85),Z5611,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z1957 u104 104),Z6677,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2837,Z7385,Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4539 u56 56),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1375 27),Z5985,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2256 108),Z6826,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3090 108),(R (R Z7530 u18 18) u82 82),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z739,(R Z4888 u8 8),Z739,Z739⟩,⟨Z1514,Z6249,Z1514,Z1514⟩,⟨Z2403,(R (R Z6954 u18 18) u82 82),Z2403,Z2403⟩,⟨Z3257,(R Z7811 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3469,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u52 Z1008 52),(R Z5309 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1657,Z6472,Z1657,Z1657⟩,⟨(R u37 Z2703 37),(R Z7151 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z403 u104 104),Z3749,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1201,(R Z5747 u56 56),Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z6725,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7426 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z656,(R Z4766 u8 8),Z656,Z656⟩,⟨(R u91 Z1393 91),Z6025,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6869,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3144 121),Z7633,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z764,Z5014,Z764,Z764⟩,⟨Z1533,(R (R Z6295 u18 18) u82 82),Z1533,Z1533⟩,⟨Z2434,Z6996,Z2434,Z2434⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨Z193,Z3570,Z193,Z193⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5388,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6539 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2760,Z7304,Z2760,Z2760⟩⟩,⟨⟨(R u74 Z503 74),Z3820,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1244,(R Z5843 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2144 108),Z6764,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2941 121),(R Z7463 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z686,(R Z4789 u8 8),Z686,Z686⟩,⟨(R u91 Z1427 91),(R Z6070 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,(R Z6893 u104 104),Z2325,Z2325⟩,⟨Z3188,Z7679,Z3188,Z3188⟩⟩,⟨⟨Z784,Z5081,Z784,Z784⟩,⟨(R u27 Z1554 27),Z6326,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2468 108),Z7034,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z5141,Z814,Z814⟩,⟨Z1617,(R (R Z6364 u18 18) u82 82),Z1617,Z1617⟩,⟨Z2573,(R (R Z7083 u18 18) u82 82),Z2573,Z2573⟩⟩,⟨⟨(R Z322 u8 8),Z3635,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1147 u82 82),(R Z5490 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1891 101),(R Z6622 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R Z7354 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3879,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1330 u10 10),Z5958,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2203 108),(R (R Z6795 u18 18) u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2981 121),(R (R Z7512 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4855 u8 8) u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1502,Z6129,Z1502,Z1502⟩,⟨Z2372,Z6936,Z2372,Z2372⟩,⟨Z3211,Z7758,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),Z5216,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,(R (R Z6394 u18 18) u82 82),Z1645,Z1645⟩,⟨(R u52 Z2655 52),Z7122,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z381,Z3708,Z381,Z381⟩,⟨Z1181,Z5665,Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z6682,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2843,Z7390,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z609 108),(R Z4657 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1379 91),(R Z5998 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z6834,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7544 u18 18) u82 82) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z750,(R (R Z4898 u8 8) u56 56),Z750,Z750⟩,⟨Z1520,(R Z6262 u104 104),Z1520,Z1520⟩,⟨Z2407,Z6972,Z2407,Z2407⟩,⟨Z3262,Z7834,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z161,Z3527,Z161,Z161⟩,⟨(R Z1036 u82 82),Z5330,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1726,Z6483,Z1726,Z1726⟩,⟨(R u37 Z2714 37),Z7162,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3756,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1222 u8 8),(R Z5770 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2067 57),Z6730,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2918 57),Z7432,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4772 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),Z6038,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z6875,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3161,(R Z7644 u104 104),Z3161,Z3161⟩⟩,⟨⟨Z770,(R Z5043 u56 56),Z770,Z770⟩,⟨Z1540,Z6304,Z1540,Z1540⟩,⟨Z2439,(R Z7010 u104 104),Z2439,Z2439⟩,Z3293⟩⟩,⟨⟨⟨Z247,Z3578,Z247,Z247⟩,⟨Z1095,Z5401,Z1095,Z1095⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6550,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7312 u18 18) u82 82) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z508 74),Z3830,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1249,Z5850,Z1249,Z1249⟩,⟨(R u74 Z2152 74),(R Z6771 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2946,Z7474,Z2946,Z2946⟩⟩,⟨⟨Z699,(R (R Z4795 u8 8) u56 56),Z699,Z699⟩,⟨Z1446,Z6081,Z1446,Z1446⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,⟨Z3195,Z7687,Z3195,Z3195⟩⟩,⟨⟨Z793,Z5089,Z793,Z793⟩,⟨(R u27 Z1570 27),Z6337,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2477,Z7057,Z2477,Z2477⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3376,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z820,Z5151,Z820,Z820⟩,⟨Z1622,(R (R (R Z6372 u18 18) u82 82) u104 104),Z1622,Z1622⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z7089 u18 18) u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨Z331,Z3661,Z331,Z331⟩,⟨Z1158,(R Z5504 u56 56),Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R Z6627 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,Z7360,Z2821,Z2821⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3888,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u74 Z1352 74),Z5969,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u99 Z2211 99),(R (R Z6801 u18 18) u82 82),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7519 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,(R Z4869 u8 8),Z724,Z724⟩,⟨Z1506,Z6148,Z1506,Z1506⟩,⟨Z2379,Z6943,Z2379,Z2379⟩,⟨Z3234,Z7767,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3443,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),Z5262,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z6454,Z1649,Z1649⟩,⟨(R u52 Z2662 52),Z7132,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z387,Z3718,Z387,Z387⟩,⟨(R u85 Z1186 85),(R Z5713 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6713,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2855,(R (R Z7401 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z639,(R Z4751 u8 8),Z639,Z639⟩,⟨(R u91 Z1383 91),Z6009,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),Z6843,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),(R (R Z7555 u18 18) u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z754,(R Z4903 u8 8),Z754,Z754⟩,⟨Z1525,Z6273,Z1525,Z1525⟩,⟨Z2421,Z6979,Z2421,Z2421⟩,⟨Z3267,Z7841,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3539,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),Z5352,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1737 u38 38),Z6489,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7170,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3799,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5779 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2100 121),Z6736,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7442,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,(R Z4777 u8 8),Z671,Z671⟩,⟨(R u27 Z1402 27),(R (R Z6047 u18 18) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6882,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3174,Z7650,Z3174,Z3174⟩⟩,⟨⟨Z774,Z5067,Z774,Z774⟩,⟨Z1546,Z6309,Z1546,Z1546⟩,⟨Z2449,(R Z7015 u104 104),Z2449,Z2449⟩,Z3298⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3602,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1115,(R Z5413 u56 56),Z1115,Z1115⟩,⟨(R u52 Z1834 52),Z6562,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2781,(R (R Z7318 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u27 Z518 27),Z3841,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,(R Z5857 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2157 108),Z6777,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),Z7480,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4807 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1470,Z6092,Z1470,Z1470⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,⟨Z3199,Z7695,Z3199,Z3199⟩⟩,⟨⟨(R Z801 u8 8),Z5095,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z6344,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),Z7066,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45686 ok45686)
