import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 1116998270033264704) (lf 99517413499013) (lf 99517413499013)) (node (lf 876635) (lf 9298167925027583557696) (lf 876635) (lf 876635)) (node (lf 9003056068993060733092) (lf 8781650055176219508748) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 927837191354310794) (lf 3211615) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 130303739076749) (lf 1144052856904466556) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327672045637) (lf 140746884644876) (lf 64327672045637) (lf 64327672045637)) (node (lf 13429788191944845393964) (lf 8781541973183208931348) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10805780631) (lf 1026904287253135384) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 105563585773596) (lf 1564839) (lf 1564839)) (node (lf 104576584825608357357961242) (lf 130852890460196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756508728) (lf 8781532974780047196196) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 122606218076303) (lf 1026913083346157608) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744801) (lf 95668786282536) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 9445372553860781031436) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841345))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 963886877818667092) (lf 15503532199) (lf 15503532199)) (node (lf 6241755205) (lf 138551887888456) (lf 6241755205) (lf 6241755205)) (node (lf 1044962122311188646) (lf 7305703364793423233038) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403094675) (lf 3260781) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 6862900449926877265948) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295802005) (lf 84672327663636) (lf 14295802005) (lf 14295802005)) (node (lf 131407411994799) (lf 7674566195271317061658) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539944263818) (lf 878304192388087836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 9371909845535072895004) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 1818718) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 120959433146436) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830175) (lf 1144021519279570988) (lf 6509830175) (lf 6509830175)) (node (lf 1630403) (lf 138549740404776) (lf 1630403) (lf 1630403)) (node (lf 123710025113761) (lf 7674539165976971395084) (lf 123710025113761) (lf 123710025113761)) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 1144031966183538774) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731087) (lf 126458870415456) (lf 7449731087) (lf 7449731087)) (node (lf 136904835916005) (lf 8560181040999756775438) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703017) (lf 8264898035527627112476) (lf 3288703017) (lf 3288703017)) (node (lf 999917328870719638) (lf 96767358402586) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007267) (lf 8707601881097975398432) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 756691608145297438) (lf 121506840682651) (lf 121506840682651)) (node (lf 16778772667) (lf 9298275991627431346204) (lf 16778772667) (lf 16778772667)) (node (lf 1135030266232520916) (lf 127556637229126) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768221) (lf 8781587035567761784900) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863938201) (lf 1008905281906409524) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768226848834) (lf 105564793733166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772459235) (lf 7231916387398939181068) (lf 15772459235) (lf 15772459235)) (lf 3547567))) (node (node (node (lf 1171595) (lf 3391829) (lf 1171595) (lf 1171595)) (node (lf 1342130966965354530) (lf 1135032459752079460) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 123159329751240) (lf 139654889193596) (lf 123159329751240) (lf 123159329751240)) (node (lf 7449976939) (lf 7231862348601457147924) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 11363716797751741415444) (lf 7379481341585722294300) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16711852185) (lf 114359947362336) (lf 16711852185) (lf 16711852185)) (node (lf 7852433461) (lf 8781587015776552484896) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165847) (lf 1116999920575774750) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953575583) (lf 105563719991326) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 129757271130206) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985967) (lf 8781650092559614853200) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528894308389) (lf 12483387450) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 136351522422836) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 8781532961585907662860) (lf 128108474425509) (lf 128108474425509)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3440943) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1144019867797536832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 9298194946625347829824) (lf 1925327) (lf 1925327)) (node (lf 61029942616135) (lf 5903624714399380570126) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5435940877) (lf 3440993) (lf 5435940877) (lf 5435940877)) (node (lf 129753983254668) (lf 8412426949922274918424) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308438262509879316) (lf 90169483231246) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104127590573) (lf 8781587009179482718228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416458905) (lf 1134990678310223896) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 108863462883376) (lf 14832853147) (lf 14832853147)) (node (lf 17249018089) (lf 9445777891021384646692) (lf 17249018089) (lf 17249018089))) (node (node (lf 8191210140627843104918) (lf 1135014319756378152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 105564391079976) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010313249) (lf 81373255860236) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590881))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1026937276360065108) (lf 15503581351) (lf 15503581351)) (node (lf 6241755149) (lf 125358553464916) (lf 6241755149) (lf 6241755149)) (node (lf 66527500755045) (lf 8560081961807954444302) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 945840594210685075) (lf 3211631) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 855780697969049742) (lf 8264852999531353325596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 1212436) (lf 1761367) (lf 1761367)) (node (lf 140203773255855) (lf 7674584209669826576410) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 18143888236565) (lf 954870333855924252) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 2097280) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 120959567364166) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509830173) (lf 1008913530592428078) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 109962706092076) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304993) (lf 6493974566855176880140) (lf 15101304993) (lf 15101304993)) (lf 9482770506747171569856))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 15033524320) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448463) (lf 9298276029010826690656) (lf 14027448463) (lf 14027448463)) (node (lf 136904835915945) (lf 8707800029585975410702) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117110136348821) (lf 3506553) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 9150341751067296202780) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150809) (lf 114359544709146) (lf 14430150809) (lf 14430150809)) (node (lf 1859795) (lf 107762877497376) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 878304192522305566) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592315) (lf 7822176178857304195102) (lf 4362592315) (lf 4362592315)) (node (lf 1135030266232471708) (lf 120960238452816) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224653533) (lf 9445777908613570691140) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008894837821505688) (lf 12080734260) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023060679) (lf 123156980039726) (lf 127008023060679) (lf 127008023060679)) (node (lf 8634112179769926238370) (lf 107761535320076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244301))) (node (node (node (lf 9887797121271134789636) (lf 3408215) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288702989) (lf 1144040758518464614) (lf 3288702989) (lf 3288702989)) (node (lf 1728595) (lf 87970325725196) (lf 1728595) (lf 1728595)) (node (lf 15906726115) (lf 8117360107336654782484) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429642899) (lf 756688309610414104) (lf 14429642899) (lf 14429642899)) (node (lf 134152768102564) (lf 8412499009715336232988) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711753881) (lf 129753110380576) (lf 16711753881) (lf 16711753881)) (node (lf 16712114357) (lf 8707908125872637149216) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550765582) (lf 810740301231980584) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 8265096195010743402526) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 130857453863016) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887615) (lf 9445777922907221852254) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95119098552483) (lf 1144021520219095098) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027399367) (lf 8412670162993851039802) (lf 14027399367) (lf 14027399367)) (node (lf 134706081112293) (lf 9445624755439914237964) (lf 134706081112293) (lf 134706081112293)) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1008916277022687304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 9372081002112122585152) (lf 1925339) (lf 1925339)) (node (lf 128108608643271) (lf 7231844330904412749838) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288604685) (lf 3391845) (lf 3288604685) (lf 3288604685)) (node (lf 7449485359) (lf 8412616101106624823320) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 108861181181966) (lf 14295916741) (lf 14295916741)) (node (lf 1135037413930598572) (lf 9445723839029763080212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10404369013426366930962) (lf 756690508633669660) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 8265096193911231774748) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 127555160834096) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410180968632) (lf 8707746005082144538672) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1318945) (lf 878300894926897196) (lf 1318945) (lf 1318945)) (node (lf 1153027620231053472) (lf 109962437656616) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12987084341976316379168) (lf 8191020978444014092300) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304359002361))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1135023667417153620) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 139652204838996) (lf 6376005711) (lf 6376005711)) (node (lf 66527500754985) (lf 120955809267726) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 9297870667660967264284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038163) (lf 120956211920916) (lf 14967038163) (lf 14967038163)) (node (lf 1144045712696787118) (lf 120956614574106) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129237069845) (lf 1026927927893983260) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 105181121517887267174711324) (lf 122058944790596) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6510092321) (lf 1116999921649516590) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821457) (lf 7674566187574735667212) (lf 17248821457) (lf 17248821457)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034123428) (lf 1117015865977405536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845519) (lf 138553766936676) (lf 16040845519) (lf 16040845519)) (node (lf 128108474212521) (lf 84672327663636) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230218758660702340) (lf 3375485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318457409704) (lf 7379472334386467536924) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711868617) (lf 129752707727386) (lf 16711868617) (lf 16711868617)) (node (lf 8121131109) (lf 127554087092256) (lf 8121131109) (lf 8121131109))) (node (node (lf 720662262378037388) (lf 954849991749959710) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341807) (lf 7084333437505344225310) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 130855843250256) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153060609606975708) (lf 8781587036667273412678) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1335331) (lf 1144013270727770164) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 138550143057966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930430971973) (lf 127552744914956) (lf 59930430971973) (lf 59930430971973)) (lf 3211535))) (node (node (node (lf 94567463469188) (lf 3539291) (lf 94567463469188) (lf 94567463469188)) (node (lf 7315234829) (lf 16913031292) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 107761535320076) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764565946594) (lf 120956211920916) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 466983) (lf 9371729701549977747484) (lf 466983) (lf 466983)) (node (lf 1117010369560772760) (lf 1343524) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443547861) (lf 107763145932836) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326811) (lf 900812293779554344) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 9150593953745941037086) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 140753461313646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061709118554334)) (node (node (lf 125905692565667) (lf 963875882702389312) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035269) (lf 123157785346106) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474179749) (lf 8707800028486463782924) (lf 128108474179749) (lf 128108474179749)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 1117002671837872200) (lf 6912598055) (lf 6912598055)) (node (lf 5436448837) (lf 9150611991234194735176) (lf 5436448837) (lf 5436448837)) (node (lf 131407143526599) (lf 7231862345302922264590) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1225023082331226124) (lf 3309929) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 91277957943850287122137102) (lf 126454038577176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 127552879132686) (lf 14832804037) (lf 14832804037)) (node (lf 13503584176538450182222) (lf 9445777882225291624468) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 102815008776339) (lf 783712106397941788) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825541145) (lf 9298113862040845713436) (lf 3825541145) (lf 3825541145)) (node (lf 53332555817045) (lf 1605700) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833435) (lf 8707800048277673082928) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214846489) (lf 1026927928967725100) (lf 2214846489) (lf 2214846489)) (node (lf 565315) (lf 9298167911833444024360) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 6493947545257412608012) (lf 15101321425) (lf 15101321425)) (lf 141304358969537))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 14362435670) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 138552827412566) (lf 7449731143) (lf 7449731143)) (node (lf 57731139051561) (lf 8560172033800502018062) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 6641584557038233780252) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 130851816718356) (lf 14430036119) (lf 14430036119)) (node (lf 1007699) (lf 8560289133987883630618) (lf 1007699) (lf 1007699))) (node (node (lf 51129505521677) (lf 1116978478823964700) (lf 51129505521677) (lf 51129505521677)) (node (lf 8254873627) (lf 9150620974244193681436) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218709) (lf 140750642741316) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025499227619436) (lf 9445624786226239815748) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 123705863954589) (lf 900827139937992756) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 138550008840236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 6493992581253686394892) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432255140) (lf 1144037463741677664) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 6510223433) (lf 138553901154406) (lf 6510223433) (lf 6510223433)) (node (lf 1049465172316979368) (lf 8117288049742616723476) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 96767761055776) (lf 16711950549) (lf 16711950549)) (node (lf 8389566549) (lf 8707745996286051516448) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889489035404) (lf 1008913529518686238) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8523341871) (lf 102265185058846) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 129757136912476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 8560280156475442823248) (lf 2089087) (lf 2089087))) (node (node (lf 124255955353763) (lf 954870335869190202) (lf 124255955353763) (lf 124255955353763)) (node (lf 1646665) (lf 8412616116499787612212) (lf 1646665) (lf 1646665)) (node (lf 64328208785445) (lf 7674728317161321299980) (lf 64328208785445) (lf 64328208785445)) (lf 3408153))) (node (node (node (lf 9961593105864873598982) (lf 3277149) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59926403915789) (lf 1135043458626453624) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 122055186694156) (lf 14430134419) (lf 14430134419)) (node (lf 68726792429613) (lf 7305793440084505690132) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038684137005078) (lf 963853892469833752) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1396149973103722518) (lf 8412553052910864777244) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6376104027) (lf 120957285662756) (lf 6376104027) (lf 6376104027)) (node (lf 1693423836756607080) (lf 130852890460196) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 122606352326799) (lf 963862688562855976) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664705568800) (lf 9298185920734395400222) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 53332690051153) (lf 7231763265011608305676) (lf 53332690051153) (lf 53332690051153)) (lf 1148555359906676926)) (node (node (lf 125905692598437) (lf 1026926277485690944) (lf 125905692598437) (lf 125905692598437)) (node (lf 647245) (lf 8412616123096857378880) (lf 647245) (lf 647245)) (node (lf 134705543946405) (lf 8560280119092047478796) (lf 134705543946405) (lf 134705543946405)) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 1116999922857476160) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328519692063703106) (lf 125357211287616) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 9003074083391570215076) (lf 9445732841830971326476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574514024582) (lf 3277151) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96768634421388) (lf 6198808653873847435288) (lf 96768634421388) (lf 96768634421388)) (node (lf 51132995510293) (lf 81373390077966) (lf 51132995510293) (lf 51132995510293)) (node (lf 110016824868412175078228012) (lf 8117504222524730900500) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715631349909) (lf 10201686040) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564823) (lf 7822320292945868685340) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 140748495257636) (lf 14967087323) (lf 14967087323)) (node (lf 17249018101) (lf 9445615761434799013924) (lf 17249018101) (lf 17249018101))) (node (node (lf 122606218043535) (lf 11275427880) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 98967321215016) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010329633) (lf 5682263784414951669772) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808609))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1008922874092453972) (lf 11745419427) (lf 11745419427)) (node (lf 7315497029) (lf 139651399532616) (lf 7315497029) (lf 7315497029)) (node (lf 1071984270166769830) (lf 7674638246268285353998) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 7379409283991684235292) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206597) (lf 87970862596116) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773485231) (lf 8117288053041151606810) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618171440365453450) (lf 864776899690758172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 8412724189696705167388) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 1900648) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 127556503011396) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293663) (lf 878307492130979886) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 139649252048936) (lf 1728707) (lf 1728707)) (node (lf 141302345490593) (lf 8117261023746805940236) (lf 141302345490593) (lf 141302345490593)) (lf 141303956119745))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 1026943869671735392) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448519) (lf 136354475212896) (lf 14027448519) (lf 14027448519)) (node (lf 128108608659657) (lf 8781541969884674048014) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477613) (lf 8412471988117571960860) (lf 4362477613) (lf 4362477613)) (node (lf 15101255893) (lf 1261594) (lf 15101255893) (lf 15101255893)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 878294296917508126) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451705688218) (lf 9372062967922403770396) (lf 137451705688218) (lf 137451705688218)) (node (lf 1008927827197329564) (lf 129755660517446) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067180253) (lf 8560280149878373056580) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454621) (lf 1008913530995081268) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 9150449847353957941294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 8117360102938608271372) (lf 15772475619) (lf 15772475619)) (lf 3383707))) (node (node (node (lf 1269899) (lf 3490133) (lf 1269899) (lf 1269899)) (node (lf 1342130966965370914) (lf 15436177510) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027440328) (lf 78074720927756) (lf 14027440328) (lf 14027440328)) (node (lf 893035) (lf 7674584206371291693076) (lf 893035) (lf 893035))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 101716973625493) (lf 7822203199355556839452) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950537) (lf 120957017227296) (lf 16711950537) (lf 16711950537)) (node (lf 16980582645) (lf 8560280130087163756576) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 1134993976845107230) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 9150449838557864919070) (lf 17114341567) (lf 17114341567)) (node (lf 123710025097375) (lf 130856782774366) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358985951) (lf 8707908152260916215888) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894341157) (lf 13087752250) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 139650057355316) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497681093) (lf 9445615748240659480588) (lf 130307497681093) (lf 130307497681093)) (lf 3195163)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695883) (lf 136352327729216) (lf 1695883) (lf 1695883)) (node (lf 61029808365639) (lf 8117234003248553295886) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288604687) (lf 3490145) (lf 3288604687) (lf 3288604687)) (node (lf 1062946280693858444) (lf 7379508360984463310872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 96766553096206) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 138554371817700) (lf 9445669795834234535956) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 828750302635278484) (lf 1143997877564981272) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543157) (lf 9150485866255372320796) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 114361021104176) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185273) (lf 107763951239216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104910) (lf 1144006673658003496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 869299194036617376) (lf 9150449844055423057960) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 70925010214945) (lf 7231790286609372577804) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590849))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 14228217940) (lf 15503515783) (lf 15503515783)) (node (lf 7315496973) (lf 9298185950421209350228) (lf 7315496973) (lf 7315496973)) (node (lf 57731273498697) (lf 8707655914397899292686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410598) (lf 8412426952121298173980) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1540282755446358086) (lf 107762072190996) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 1144045712696983758) (lf 7674638252865355120666) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18143888236557) (lf 963856091493089308) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983244) (lf 108864805060676) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816699) (lf 122059079008326) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362346521) (lf 1026927929101942830) (lf 4362346521) (lf 4362346521)) (node (lf 97926681115943860034904130) (lf 8265096202707324796972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345474257) (lf 87970325725196) (lf 141302345474257) (lf 141302345474257)) (lf 1157564759124213952))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 15033172035) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972615) (lf 126459138850916) (lf 14966972615) (lf 14966972615)) (node (lf 128108608430249) (lf 8781587005880947834894) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6641530511650192507012) (lf 3539321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 9297915703657241051164) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255881) (lf 120956614574106) (lf 15101255881) (lf 15101255881)) (node (lf 137455329886418) (lf 108862389141536) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 121506840682645) (lf 864777999202385950) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592303) (lf 7895981169550786134046) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 122059750096976) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 9445795923012080205892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453079196) (lf 13087703092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520135) (lf 125356003328046) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 3260685))) (node (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315267629) (lf 16644137080) (lf 7315267629) (lf 7315267629)) (node (lf 5839167571) (lf 90169349013516) (lf 5839167571) (lf 5839167571)) (node (lf 16846266603) (lf 107762072190996) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 878294296514854936) (lf 10671546503) (lf 10671546503)) (node (lf 134152768102548) (lf 95667980976156) (lf 134152768102548) (lf 134152768102548)) (node (lf 1117015867253227720) (lf 130852622024736) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549861) (lf 8781695102167609573408) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 837761898996252712) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 9150539910550412492830) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194702) (lf 140753058660456) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358756543)) (node (node (lf 99517145063587) (lf 900825487919087680) (lf 99517145063587) (lf 99517145063587)) (node (lf 128107132035271) (lf 8486457139288823463994) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307766132933) (lf 8117504218126684389388) (lf 130307766132933) (lf 130307766132933)) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1026930675532202056) (lf 1368103) (lf 1368103)) (node (lf 1794187) (lf 116561655005256) (lf 1794187) (lf 1794187)) (node (lf 131407277777095) (lf 7674566188674247294990) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088333) (lf 3359079) (lf 5436088333) (lf 5436088333)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916693) (lf 114358739402766) (lf 14295916693) (lf 14295916693)) (node (lf 138554371768492) (lf 8560289130689348747284) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 87421711769747) (lf 878294296783290396) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 8412670146501176623132) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 129754184122416) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8781532981377116962864) (lf 2056315) (lf 2056315))) (node (node (lf 18144022470681) (lf 954870334929666092) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933327044768) (lf 8265096200508301541416) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321437) (lf 8559955859918876213260) (lf 15101321437) (lf 15101321437)) (lf 141304359002337))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1144030862913814612) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 123159664394326) (lf 7449747535) (lf 7449747535)) (node (lf 57731273269289) (lf 127552879132686) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801155093) (lf 3342703) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 9371657643955939688476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 122055723565076) (lf 14430134471) (lf 14430134471)) (node (lf 1144045712428351662) (lf 127553684439066) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 9298185919634883772444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121531399715324264476) (lf 127556503011396) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 87046201075363972919820312) (lf 1144009972192886830) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1026937276696404162) (lf 9371954890327439704108) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15101206689) (lf 8117288045344570212364) (lf 15101206689) (lf 15101206689)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915957412) (lf 1135030260728823904) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966972559) (lf 139653278580836) (lf 14966972559) (lf 14966972559)) (node (lf 136904835670185) (lf 7231817312605183361044) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961004) (lf 7822194192156302082076) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430052505) (lf 130852219371546) (lf 14430052505) (lf 14430052505)) (node (lf 8121131093) (lf 130852622024736) (lf 8121131093) (lf 8121131093))) (node (node (lf 990879889489084564) (lf 954870333990141982) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4228341791) (lf 95668115193886) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 140751448047696) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609606910172) (lf 8560280150977884684358) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 139649654702126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930430971941) (lf 130851279847436) (lf 59930430971941) (lf 59930430971941)) (lf 3457297))) (node (node (node (lf 94568470126730) (lf 3178845) (lf 94568470126730) (lf 94568470126730)) (node (lf 26941055082509) (lf 17046790270) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 108861046964236) (lf 14698586323) (lf 14698586323)) (node (lf 1941613) (lf 122055723565076) (lf 1941613) (lf 1941613))) (node (node (lf 1261025489527685140) (lf 864774700667502616) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 466967) (lf 7379508363183486566428) (lf 466967) (lf 466967)) (node (lf 1117015867253129368) (lf 107763145932836) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443547829) (lf 108862657576996) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357582479) (lf 900827139132686376) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862469153) (lf 9298167906335885885470) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371954918370892693662) (lf 5682236762817187397644) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153061709118554302)) (node (node (lf 125906229436579) (lf 963877535526600768) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 125356808634426) (lf 15638012101) (lf 15638012101)) (node (lf 134706081079493) (lf 8781587004781436207116) (lf 134706081079493) (lf 134706081079493)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 1135017066589290568) (lf 11342766243) (lf 11342766243)) (node (lf 6241787981) (lf 9298185943824139583560) (lf 6241787981) (lf 6241787981)) (node (lf 131407143297191) (lf 8560027918612425900046) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 138548666662936) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482325) (lf 129751902421006) (lf 16443482325) (lf 16443482325)) (node (lf 13503516619794991923246) (lf 6493974574551758274586) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120409073901723) (lf 878297595318222876) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 8265105201110486532124) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 1622086) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523833403) (lf 8781587024572645507120) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342749209) (lf 11543863340) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 125355600674856) (lf 581699) (lf 581699)) (node (lf 17248821471) (lf 84671790792716) (lf 17248821471) (lf 17248821471)) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 14362894422) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5302181903) (lf 139652339056726) (lf 5302181903) (lf 5302181903)) (node (lf 66527500509225) (lf 8707745986390446866446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719401) (lf 7084306414808068325404) (lf 3288719401) (lf 3288719401)) (node (lf 122609976631495) (lf 140747421515796) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 90170691190816) (lf 811091) (lf 811091))) (node (node (lf 51129237020685) (lf 1116999920441557020) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414197357364863002) (lf 136349911810076) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 123709890928797) (lf 114362497499206) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020102025499227619420) (lf 8117504248913009967172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 106113677910169) (lf 954862086377865268) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276495052932) (lf 139649520484396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913040483) (lf 90169349013516) (lf 6913040483) (lf 6913040483)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 3260753) (lf 13356032135) (lf 13356032135)) (node (lf 3959808045) (lf 15301959780) (lf 3959808045) (lf 3959808045)) (node (lf 12396644407632502292552) (lf 139653412798566) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1117020816129196200) (lf 8191075026037589147668) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 64324987297813) (lf 9297933718055750565916) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101239449) (lf 1310752) (lf 15101239449) (lf 15101239449)) (node (lf 8389566517) (lf 8560181050895361425440) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 10604339230) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 130856648556636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 8707854109065387671632) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1351717) (lf 963872584167505978) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280644) (lf 8117450174931155845132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424537))) (node (node (node (lf 783713206178758790) (lf 3293533) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390243469) (lf 1144050654123114616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 127552744914956) (lf 14698569875) (lf 14698569875)) (node (lf 13429788191944845590604) (lf 8117450179329202356244) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1261038684137005076) (lf 963877532842246168) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1564857) (lf 102265050841116) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 122056797306916) (lf 8255152219) (lf 8255152219)) (node (lf 13872528070710125199416) (lf 8117450188125295378468) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 122608365609119) (lf 963877533915988008) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268019740704) (lf 138549069316126) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329693) (lf 8117206980551277395980) (lf 70925010329693) (lf 70925010329693)) (lf 2105473)) (node (node (lf 99517145063557) (lf 1026927930309902400) (lf 99517145063557) (lf 99517145063557)) (node (lf 876621) (lf 109964048269376) (lf 876621) (lf 876621)) (node (lf 9003074085041039229124) (lf 8781641047976964751372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1135012668542779456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695939) (lf 9298185939426093072448) (lf 1695939) (lf 1695939)) (node (lf 9003074085041038983332) (lf 9445777877827245113356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2214715405) (lf 3318163) (lf 2214715405) (lf 2214715405)) (node (lf 129754184655012) (lf 7379400274593406222360) (lf 129754184655012) (lf 129754184655012)) (node (lf 64327135043605) (lf 84671925010446) (lf 64327135043605) (lf 64327135043605)) (node (lf 13429788191944442740780) (lf 8191291198819703324692) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10805780629) (lf 13087473688) (lf 10805780629) (lf 10805780629)) (node (lf 1368215) (lf 7896107269240841109532) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 1441840) (lf 14832853203) (lf 14832853203)) (node (lf 16712114409) (lf 8117504231320823922724) (lf 16712114409) (lf 16712114409))) (node (node (lf 7010483411371519295630) (lf 13087604776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695665) (lf 7822257249148155150376) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010313297) (lf 5903624713299868942348) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808577))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1008922877850550356) (lf 15503515811) (lf 15503515811)) (node (lf 5167947789) (lf 8412724220483030745172) (lf 5167947789) (lf 5167947789)) (node (lf 1071983720075411622) (lf 8117360104038119899150) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 7822131141761518780444) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 90169885884436) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773452495) (lf 8560009910810986151962) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043618172539877081226) (lf 900827138327379996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 123155772080156) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1933420) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 129755526299716) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830105) (lf 900815592314437678) (lf 2214830105) (lf 2214830105)) (node (lf 1859779) (lf 95669054717996) (lf 1859779) (lf 1859779)) (node (lf 15101305041) (lf 8191048000041778364428) (lf 15101305041) (lf 15101305041)) (lf 1157564759124410592))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 1026943873429831776) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966989007) (lf 138553498501216) (lf 14966989007) (lf 14966989007)) (node (lf 128108608659625) (lf 9445624756539425865742) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477609) (lf 8486258964412544385052) (lf 4362477609) (lf 4362477609)) (node (lf 14430150857) (lf 107762474844186) (lf 14430150857) (lf 14430150857)) (node (lf 2056419) (lf 8560081971703559094304) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230805) (lf 878297595452440606) (lf 121506572230805) (lf 121506572230805)) (node (lf 16778748058) (lf 9372080982320913285148) (lf 16778748058) (lf 16778748058)) (node (lf 1135030266232520860) (lf 130855172161606) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 8560289157077627813956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454617) (lf 1026919680415924276) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 8412616113201252728878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 8707655913298387664908) (lf 15504007331) (lf 15504007331)) (lf 3178765))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 15436636262) (lf 1417261) (lf 1417261)) (node (lf 15034097870) (lf 81373255860236) (lf 15034097870) (lf 15034097870)) (node (lf 909419) (lf 8117306064141126238228) (lf 909419) (lf 909419))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 7895990175650529263644) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101141145) (lf 122056528871456) (lf 15101141145) (lf 15101141145)) (node (lf 16712114405) (lf 8560289137286418513952) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915351) (lf 1144001176099864606) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 9298023791147809767454) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862815) (lf 140752387571806) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985919) (lf 8781650099156684619868) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88255274378863047984037892) (lf 1116999922454822970) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 109963645616186) (lf 13490512069) (lf 13490512069)) (node (lf 130307497681061) (lf 8117459182130410602508) (lf 130307497681061) (lf 130307497681061)) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 954873081494143048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794243) (lf 138551351017536) (lf 1794243) (lf 1794243)) (node (lf 13208364209916567371814) (lf 6493947546356924235790) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 5436088335) (lf 3514795) (lf 5436088335) (lf 5436088335)) (node (lf 1433647) (lf 9150395792063801491480) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 1163278) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 130307833233580) (lf 8191345242015231868948) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 32437673631771) (lf 1144021517937393688) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 9298059818845317169180) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 120958090969136) (lf 16846151899) (lf 16846151899)) (node (lf 17249018041) (lf 108863462883376) (lf 17249018041) (lf 17249018041))) (node (node (lf 8191210140627843072142) (lf 1144021519011135528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231119024) (lf 9298023796645367906344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12987084341976450695200) (lf 7674512144379207122956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889394241))) (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 126458065109076) (lf 1695823) (lf 1695823)) (node (lf 57731273498665) (lf 8781442890692871716878) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29138736029715) (lf 3260783) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071953480082833550) (lf 86871887822876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1540282755446358038) (lf 108861583835156) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1144045712696983726) (lf 107762474844186) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521691) (lf 1008892087766876188) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 8486529180390187106332) (lf 12416524441) (lf 12416524441)) (node (lf 105180088500219139439820828) (lf 114362363281476) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846250171) (lf 127556637229126) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830169) (lf 11678081070) (lf 6509830169) (lf 6509830169)) (node (lf 97926090784102505085681668) (lf 8265105209906579554348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 7231844329804901122060) (lf 123709890896033) (lf 123709890896033)) (lf 1157564758855778496))) (node (node (node (lf 4764852231) (lf 3244363) (lf 4764852231) (lf 4764852231)) (node (lf 128105521225897) (lf 15033983072) (lf 128105521225897) (lf 128105521225897)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 136904835899593) (lf 8707908115977032499214) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 6420241642551826022428) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950551) (lf 122056126218266) (lf 16711950551) (lf 16711950551)) (node (lf 2007157) (lf 120957017227296) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682637) (lf 878307491057238046) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592287) (lf 8264916051025648255006) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701915) (lf 127557308317776) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513900345131228) (lf 8191291226307494019142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079192) (lf 1116999922052169780) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023109831) (lf 9298185929530488422446) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139264581) (lf 120955675049996) (lf 57731139264581) (lf 57731139264581)) (lf 3293453))) (node (node (node (lf 774704907278172292) (lf 3490135) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3020201997) (lf 16644595832) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 96766418878476) (lf 6107603027) (lf 6107603027)) (node (lf 16040943843) (lf 108861583835156) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 878296495538143256) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296204436) (lf 9150368772665060474908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008923978503880856) (lf 140748226822176) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549845) (lf 9445804910420125663264) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615247) (lf 864783496760524840) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 8412724190796216795166) (lf 17114325167) (lf 17114325167)) (node (lf 8265145767599913156766) (lf 130857722298476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578824383)) (node (node (lf 125905424130211) (lf 954868683447631936) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012103) (lf 116560715481146) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132901) (lf 8191291194421656813580) (lf 130307766132901) (lf 130307766132901)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 13422911560) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 123158724870216) (lf 1925259) (lf 1925259)) (node (lf 131407277777063) (lf 8560009904213916385294) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219405) (lf 3424615) (lf 5436219405) (lf 5436219405)) (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 120955809267726) (lf 121510330785989) (lf 121510330785989)) (node (lf 1957999) (lf 9445732846229017837588) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 774704907143184412) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 116558702215196) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 130853695766576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 8191291214212866113584) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214846493) (lf 1008913530458210348) (lf 2214846493) (lf 2214846493)) (node (lf 1153027619828400288) (lf 116559507521576) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212113) (lf 9445399575458545303564) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002305))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 1144030866671910996) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465167) (lf 125358687682646) (lf 5436465167) (lf 5436465167)) (node (lf 66527500738633) (lf 130851414065166) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 6346436651858344083484) (lf 1450033) (lf 1450033)) (node (lf 14967038151) (lf 127553281785876) (lf 14967038151) (lf 14967038151)) (node (lf 9372022478413690945710) (lf 130852219371546) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888187405) (lf 10470121500) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 9371972895929856196636) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 129755526299716) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889607261) (lf 130856648556636) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 88521357631641) (lf 864790093830291508) (lf 88521357631641) (lf 88521357631641)) (node (lf 954873085387358340) (lf 125355869110316) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17248821409) (lf 8191075021639542636556) (lf 17248821409) (lf 17248821409)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 1135030264486920288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714383) (lf 9298276031209849946212) (lf 16040714383) (lf 16040714383)) (node (lf 1117020816129425608) (lf 8117261028144852451348) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961000) (lf 8412490002516081475612) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711868569) (lf 140747824168986) (lf 16711868569) (lf 16711868569)) (node (lf 8121131061) (lf 7305793446681575456800) (lf 8121131061) (lf 8121131061))) (node (node (lf 990879889489084556) (lf 963857191004717086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 7084360459103108497438) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 122060555403356) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054703836) (lf 8781650087062056714310) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11208532131) (lf 878307492936286266) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 140746884644876) (lf 57731139018789) (lf 57731139018789)) (lf 3277077))) (node (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 17046683715) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 114358605185036) (lf 14295916691) (lf 14295916691)) (node (lf 59930565189677) (lf 127553281785876) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10330428900450345598996) (lf 878307490654584856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516135) (lf 98966515908636) (lf 516135) (lf 516135)) (node (lf 1117015867118911640) (lf 108862657576996) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443416757) (lf 120957285662756) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326807) (lf 954855489308098600) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806208975238511067168) (lf 9371954882630858309662) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9371950412022486253726) (lf 5903597691702104670220) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153061709118423230)) (node (node (lf 99517413531813) (lf 1008911878976176192) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 136351925076026) (lf 15638077641) (lf 15638077641)) (node (lf 134706081079461) (lf 9445669791436188024844) (lf 134706081079461) (lf 134706081079461)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1135017070347386952) (lf 11745435815) (lf 11745435815)) (node (lf 7315529805) (lf 126457259802696) (lf 7315529805) (lf 7315529805)) (node (lf 1071984270166999238) (lf 8707601871202370748430) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221927) (lf 139648178307096) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832803989) (lf 130851414065166) (lf 14832803989) (lf 14832803989)) (node (lf 13503584176538449985582) (lf 87971265249306) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6862900449933387776138) (lf 810733704162213916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 117658213859356) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 1704016) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 8781713125362212110384) (lf 8255135803) (lf 8255135803))) (node (node (lf 53328528793625) (lf 13087637548) (lf 53328528793625) (lf 53328528793625)) (node (lf 811075) (lf 126455112319016) (lf 811075) (lf 811075)) (node (lf 15101321377) (lf 7231817308207136849932) (lf 15101321377) (lf 15101321377)) (lf 141304224751841))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786848227366) (lf 1117010368419266646) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449862223) (lf 125359358771296) (lf 7449862223) (lf 7449862223)) (node (lf 13282196222757368004680) (lf 8781532962685419290638) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477615) (lf 7822176177757792567324) (lf 4362477615) (lf 4362477615)) (node (lf 118211661586583) (lf 87971265249306) (lf 118211661586583) (lf 118211661586583)) (node (lf 1666398940121808978) (lf 7231862355198526914592) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 88521223397525) (lf 1134992877333479452) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001528610971) (lf 138548935098396) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218653) (lf 120959567364166) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020088513050675347548) (lf 8560226106682844512324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454623) (lf 954870335466537012) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 106993846205060452603936802) (lf 8707601870102859120652) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3482023))) (node (node (node (lf 891803995751956615) (lf 3293521) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1342130966160048162) (lf 15302418532) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 123709085573321) (lf 138555109113976) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117020815994978472) (lf 8560009907512451268628) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460663054372) (lf 9371720694350722990108) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16711852233) (lf 107762877497376) (lf 16711852233) (lf 16711852233)) (node (lf 7852564565) (lf 8560226086891635212320) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454287) (lf 13087522846) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 8412580075608140677150) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 140752253354076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14093889002893577404478) (lf 8781641085360360095824) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 29140078370853) (lf 1008908580441292858) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132963) (lf 8191237151226128269324) (lf 130307766132963) (lf 130307766132963)) (lf 3473689))) (node (node (node (lf 927828394254614662) (lf 3342685) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304007577765) (lf 1144050657881211000) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788191944845590572) (lf 8560172037099036901396) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520954929301) (lf 1008889888743620632) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 127554355527716) (lf 6241869851) (lf 6241869851)) (node (lf 1693423836756607032) (lf 8191237164420267802660) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 87421577519247) (lf 1008898684836642856) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691323553) (lf 139648580960286) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 8559928838321111941132) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841401)) (node (node (lf 125906229469349) (lf 12886040640) (lf 125906229469349) (lf 125906229469349)) (node (lf 647235) (lf 9298122889031309770816) (lf 647235) (lf 647235)) (node (lf 9003074085041039229092) (lf 9445723834631716569100) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506473))))) (node (node (node (node (node (lf 286727) (lf 3326251) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 1135014321366990912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 126456722931776) (lf 1794255) (lf 1794255)) (node (lf 1892455) (lf 9445804899425009385484) (lf 1892455) (lf 1892455))) (node (node (lf 3288457229) (lf 3342687) (lf 3288457229) (lf 3288457229)) (node (lf 129754184654988) (lf 85772107743256) (lf 129754184654988) (lf 129754184654988)) (node (lf 12544200348022960848916) (lf 87970459942926) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104127639781) (lf 8560226080294565445652) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12416393365) (lf 1116976279800709144) (lf 12416393365) (lf 12416393365)) (node (lf 104465954029718) (lf 8412616103305648078876) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846135515) (lf 107763951239216) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238713) (lf 8560280132286187012132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191075032088930599054) (lf 1116999921246863400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695649) (lf 8265006128515753967656) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332555735073) (lf 6493920523659648335884) (lf 53332555735073) (lf 53332555735073)) (lf 70927023611969))) (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 1026937272601968724) (lf 11745419399) (lf 11745419399)) (node (lf 7315628109) (lf 9150593983432754987092) (lf 7315628109) (lf 7315628109)) (node (lf 1908841) (lf 8191147080333092323342) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 131404458745999) (lf 7895918118056491204636) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002017000365523092) (lf 96766955749396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773452463) (lf 90170288537626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 954848892238331932) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 9150593952646429409308) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 1949806) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 140750642741316) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362346525) (lf 954858787842981934) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 17248821469) (lf 8559982881516640485388) (lf 17248821469) (lf 17248821469)) (lf 1157564759124410560))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222821) (lf 1035951068926492768) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040730831) (lf 139653010145376) (lf 16040730831) (lf 16040730831)) (node (lf 136904835915977) (lf 8560226076996030562318) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 92369446043676) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 108861986488346) (lf 16711868629) (lf 16711868629)) (node (lf 2056403) (lf 8781442900588476366880) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230797) (lf 810734803673841694) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 7084306415907579953182) (lf 1564735) (lf 1564735)) (node (lf 1135028616763703452) (lf 140750776959046) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719069) (lf 9445732872617296904260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 864779649745649816) (lf 1026927929504596020) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127007486189767) (lf 109962840309806) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442787) (lf 8781442889593360089100) (lf 15772442787) (lf 15772442787)) (lf 3195149))) (node (node (node (lf 3020136461) (lf 3359063) (lf 3020136461) (lf 3020136461)) (node (lf 3288703013) (lf 1117019164512288870) (lf 3288703013) (lf 3288703013)) (node (lf 15034097864) (lf 84671790792716) (lf 15034097864) (lf 15034097864)) (node (lf 16040960235) (lf 8560027921910960783380) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 10671546515) (lf 10671546515)) (node (lf 101167217803412) (lf 8264925057125391384604) (lf 101167217803412) (lf 101167217803412)) (node (lf 16711950489) (lf 127554087092256) (lf 16711950489) (lf 16711950489)) (node (lf 16712114389) (lf 8781650066171335786528) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915343) (lf 1144021518340046878) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 109961766567966) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 129757942218856) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887647) (lf 9445732885811436437596) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044026257412) (lf 1144016569262653498) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 8265096210403906191418) (lf 128106595147973) (lf 128106595147973)) (node (lf 125909316706469) (lf 8191246158425383026700) (lf 125909316706469) (lf 125909316706469)) (lf 3326235)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 963880280748900424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925315) (lf 139650862661696) (lf 1925315) (lf 1925315)) (node (lf 131407277777123) (lf 87970459942926) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219407) (lf 3162467) (lf 5436219407) (lf 5436219407)) (node (lf 3288719375) (lf 9298023787849274884120) (lf 3288719375) (lf 3288719375)) (node (lf 14832804051) (lf 107761669537806) (lf 14832804051) (lf 14832804051)) (node (lf 138554371817644) (lf 8560280123490093989908) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10404368998033204142098) (lf 711654512359882780) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 9371846795140289593372) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 122057602613296) (lf 14967070875) (lf 14967070875)) (node (lf 16712016057) (lf 127555160834096) (lf 16712016057) (lf 16712016057))) (node (node (lf 8191210140077751713934) (lf 810742500255236140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119008) (lf 9371810772940340330536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12987084341976450596896) (lf 8117234002149041668108) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70926620958785))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135023663659057236) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 138552693194836) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755017) (lf 108861181181966) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176731410574) (lf 9150296715071022415900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1540278906820018198) (lf 114359142055956) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1076488969238724782) (lf 108861986488346) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 15944730714125) (lf 1008913529384468508) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 125354795368476) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726917660) (lf 120959433146436) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846119099) (lf 130855172161606) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 13087653934) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 9371909854331165917228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 7305631306099873546252) (lf 141302345474209) (lf 141302345474209)) (lf 1157563659344150720))) (node (node (node (lf 4764917767) (lf 3260747) (lf 4764917767) (lf 4764917767)) (node (lf 828759099802173604) (lf 1117015862219309152) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13893165199) (lf 136354743648356) (lf 13893165199) (lf 13893165199)) (node (lf 136904835899561) (lf 5903651739295679725588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 6862963500321660567580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101255833) (lf 127553684439066) (lf 15101255833) (lf 15101255833)) (node (lf 8389599349) (lf 122056528871456) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572181645) (lf 900806796221415454) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 9371720695450234617886) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 129756331606096) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606975724) (lf 8707800060372300988486) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1008911880453062808) (lf 1135006071473012788) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486466157489772093634) (lf 136351119769646) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 55531981545509) (lf 122055186694156) (lf 55531981545509) (lf 55531981545509)) (lf 3326221))) (node (node (node (lf 85771370446980) (lf 3490139) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315234853) (lf 16912572540) (lf 7315234853) (lf 7315234853)) (node (lf 6107619411) (lf 1146892) (lf 6107619411) (lf 6107619411)) (node (lf 16846282987) (lf 114359142055956) (lf 16846282987) (lf 16846282987))) (node (node (lf 7895918115861830975622) (lf 810731505138958360) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134152566636692) (lf 9297942725255005323292) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867253227672) (lf 96768029491236) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549813) (lf 8707655926492527198244) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 878307491728326696) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 123155906297886) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194654) (lf 140753327095916) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140203773386943)) (node (node (lf 99517413499043) (lf 954870336271843392) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 9150539925943575281722) (lf 14027399365) (lf 14027399365)) (node (lf 134705812644037) (lf 8560226075896518934540) (lf 134705812644037) (lf 134705812644037)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 13423370312) (lf 6912548903) (lf 6912548903)) (node (lf 1053962173398139018) (lf 125357748158536) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 128108608413863) (lf 6493992582353198022670) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219425) (lf 3228009) (lf 5436219425) (lf 5436219425)) (node (lf 7449468943) (lf 9298185917435860516888) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785941) (lf 122055320911886) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826438291503) (lf 8781695095570539806740) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194837147) (lf 878296495806578716) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 9150539909450900865052) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 140749300564016) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8560226095687728234544) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749213) (lf 1026915282369413164) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 123156577386536) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 5903651734897633214476) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969569))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826477860678582308) (lf 1008923973604081750) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989319) (lf 9298185951520720978006) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738601) (lf 140747018862606) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 6420223628153316507676) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038103) (lf 129752305074196) (lf 14967038103) (lf 14967038103)) (node (lf 958547) (lf 8781587012478017601562) (lf 958547) (lf 958547))) (node (node (lf 51129505521685) (lf 13087506460) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341787) (lf 126454307012636) (lf 4228341787) (lf 4228341787)) (node (lf 123709890977949) (lf 130855037943876) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 130857453863016) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910173) (lf 900818890849321012) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026930679425286276) (lf 136350985551916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345375905) (lf 8560009903114404757516) (lf 141302345375905) (lf 141302345375905)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 1044936280432255142) (lf 1144037459983581280) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1712209) (lf 136354877866086) (lf 1712209) (lf 1712209)) (node (lf 1117020816129425576) (lf 87970862596116) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 105564995944616) (lf 94568469331996) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101239497) (lf 90170691190816) (lf 15101239497) (lf 15101239497)) (node (lf 8389566565) (lf 8560172043696106668064) (lf 8389566565) (lf 8389566565))) (node (node (lf 990878240020267148) (lf 1008893187278503966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 98966650126366) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 127558113624156) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153060609204256988) (lf 8707908146763358076998) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 15235063971) (lf 954865384912748602) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 9298023803242437673012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 7305793435686459179020) (lf 59930162274341) (lf 59930162274341)) (lf 3375385))) (node (node (node (lf 3154370575) (lf 3244381) (lf 3154370575) (lf 3154370575)) (node (lf 59926672416781) (lf 17047249022) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 120955675049996) (lf 14698602707) (lf 14698602707)) (node (lf 68726792478765) (lf 129752305074196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1261038683667218452) (lf 900803497686532120) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 319511) (lf 8264979100320919928860) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 114360215797796) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 954870334661230632) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705568816) (lf 125354929586206) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1843297) (lf 78074720927756) (lf 1843297) (lf 1843297)) (lf 1153061708313116862)) (node (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747652) (lf 139650460008506) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307497435301) (lf 8191345237617185357836) (lf 130307497435301) (lf 130307497435301)) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 1144024265844047944) (lf 11342766215) (lf 11342766215)) (node (lf 5436448781) (lf 136352864600136) (lf 5436448781) (lf 5436448781)) (node (lf 1071984270166999206) (lf 7231916388498450808846) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 6420178592157042720796) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 140747018862606) (lf 16443416773) (lf 16443416773)) (node (lf 13503584176538181550126) (lf 7231844337501482516506) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043492070650799079562) (lf 878300893853155356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 9150548916650155622428) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294557) (lf 1802332) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114833147) (lf 108864805060676) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362346527) (lf 1144008872681259052) (lf 4362346527) (lf 4362346527)) (node (lf 1614019) (lf 136350717116456) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 7305604284502109274124) (lf 141302345490641) (lf 141302345490641)) (lf 141304224751809))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786848227364) (lf 1144031962425442390) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6375989263) (lf 9298185957018279116896) (lf 6375989263) (lf 6375989263)) (node (lf 13282128667113555558440) (lf 8191246159524894654478) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 7895963154052764991516) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 90170288537626) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 8560027928508030550048) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397517) (lf 1144000076588236828) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752216218) (lf 139648446742556) (lf 12752216218) (lf 12752216218)) (node (lf 139103053717661) (lf 122059079008326) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 8707800059272789360708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677893785) (lf 963869285632622644) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687899719) (lf 8486367060699206123566) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 96766418878476) (lf 15504023779) (lf 15504023779)) (lf 3514795))) (node (node (node (lf 1155211) (lf 3375445) (lf 1155211) (lf 1155211)) (node (lf 1342130966965370924) (lf 1117018065000661092) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 123159329751240) (lf 139654620758136) (lf 123159329751240) (lf 123159329751240)) (node (lf 1925227) (lf 90169885884436) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460663054356) (lf 6862972507520915324956) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14295834777) (lf 108862389141536) (lf 14295834777) (lf 14295834777)) (node (lf 7852564533) (lf 8707800039481580060704) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 1116979578335592478) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 8486367051903113101342) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424395685918) (lf 127558247841886) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093889002893577273406) (lf 8560289163674697580624) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 55528357437477) (lf 1008913531397734458) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874311) (lf 126455917625396) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474425541) (lf 8560172032700990390284) (lf 128108474425541) (lf 128108474425541)) (lf 3490073))) (node (node (node (lf 927837190347636870) (lf 3162463) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 130304007577741) (lf 1144052853146370172) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (node (lf 13429720636300764741676) (lf 8781532965983954173972) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893333) (lf 1008913529116033048) (lf 10268893333) (lf 10268893333)) (node (lf 1515671) (lf 9371783744745506291740) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 129753378816036) (lf 6376087579) (lf 6376087579)) (node (lf 1693419988130267192) (lf 8560172045895129923620) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744817) (lf 94569274638376) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329681) (lf 8707502790911056789516) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841377)) (node (node (lf 125905424130181) (lf 13087801408) (lf 125905424130181) (lf 125905424130181)) (node (lf 745551) (lf 123158187999296) (lf 745551) (lf 745551)) (node (lf 8707908163813707907236) (lf 8560289126291302236172) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p33632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fc81e8a2aa07f0c944e4503d94720cac4fe84cd206e02cc3708309149206bc81dc0f520731f7c16f87bf102540de1988902a06b32d4655903387ba32b27cec2f91f3a1f5a7d0cfa11f1540c63ed88c5105d40be3718710a05b34ec1ee8d4c93cf0d8c38f89b39fa61dd24cfcceb012631fa4c7c9b3133e096c4f342af931e0aba815c319047a03e43fd88b50fb9291e38f86ca946f28dc52383bf14213f4e209840b00c6018401380250036004c2b68fd303760612814cffd033231a4813c089190d40966728c872047059c65e5021821a330a80fc36d0eed40760318061190632cc0b38ca0a0330db43bb829d060d3ffe0098027076e288c52189c114220ea40f08cf29ffb018402f8ce11926021463a4d858e3e1d426c1ce4f0272360a6bccd791b0a04b46c74d79826604ac72c47fd80c6017c6508ca302563192382c40b0e0a1ef61fa84628e0b3ffc6bc8627082a102c4d687bd130629ac35786b1042a1c3c38286470c82184c30a82d514b6004c01383b7142a260c15a806100be00941b18ff91ffa40640ed820d071e064418382eb01ae08e408080ab0ffa240c079901b8f7e1f7a80cd01903c20ba44e4501999ee0f6c67947bd8f7a29aa80ac569031d403e39586ca8f7b1ef47ff4997a02a265c1ed900ea02f0a5c64b500f80c2324414b8d44932f018464782971a6d263e4c781df03ba27124c7c99703c2263a3dec983042a0ad4313840b00be009c00d8013201e285480b84e709b2133448183b507a228e418c90151ff2036c11e87fb0f7a1f7404980f8a02f28545248459202b01846a882971925403e31384e309d213742688a49120628ac51c831908d6036c11e87f70ff61f0c3de88670fba12b42c180f89fff35e44c18fff135a1a5415d900ea027017c0128013050e082a808c8fd12121e34479500f80c2322c14b8d149ddf09b41378dc49b733bbc1388db8a017018402f900b20220254807501180c2017c6459003811231b26bcd0030d2a35e47ff500f811e318a806c3bf1a553ffe4c18a6b1ffe2854205806100be009c00d801308c6402c22c8a4909b213341da83d11ff2022404a8c8aa017018402f8c93201331d40438d0a9fff189c27186470c9a13a42688a4914c6296c4818a39042e0c6406d81ad1ed603e444988dd0fad35e68018a6b13060ad434a86271af22854323864d09d2298c52d8903042e0c647b5823d112623743fb4d798e0a1c3c15a86270816006c1ec8d790c82298c1e98ffe9af30f6432c86a70c2635e2803c78713f935e653983d90026009c1db84150816401c22f8a490f0e27f4164899b0d1a35e2803ca5b07b2004c01383b709b228ac1d48d18a007104c2058061004e004c80483d9200e08a4159835f06da0dac53589fd14e6256c3209003076e296c52484d9099a28ac51c85750752155c698500980c20ab420a80250026260c5358a1509c619345248a5b200627f4164899b04161a340ef82aea00f018415682b50c4e102c00d83d907a629ac531870f0e0a3ffa802c8dd10cd400e3c6878714de29cc1b690018e3e1dca7ffc983042e0f64205806100be009c00984631ffe0ed45158ff91ffa0efc51c84cd09aa29244818319035a08f43fd87bd0fba03ec05580b305d627227ffc4c709b228e452483bf08b234ea6bcc06100be3fe47fe8d7904e2353a6bcc06100be02241ed8d789ffb34ec7fdc08919213fe663a8c7107b631ca157c05f18d609c467f42ad855a0c041574ff78b5204140a581ce9fe73fcc05c4ff583aa08b27f9c83b0fab22bc3ea47578a12047a3a9c7570d7e1d4a7f8c72506892e3e37587550d8a17f2302c6ed0ea917fe11285c50c3d0e562ff86c10c090e461ca82fb07212e2e5c78b870f062e2a7f7c2fb0602095262ecc0b18ba1e0462f4fed829612942a14feb829a010c0374d799c7609c46bc4fe98f363f9e1b187749fcb0cb412b4fe382923f7a7f0c0c31fbf017c01f806e9fbb0e141bf8306913312d41e8463f907a18fc3dbc7b7113101c602f8281008201c27edc89f107322f441c481b807e053c037480980860eda14cc29905f22024462881a87a70e841e94fd980be010c0384a0194f6293c3c38a009faf0c9c19681cc9fab09ec03842598442188a129c25305fa09627e9c0e101be15b4209802e9fa3018403f4fcf84523f362df861e9f970cb47c34fc980be01c27e3c8cd0ffd3f1621185d10cfd3f0e18f838e9f8314bc7dfc7cb1f7b22bc43c4fbb8732175c1d74fb98732108c2eb803d075d20163db88049f6f199c20b4fb5807a0e641d781e71f6720f43f9c8850fe53ec628586ca9f5f199c3464801919e20027c9cf9310013eb622484629f57143c20b4fa9888e1aba7d3c665052209727d2c03d046617540f24fa386520e4a7d0c6bd10d222e646a88b8908323344204f9f8cc619fa7cec8dd102d3e6e3ff88cd0f893e6622384629f130dbc38f8f889f2f09f43464f95919a1f827c9c8cf0fa13e4645188850f991fc645e87f09f1f112403f4f8d8ba619fa445c88d11153e2e23584ac9f1315943c987749f0f08841834f8586d23e0e39583429f0311540414f7f83da07fc01741a3869a068c1bd4f7d8d4e3dee11486249ef3315c7bbc62d173d3dd63158c1e9ee7088430f4f718616078c16e4f6f849a09141834f6d86160dda7b5c5bb0c192a3618583151519) (ReplayFast.packedGroup 6 0x36c06c89548e6b26b410a8ea701b6036451c873512b53bee03082c905520bf41c64ea7863626cc031805f13c20d4417c88170f861f5c4058a0902aa29bc4e489350d9e02bc16f4a578daa1bfa504c31b032203e2157c2af149127d618f820c855f06bc3c1898314e606bc6bc89f5055e018c02f802500261c7c4cd875314121d440ab86890dde24d41068a5b1392078452b4e55816a14940868e549ccb20bc461c8c5118527d60d782af04ca29243c4878313e9295e031805f1dea3a9c0998dba9413008c009871f0ea21bb437780d093eb10545398a6f0ea61c7c34689dd8dd61d42157c1af0826008c0098efb0a860abc0a580d11d460c7c1c7895786c60d5e524878314e50abe0d786f71df613bc20985410a86018c02f82af02a2255c0db8a490f060d5c4cd429980ee0a621abc05f06ae0a1c3a58eff1e0d0d5e15a837d0592240c4c18a73135a256c18e871f0ee608541ab807701b21a5414c4957a06a399c52b873503990abe0d786f71df613bc209854300c6017c0a884130a82150c20582af0eb21e0c81a8a2311fa06dc4ab8571203a02cc4e088e98dde3bfa157c063082615047f8819111d225f447e8a5713ba0c6c39a895701b20d4c15789f5057e2712157c4130a82295c38f8371055d260637f890181f223be80d88c891d3099401280130f1e0abc35f871f1316282477f820711d10abe157874b13fa099401280131dfe081c4c18eff11d340cc67842af8e9e1bbc37582af11d223bc7328900855f09940128013040e0abc4b48975130202cc0f18e5e855f09941574e658c6e399277dc1af093a126c77d50358f061e144fa49b380c626ca819c1dd13913bee77d8a48a02b08f4808c6ff1fff1fec45a88c69df71e247338eff1df6272448180af19513c1e02f802500260a0c344820c9dff0c7c1754efb926a14fc5374ea39492399e3c789fc9ccb0c6c36a81dd1b671bfc16e8d8392ca23026bcca6f0f122922521c093204d284e1b7818483170d840c24187830e0c0c0c54a0d941a04ec0988d969423018c02f8a1314212036521880c8e9b17ec362874c8e6b0dbc39a4a7b9ca229860998e70949f018c02f815094871eec3ec80f692bf293c209840b063e0e3c1b1836114f615c44af8553033a3b3a513c6ef0ea1286e031805f02a920c63e088309423018c02f8a10942735e46c14a119af23952506c06300be36cc72c812f1d4527e66678c7b0256339a4e2c375206203e23edc8c50fb526ce1ae833e9297018c02f8ccf18f604cc6ab48f78a721d420d7c1af14d51cd6031806101da4052382c0ab01e906be38281af06622722276c6e5137e0bf438843318dd20c9438841af89da12a44c187050816009c01280230036004c16c83310e221b9437383bb041a06bc27384e301a20f4450687351202252c509473583c23bec82088f6835f1c1419887110dce28ac382898309da0cc438886cd0dca1b8c373802505b2004c1068735035e009c1dd86bf14b6104c2a084a903c23bec4e284e914361dfc50f8363136527160f0830d05b2008c00980d11206036c05982e11cca202c2bd87c3144d1cd62098541004e004c1dd830d05b2008c5118a4314a611ac0f08efb142213a406888fd01660b847328e671cc2202c39a85cd116d06be013801307760c340d78a231486078416e880d0f761f6477d8a1109d2404406d80b301ed06be4fc802700260eec186878d138a29840f081af202213a450d8efb8c720ea477f41af81b602cc0d782e1144203d2502c8d50fb127e62098541004e004c1dd82d9004627b44fa89f9140a07842918efb075227ac27480d1202202cc73248b78f8622dc35e4a2790ce3e2a4dbd0050fad0cc627689b709ba0cc44c18903061a28ac06d86e1016640e407b4a2192ca1f624dbc4ed0952260c382840b004e006c1e88a15136a102c00d802707a20bf44db49bf8b7e18824dbc2d9004a004c53186210b7e08348218a5a936b18cc1df8d40905b20b44b2c8d51019242617f82fb00c601840c2859d031d23e63e1881705f113b6382840b004e008c00d801312121c44198832509da136426684e301a20ed451089bf11f20f44507894b816640d2276c4ed09a228e2276c70512121c4481e903f0e220c9419882ff05f6018c03080270046004c06884ed076a252c4e08a2311fa284405980d9196a32ac513895692971c4419884ed064a0cac17f82fb00c601844db894b136a23bc3c380d913a240544a3494b8026009c1da80230e220c9419880d106560bfc17d806300c225944f688f313d602cc06c8f071295289e513818e92cb004c01383b500461c44192833101a20bfc17d806300c21e1c81b80d912ca254480a8a32939f2374449496580c6018406c80b3139e287c4b28f07831e32d46558a27896a40ca4e7c71f0eea15a44ad49b78046004c068841300c60184808854101b226dc4e280b31e0e28144b18787031e15a453f49c5945e1e344f649b7939e1e344da490993061c1420986e50dc61b9c3748909137626fc4e289cf09a213344db89c10a8218e42918d569213009437480130dca083437386e313061c1420980231472134426684d50a8203447ff8909141b289c506904383c218e467e4909921207844808a6101663c1e2918cb092134104480890911ee148c31c8f06a08302cc652503da07a40fe2638a38a07b)) (q (ReplayFast.packedGroup 6 0x1cd40c581bf0532104c26485430ea6134c35d810511d2040408481af0dee23cc3dd86890cba252a3ddc753082a009400982d1040e1a3437587510d8a180418382290cb51cd614c8d79035d1aee01380130992134c1da43938fb2284214cc18b035e0a640e08a4f00c6070403086bb030e133c27284db015603041c986d30daa26ea1c9c3930026009c1da80630e6a25d44b88979128211ac06e87c10f7621a44608f8b095e1bfc1ee8cc502be33723e0c06300be2184244851702a91cd61c98a2b00c6017c0aa8517147211ac24488610f76230447986fe8d770704031805f0b260552255c7c110290e4e18d831112d10a6649a890903160a64082819a853324240c584cf09ca136c0d7802300260e4c35d873501a612ac491885f0531251e38f877090bf102c23142998026009c1da840b00360f44030805f0b72145c0ca8299141e3ff4813891c8533004c01383b501ba253c38f87750ee20d1c1b6869510be1f0c4b889eb0532269242fc97513da269c14cc31b058a085414c47c381ba018c03086d308d6122442f87c310ce12bc4a389db1d3e0f6c750494f81ba2544369846b0912217c43087c30f76219c4608f8b0aae262c50f831b1cb5248e0ad86ef0816104c2c98d850ae912ae0c581af09b613942678013004e0ed44918599129e256c2b28951095627c43c28a3e92a328cc3c289ec929f25044b685650f0a262a255c54b0816006c01383d112b615942558a1f0f0a27aa255c31b08d61b4c031805f0c761bfc45f88c10f861eec43388610956122c1ed8ff9199204ac670492380c60184491473580c6018439a46bb9212062c26784e509b606bc03180610d761cd650885170b26061c39a831b055e25444a786d30c761bfc46088d512aa11ac43084888e6b018c0308a110b26061c15789408d77062c1948393099e102c209806313660e3c1b183610aea1aec4bc896b13162504086855719991aee01180130316136c06983290dde0ba41c7835f06c20d8c18083911366009c27283b5099e102c00d83d1035e1aec2d2841508162854358899713591aee18d840b082a1d4c3a8827d0d8a263c3588625145626b44ad8a3914c61b4c34b80dd0aae1aea1c9c9090316136c2098547145606bc7ce81af031628444c184cf09ca0e4c39a86d3063629fc50f8a3f0a5218ec23586ff09122304504c8d510c10e4e0d7818b01fe041c4c184e506c60c1c1c986d3056a084c4798efa9213062c484893493b703740b38f8a928f384c1ed8e10923b36bc6d683db1b61242626d8013004e13941da84cf0816006c1e8806300c2017c40b87d90b4a164c0c38909025204bc6ba8daf1b5a36d46d8816712392426031881700c21f642c981870b4a136c009802709ca0ed4267840b00360f4402f89091b2e36946b98d9f1b4236740b1891d87b6253a484c81700c604d465e48178b52018c02f87df18ee1ff60988c668fbf04ec0978cca8fb302ac031805f141a018c02f87de8337018c02f87fd194231942d48a608317066c0c58a728f7f23bc07b418b835e062c39ac77d14dd062e0c58902855f065440b41938a7a070c50d418b835e0c7439a82af0046004c3df87d91f06062c05580cb019a03dc18f84c3071e0d84753418b855e1cd40d7831d0f7e1f647c1806300c223a40c980f701ae03643fe818b121d064e1578735035e0c743df87d91f06064c484889386c20e3a3efc135025204dc6d14193863a064c48780d9033203e20c9c0af128e03640c980f88fb306440e181bd01f603e405580d911d2243c05789468f7f06bc18e8735055e008c00987d90fbe1eec3df88611192224c23f86d30dfe276c0e180cd11d232a405880b31239276e23f802300263e0c06688e90da6260c4ed89c911e6145c05984cb091211ac51c49db88fe276c504893491271cd415788931c9e3c1c7c1c53d14353c1e0118013019a249c47489bb015e1ff2727c893130606bc0cd82af14e6130c26b8e4e9cb718ec37f4e4f8fbe1efc46487d70f86219c18e806300c223cc51c86ff01b61adc256854b0aae248e0c3895a9127260c1578735037a066c0d78a2b0fbe1efc46487d70f86219c18e84d709863a9c47986ff0d6e29cc51c889312b523ce31d8a149127155c256473593fa066c0d7878514e5066e157802300261cd438f88930b52164c29e85391e0e3fa4066895b0336248c4f688f30326393a0cdc0230026033448189351456066c727c0b1102d224e0d782af0e6a224c2cc859d0aca406a704c6ed0ea1276e4dd8f831239224e38f8775068e0dbc1b6895b1306240c06c831d13ba26b452d82150c6e1b4480e481780c601847048e5b02ce393a35dc631042e1bfc45f87c3102e219c44982f90c1a1aec25689db06a6255280ec2f90dfe205c80ac8dd117d1cd615790150e6a16a42d28f072037256c481806100be40a280ac1af1f3b29bc3c589fc9df70c6c80a49639ffe08f23fdc8b50ff51cd639a899b06c63bec4818735055e105434789e112c6070c0de893500c6017c4ad810d00ce319a4b1cf0712c6256c0cc8ce30e6e33a24b1c05f12c60664634827119d13e0e0588a109e0f018c0308565030d3bee0318f82941302bc50847359206260c0d7831b06c63bec4d982af0046004c39a831f071e070c2ce81bd0eea27844d686bf042a0d4417580cd09863a9c7ce8a089d4f) (ReplayFast.packedGroup 6 0x3b32737cd1b1cde10dc69047c7919e1f1a7a8c1f904a53c9e1d18416942b0e7c02483b687ff3c8439b8f2687fb018c50a43f980760ffc1fe83f9090614c41d6887990f222bc41d4f4d80ba00ba729ce53023d3c1e39487749d4f0fd42334daf8b5a11923ffcdaf0ffd3a8e06881569d4336cc0854e9f812231e2739c367068539be4628599085a11944624e6d8b1214ba462cd1b085e347244ac8c51129399e0e581c906520e3272dc4710d9528ce2c98a329b5b166c6d64e55803e082a729c01d00f9206e02f881a9c9f008420b4e118a5a21d442b489d913a233c42b4db386060e2a6d8c3d908c1222646188888fc31f846d7c8cd106921ae462886a947f017c0a68a3e9b5b1c243d24a3f947e28424c5c5031315369620b8da38cde19b4365408180c202026d0ca051ea210f47a64a05886610c47aa4861940a21822d0c5a108c9367e2d684609b3b1dbc2b84d978d821b143aa4d798ece1ac26bac6e30ea935ce392834094ff105c539c3a50d9529be194838a94d315ec2974a61894a0332527cfc7113528fe0398041050928e62cf84648f9f20a43e74a378932150a519c49d0a851fae45787ea90eb233c43a4a2b80c22844008807c943f1bb43a74a1b873e010c2f883b6942b0284287811e94230184507c14d00dd283630986ae8c7f18fc1d747078e0e1b2a3f2c8af0fc9280638487ae93fb228c43d49f187020e1c18349ed9f221a024f5c61307ce0f4a4f3c49d09dd278638186ca93b705e42b649d1808e12941da49c982e605dc18349c1885600cc0348f910cfd228e44288a28ae701241dc456f8ae6101c2b749bb881210442b649ad865e095a4d3c0c1134b0c8c175499b8b5215124cbc06300c2263e17f82fb031d262e2cb854490a7214c201497d906e215a4bcc5b708c925d648780771231236e80a88da92e3233c44e496d905a0b7a4b5c41308163f4c1b1856a92d30bfc17d818492bf20ac4adc8dd11b5255e416837692ab0cbc388495189fe059c087491d83860e4241bc8cf106d240e0878f950f8920863e78829107d205e43f88cd10a9203e462880e8f8702cc16f47bb91ba20821c9c1f505050abe0998e52853304cc65e419b8aae06646724197844218820c9c2990316064c4fe819709b21bb429c8816832f062c14c819313fa018c03080270046004c515819b0a2e16a42d285930a7a061c49a895b032e0abc05580cd09ce13942678a6b076a28543e18a38855f018c030818712b628ac205805f004e006c00982af016202d448189c9065a139426787bb076a0f4450a81fd123a296c09783a91d3d066e031805f0336055c0cd818b05321054011801314360704068875306421bbc17481f503fa1a320cdc18b0532064c4fe8023002624d40cd8393019a034c27386ef102f29ac3c28d8514e5066e49a894b0532205c0cd494b8046004c08280cc8327018c0118013032624d44a88a2b1fe227844aa894b038a06f448180cd12b602c40868e5092971d4c20a802300260e4c06986ef1295255619385a9071e0e441af82cd135a096c4cd495189ae2854261840b0036009c1e884db120614e43768193126a105401180130ea21d4c363894b019627241c984a7015e16cc1db85eb1cda39bc1ef8e74920f0d7c483494b864e252c17481f50d19253e1c783030215252e375832703fa0ba247bc6ed11ed25062ee86ca927f360c16f490b865e40ba484c0af2075241e10e82cb055123ce327871090cf123c365485f862236ca35dc21d05650d5e36387508533062c14c83210dde0ba40fe81f505d61054209868d0ea61d3c24e871f0a860d5c060814b0d7624244af89068d77102c198865308be1aea14cc18b082a104c2058027004a008c009829911e60cbc37187110ca6193c1da845f10be1aec52489c91456285452d88670752242c4cd81e31de1217e19786e30e22192438f885f08fa12c43ba894712470db4357490b80be0b3435d828291e7062c484832714d60d5c1b1838d059a23ca484ca491cce29aa479c0631fe2062c5248a6b0f1e23cc4fe832712ae0e32479c8f313c227f44cd82cb04b626b2479c78f14910a6637682990a7e1d443a9871f11e623f61ab8a6a91e7062c20a840b00be0cbc26e87110c9e117c34686bb05060b345248867a00e29ca35dc24920150a66376818b082a009c01282990d761c7c3a8848f14d6217e19787110c92193c2e486ca8d77062c209840b0046004c35d8a01065e137427084c70e22032c2b5864910ce217c52446bb8316104c205802700360c9c35d8a6b09ba1384263871107a215ac324886710be270449688fd146e02bc73648678816006c01383d113a224fc51f8a1f121629a405783bf1cd9217e4818a39139224d4057854f1ce51aee01180130196138453542998dda0a6435d87508533123c14c86bb8e3e0d5a14cc6ed1d461d3c1ab818b064e105420583630ee60e3416582cd0d5e1a340d7c5bf0d95062e0d7818b1cce0a620c5c1af05321e0c35d818b06521f0453948158da63e2c37f87d9a02a219a3e0c363071d0a6614c8a488d770a6435d8a488f771bbc17646bb835e1aec733473581ba3e2a35dc18b037e24d40c58735053206bc35d89e706ad1aee4d9818b037606fc39a810511d20a64209840b0992134c2a184610f761aec80547bb80c625f44ba8969128239544b546bb86fa))) (q (q (ReplayFast.packedGroup 6 0x443e33287b89edb018422a86670bda3db2886c6651091442e2e583aea2130e7c20b50ad887242b2883c9bf0d5d4416259847c941b199c506510389664406051847ca1ff00a410550fd8bee285281cd03905d5035616c80cf81aa00540674f6d9eda43b287dc057089e240c7e8829b13920e0c87cc109039d43ae2fa85e521d543de3a186caa1eb05b404150f38d0e105a878c5110d9543be72982a3203605dc0b989c91ede0e0c16a50ed8d163c9e3a587431ec23c9c365507782da41da875cf610a8a150c3a18866a1d30d946b950e788aa199c72982a3203605e40b686af0d62188439486c90a2942e613e90b89f2f199c7cb50db8842436a872c44f1fa1438e1ee90dca1c31d1436550df8e921a2a86ec5d5075d436e24183aca1b309fc7ec50d78e1216d43d750d5809217dc1dd50d387e60eda868c5b5219f1ebc3d690cd8e3e1de2865c3690e561de24a0c5e91281431e204868c848b431c12682452193272403e808100a60a7c18350c785ae0b441be81b707060a6c862c07d00a60c1a861c4a1077543063f28402a17f172c34650bd88a615c285dc4ff10a61f9c08750b9849217b434982d704121d2c77f50b78cd619a485ac491093e1b2a859c4f90a5942b62ea83dd215942c64208834a15f12e407750ad875e182441a8841078942ae2f6868ca123424485050a98082429e13d806ca14b175c0e98683149e097223ac4750151428e3b3856aa1430274098810ea13f175c04e84230732198c0e9840310a6212c3f287f51072043c0f380b5076142763978e72a137039c075802ea13305bc091899b9ae6266a7c9c0791f26097284bc14d00e5425601f806ca1271bc42534677884e1cdc3424675890600ec21386770cea14c443c9062a1231f84831508f83a609721e7c613079d423641a908b89fa1ee27d5c4511f55422637885fca10f172c23f83baa10b109c39b8680a10712d41e7400d9002198c1478849001a0972840c66303a6003c429507fa0fe0972290c4270a4141fe4038852a0fb010c037507b87da0f4a83cc4110d553db60eb8f6ca0ef04f482d5075852e0972839c4070e5e020414f8340a0e313e4429506f83aa00ba836c38905a941ae09d803300d141a602383baa0cf04f46bc50658bce17e4365506389060ec2290c971109214843405061910a1a6a005cf9509fa043c00587b882230274088505f8c120f1282ec3c50d362214423505b8142047a82cc047094a0eea82bc2a31fa13f561f389d0941b11345064f7789fe23727bac0fd02060c1a7b6c5e10c1e1722729c2a31b4311540404d9d889e015c0414d798142033251cc6150459281630983d293d7001c03c4903889e015c03e463f873218fa46ec0331205217e36a885e91ab111c4bc48d388a228e2467c5b108c923362288d78917b11446ce48bb84ce3bba44cc44b113122d602f8fd4875b0e641d643b187320ec21d5c39907550ebe1cc83ae87830e6c1e043c587360f12453c6291eed225e3148f7487870e6c1e1489186923db2447c8331b4122362298e52906710bc5024829889a27aa413c833104d003e414800e900f20a440347f590521fd23f3c8290fcd212646788488fdf233c3f7484d911a2132436c88d10d9218e44688628fa722d43e9487f91aa234a438c8d51121208e46a88228fd323743f447b3917a1eca437c8bd112d211645e88448b7b23342de47b9919a1ee23d8c8cd0f61214646688a6909f233443f46bd91761af22dec88f0b7914064388500909b21bc2804403909e100a425c84d080521264258402903b214420147b99092100a17cc81d05f1003e3dc800e8f6b1ed400747b38f66003a3d8c7b1001d40a6211902891e704fc0374641865e23ca2b9c39f0ae513b632084ec8eaf018c3ab412180c6048208ec0630239048e0318122824b018c09243d787420f5a1e7c3a1079d01ee030807a9f0301847c0408380c2020a546c3171519047e031811e88fb0e8c23e407380be01ca036c05f00d93dc636f8f7087ab0e841ea43d187420f422e4c3a50b910ece1cf83b287770e7c1dd43b9873e0ee21dbc39f076d01f6030807c9f1f01847c7406f80be01ba829c39f20a5406e22a901a93a30e7c4e841938ef6064a0c5c77b031520261cf8808915f1a742ae88ad110722bc4414903825e02744818068a0ab186c11650538092128c2fc83baa0a316a451b504f889a105a7b0c5071ec141361d083e513a1276e229850313b501fe03085a91fee041424e83830392272402a829b00fe412e2038542a09301840b6875703960074052837d070601ec458c29b060d221644288b0a08f177c2f786caa08b0e7c24c83baa087198c13889c0a0831d6c34e503f88aa0a8c357503d851a1a6a81cc0450415283e02f8a0ea06f198434e5035a03a31ba819c73309ee1502814c3af204f3f6c33f4feb80be3faa80ec0891a390ed61cf849900920ed245cc5ab08c9206617c86bd11722062108c24b060d082610880170411406e0308055054a01fa80ac31f0652032a803c17d060d3d8628286ca9b43368421b84391ec13ff64fe86829fa70ca418f80d0903f0be4419881e9aeb1eac6ba87ac8fc7233c3f14fcb864e0e2a7cec4f50cba3f2c32a4f838cba196c2df86249eab0e7c1da4e5380c2143c0c08e5285330a646d58d9b025a373214cc299025604e475842998532) (ReplayFast.packedGroup 6 0x13e46618d21027a0ff28eac40323a73ef429551d1827a473e0b8905aa23f1a4c3468721223d47362f59058a3970fcc68c51c7809645528e0c24904fa0b5a3d9c26d03a601a43d987c8a2cb17ac7d7515588a605e403e510788a64552873c4110d1542ee02485f1077542063358669094612543654dcf87120b5a6dfc7b910a9035606a8d229b37027427e908081ab035468d484784de211a06ac3f701aa34146cd90d91a49366e68e83f7073610bc6cd8cdb0086017c1cf83d90ce6107433188b519e209bc2e9867f1136228c3dc885d09ee116c04685770b02161c6468d211a3e114c82284990a82459420b4d9b80863fac86c8d1f20fa3f6445a8d25084e04fc1328cf10cc6174c661867f09fa46aa423c41d0cc6174c33f8f2b0feb1fd4452451ba0be19848d140d587ee0f6468e80d50022011c0248c6f1952346c6828d2319e2146c3f7c09319b5146e1368089191a44946e78d2681ab348c1fb88470a360f646378d1d0126347420f84a10776172c66d8d1b1a0a349408285f719e200d40e9826d011232346cd8d270cca36fc3e387ef00d2079c09380d4908f470c423508b8e92150282bc5f72089211e4238d229c5f35cc09248478a360fdc1ec88471c5e31ba6cdc0611b3538be68d8cdb1a0a38bc6924f2f991a41246614f2b83a60792717cd1d1952022464680611b9e349c6cdc66708aa366c884904521cd373e019839b083e19946df87c7221a01a483584f7024e414468f4dbf8c1210bc42188571152417c1e0845b0d361a64025828d0a9e01ec0bc8d209b37199c22a82a32036441a423c84718dd21be33382a308aa406c883868c908f146c136826507ee349467885f7077642dc346451b87ee0f6468e851b09420eec2e58847012631ba423c4a11a46470420e8d1b073610bc4238cdb003a041433180cd0cfe052c09e889b1a3e422c6614847883a10bc8e28cdb191a341408291250cc6349c33f86091136227c451884110de21741e0863d08b612a437b857709dd14862ce856c8a37348c8e190570cc6470481a8ca91a3a38bc025801d083a146c6d58dbf1aee372c02a839b108e116c42b885512e2210433f905f0b96374c8228e530a42366a423c39b0aee211c6e98e531392366c1c18109024e073a423c39b0c12417c4218847109222148e386989b37056c0bc816d1b9e366c786c09d217538be217843108663b2c7978f0d1c5e3cac8e4c1791ca5146e28d8127025e04ec66d8c8d1986347c0b68756a38f1d6427b85770a9a373c85ec1792179470e63780931a39415e68e91c1206a415c3318c6f0a36049c66d8ca9025e04ec66191c31a3d146e6548d1d083a27040198d1b0b9601a41cd90450f9a1f143e38d1f11461ee442b86810a36116a82bc42d085e10cc7978f0d20ae38ba290cdcb1b9a0e6c29051c5811231ba8e1c50920a147061388c6e9b4b0e846d251bf807a1ffc7dd5189873246228dec50f03193eee2118fbaa2af455c20b51bb8cce1ac21fec18107f94676379919ca373027c18351b7a0c2207212fc28d04bd3ece7d981e4a2c309ac8b0510d88724432858d0b1075d46d645891b3830601f28d8c50d0a1645c28d7c66304d646b633f91ab914620728d4c50d082d469e01e85d70761469633187b8a347211442551a189720f428cfc03f028601ba04dc3b108fe026a519c503029e28ca8cec20305d1466e3318848a3331d9c3555197828641f28b6c4a122d936962268da4a32b198c135825ca3270a3c331825ca323051c037518f8842120c86d88792165463639b85890a65462e18886faa313174481451878ffe0eba8c1c503096a460c20b91858b860f5a8c1c4b522f6187c1eb518188460eb28bfc5450a861bb439086caa2fb0fb4502517b87420fb444c514f813a453a8bcc3670245436e01d90da8e7321fc39c517784fe3f228bac5130a2245c28b9c39f00be45560c0850f00fa020420b801d053e455409251718bc617cc365516f893245b61f28f54a2d7010c45a51698b2615028b3c7cf00d113ee330867e86a3074c331826104ba1ee41a884fb067529fe28185930a86151424d848f0e86448453f51658b82458e37585fca2c3198c7e2515f887a1ee2458c07d11623f42891d12300d145761b28340854b0a94153830691630dac458515b82b601f2859c57d216545660a280a10245455e09191558e5a0d028a9c5030a810b667aa83b70bbe42d204dc09b0012034c16c81e6a2a307cc017514f82be453627f810ea297169c2a051498cca09728a3c05300aa0c1a8a2c0490a26144483283baa0bf10e482f500782fe401a434c0a120b6151c091817f1ae512b623584ad091228244345143a0b2179c8298f61073e127403084530b26105c2a0872120ca028c89d5141824a1cae1b4872b068144fe2508f54820f041c07f8306a25b0e848964d79828a35e289ec05b060d44ee258847ca273199c7d5c0631f5544de2fb8f96a26b08741554a05889a2812899c57b0a5520662f5880886730cdc19c88188cb3184c32c5131850244be020806ca25b199c827512b84fe01ca894c49d019d449e2d78544a24b115482b43c1887218241e0512390420eba890c66b223f19a4365511d8196033488dc6f505d1446634784170e6613dc2985117813a04bc4a851158e921a3a889c26d20eb19940e99074a2233d84365866b082d)) (q (ReplayFast.packedGroup 6 0x123435b848681f70c3c3f440f381f60bcc079526386221bf289ec0592279498622184450981497e3ad8698a4bb140c225856aa4b7010c1dd525987de0eca92bd011046d47ce11b91f305c1495631b8efaa09f0e84827525380ae113c1e843cf889a0f3a928c329071d21c637f88711181493e2228460929f0ca44a752179b060b82726c123023e0d9c1a04e3b8876485a4a8c09d12a138e6224807c9c3b1b4c37e45658aca386e1b787769c3338e470c8e1b0ba2387271cce390baa175c7264e399c76174c71c524da0ca492e02483baa0af09f428d4685976211645d4467d802e01ba06fc0e301be00ba1fdc67d07f61a12804d2411a59400e38187ae9c9301346394dc5a0ae400c8044d7f9c9237146bf808f1be139267248f19011238aa724c095010e3922924c2731ded491e9238def0832377a923c425083e3cf2922c49b1ec1490e026843b00f149061f083df1a55400e0479002a47300ec9015237a47248da91fc23319fd36ee13a8dbaa3171b548c5523d8c622cda3ddc7bb11a12f965f28b09021a2d9a91dc643137d46e602291b9019948e691c8b9f0c72313a91cc63b0c6a2e6a91bcb91182e18dc60f523589820f2427a5233888e117a918c66108661ee2917c2770d0148b602b8898a45720dc86d522989f210c44245227809a0f12912c7250229488e7de8532a20f0604883802100f94886284814700de151400a91ef824647bc08f521f8892118290ec75b0ab9486e196825493db10ac4f68068a43305043ab5217809a0f0a90ac5b308cd484e28781710ad948461388f76a14313f4850520f90f214c2906c7e710f9482e3e28068a413040c1c181cea40f0eb443c852ca40b11240b6807ca133426408f520388320eb28fdc66304c147ae00e8509028e048c3ab91ef0a89475e2d28460901b203417051cf8452187a8e0c63b1df545b62878120a23f00bc11183068e431c843918416a1cb011c8b650b986b21d72853c6291ed5415e6318c8b012a324a814c2a702ee02027ddc14d0a850d0e1ae83429f6b070c1c74f2f80ae4392739c7150eb929a61a7837890471bbc4d347e9816603d208ac1151ce505a604480f902d21fa43eb47f98f160c5c37e8e6506f11fde38485b509dd146e333868e86a31c7c3ba433789f229a2131c503048b114420b423d9ec21d0c2a041e58092415a0a7c39b0a3503562bc845a801f0f6468e80d5074e0fdc68d8d05048a003c01e8051916a33c2007c00f1a3e017c2178d050c4e10641cc8051107a20d441d87f3100a3ef445a8cf1029e349413f8fc900e6006401f81271952120c8ff84fd09f2330c690813f220e060e66d808d1919053e0e983990cc6175c13787b91f6a079412e84fd061a085411e835110461fe2028d0db195200fc45a8fc919e209fc7dd8d24801f34140078031007600f46548cf1029e429a007c4191a0a10bc7978cdb00be189c1cc90b9107a20d441f88051f2a023445a881b191a33c465481d32052349413f8fc900e6004400c8127028e330c04e914f001e3484028804f0a06164c22984171fa201f432f828d053e060c1318f6f11620cdc16b830911f20e143fb8d29047a162c5cb50298732198c2eb826f205142e620c842f1e5e336c1d783ad0b9611fc45a8cf11f76349413f868d1f5e1a4c7e48073082219ac693874b0e92005429e911f1a5244ec2c58d210ee21d6c6234f2f873216a40a68a0f116a01cc895803119e209948fd8d24848b347468d83a707ee0f6463782451a3e1fbc7978d251a3a10bc20c8399217220d441f88390f9e216480e8c8d21de349c33290330f7234a48eb83891952470483591c784da33c285ccf2f1a4a347421784190732436c6548105203a323487791d71a4e443442b903323d634a2845c36f0ef140ce2c2845a848b31bc68e82450fdd29fe23e911e93b7169c845424587b20e9c1fb8d1b18de3cbc69280371a3a10bc20c839923ca16a46948245106a20e442c901d191a43bc69386650f72116c819857f098a276c69042459a3631bc7978d2523ca34a42d480371a3a10bc20c8399075a11fc80e8c8d00c243bc69386652066214c3dc87cf10aa116c2bf8d2108a629fc122812704ca01a2819cc6f09ee150c0938141029632a466190b9013a13fc6788d21238e1eca797cd1d085e09c433187ef006e347420c83991e5e347c8198835107e1ee43e784f709fa13e4034906b1986348409391cf195140ce01b8d1d08320e641d690db1952407464691d710a620743e788a300d214a43404f2f806e347420c83990b5240cc23f849d075a32a441f87cf00d24074093812f1e5d40ce2d491f9024e01a43e687c511461ee48198680a4031ccc2a051ff8f7214c48fec65f0e661a3a8fdc6631f76175c41e883511461ee434184f723b147e62a1854909ee1ccc8fbc7b911361a0245ac041116947d620489bb0ad60dbc3b951f38ff620428bcd17920b547c608f81230a8e47be1b38d72a3db05e40e651eb8b6a0e2438487af039a1eb439f817702f21de203fc14b00fd41260a09048a3cb16a48f251e988221a328f3c1410a12150a8f2c3890e121d243d751cb8822150a06ad1cb01a9478e0298fdca3c31bec7328376a3bf123c24d9120a3b7010c13f85eb23b547760a6912aa3b701b41dd853f0d2504060848101060d47663998544a147114485151d789fa) (q (ReplayFast.packedGroup 6 0x4e6604b8ce8a72f175c13a867ea613240c9848f2e86cf0d9c08c8188a72b40b49c9c3e107b635029c8c14320dd4e3e04b8d10a48b15149228548a71b353c1f08d66a2b314248ac538b880e151c26b8544a7130a7c040836105a545461029150a70f082447482d6a1ff005487f43eb9ef60fac30f538582b24d2c0aa53839f7e01a28d9c05323654e060c08f81003a04929bfc4110d1d4326864937d860a22c602a88b0a6f7015c481817311614de60b681209f6709f42f68fb29caf3b344cdc13b1cad1d5e0b6850902821d5c090801d26ea266a9bbc06910420eb29bac29f02ee01ea9b9c4fd09f233323f0d0db0fc242827b2c43308623d929b8c433085e35129b7c5790b0a35929b6c3891a513ece8638fb305360a7c862936b8706093416b4fb39fa20204168805302ee3dba776d0db104241aa773ceed0afe3b9a771c1d31f653976771813b1cb945260e99148a6d335549168d3ca6cf04e485953658d1610442a053638866116a9b0c43126bf13fc3dc535d87b235341ee922d1a75457e27c866522bd05f603e817d11614d6e6b98122a6b3114c0c0807ca6af05040b6875726ab007403e5353889236ba9a8c3d925fd43c628990f0a69f114c0bc8080a69b01547e8534b814204929a4c35d1ae54d1e37982e8a68b1afc3628600a18b2724862534381da0c1a9a0c4490f794cfe18f8892a67b0b44169832704a9410621e9040a6770f741d753398c124cde3ad8c5aa66b0e0c16b533381c222c296bd2e910a93ece01e8fb2901b0c3c40647b3806a1eca16cc3f305b1424601d9090801b09ac00650a58846429292fc43d24bd48be215922ea46310749185033886640ca856c03d215945ce22991728ceb100433a50e386224b5a49ec12712793ed618f8fb4a15700f487145bd84fa42aa1cec39d0b79418e01d9062a5b30d8496c52c586224b12913c43b244d4ad61aa92b4a34f108c8d34a578622295a814c455205144ee285913aa0d710a483550278846409c1d7533180863d52320c6e50c814cbe204868ea65b22a434e42618cca098281cd03904114cae284904ea6530f64233532787ba417a84ec3eb21394c962d284668b4311142d053238a1205042a253218b5a119a8adc44322b54c7e44d86828ab713e42ad531d8af6487298dc5b30d6d4c6637985fa91330e8444c492392461aaa98bc16f06fa072a98ac04300d94c4e2839170a623169490f51698a0645a2987c4190866438c986c97d08b5463e09b918ea617182434d530986d60aaa983c44b082d4c161ed8fb8a607047c203807ca6031fc440152ff8b66487a97ec43d236d4bee05d802ea5f314d420b52f7896a0fb41e752f580ae45f2979c4f90a5d29ce1d18a72a5e311248adc3e908c5453e025915a82ff005400c875702fe455a094c129229d2a2e05a8a8aa5df0a0434843fd82860ff21f1c44307c6118a976c057090d4bae2f88a14a5d30e6c27c84370f714b9e2e583b2a187011c86151d18a1e4742972c5eb24f94146284814120a14b8e27c8530a13b110c231411b823642727d9cfb3075d4b8602184991ea94b7e2228464a5bb0fbc23152db89f2457a96cc1bb24a11ace22584510c391ab635984090d594b5e9628d83231541be050811c8d530e8402d906e896f12dc2b646a38d461aa420b52d58e2e1cea969c6df05bd4b46031805f05311cd62a88734a59f017c03086f59b9a022471840c78dea031c4d24a2f818228ba966c6d10c6e1bee18d86faa5970dac15952b386aa4aca07cc0db01f1401646186fc91a34014468495f92be1d7a964c5b308c94ae636a92b88f6b1fcc3da52c78db60b7a962c6d505b94b0e18f8e378dde0ba26eace3701123752960c0c102a1498e36a9262a57f1c543af52bd86ca1ac295dc6e31b094ae673292629b3700e46cd5031a06203ca3fcc6cf0ff12986009802314c14ade18282b2a56b1c6c3af42ed86421bcc0fe82eca5671c6c2a9875e940b0fac5024325864a0baa958c3250dd20ba2957c415255b09f43474a53851a0b52511c6f501923bfa49ec93d14a614a451150a584de199414b90a4945f018c02f8151038228bc0ab52ab84e24aa62158068945f0304209832305d6208c37a8540927b24f42928527145d24f649385231279212e41c884a9d430ca40df8ea09f4f074c7d352a78972186c183522d874248b2952c44f00ae240c1e8815b0952156a951c5b308c128ae229817914554a8619182e6a53f025c76c528980ae2174944888508021a62841c44b21054a7625a925ca453106c914529b809a417a94cc2a31e5d36fe6df845a9cab004472a5297803e17fc1e952958d3622ce40388b2a52716fc30e46b788861ada078c0f10aee0732948c0a502d6047a947c32105cd4a3602b8a04a4bf199492f528b8bea179436548af80fa3f440ad828d115d4a26227885d10aa2214427855d0ab2056c254808307ae0a34303869ea50f06e448152858866106486d897d20654a0e33382631e0e105a927c599249d4a0644e867ea4ff109401b83aca4fb0fcc24c83b2a4f70a7c14d81011392073293cc4430b4a1ada93bc7330cf549d62ca8460a4e70eb4938c8790a5549be03e81cd00a601544f8526d82020732935c83d114619ea934c5b108cd499e2f68692a4cb05b448147e987c63d5235bc3e908c112360bc8902890f0e841f2889885e7) (ReplayFast.packedGroup 6 0x5066384865a94a708bc5295417880a1192433c49b10cd504e02b83d09cdb1cdc73654118e1219728a9c59522a5482e0978d6d24154bce2be92f2a703143c9c0540f8cc23f1299dc425006e174499d539b82824e6aa06c5a9093a15229e3c45302f216749e3934ea6f3050428493788007000c68e540b8e1e0ccaa00c13b0e6e27b29fec43726bd4efe0488ce0a74b0e940eb802ea73b1424092538d886640da001c0031a094c260498cd8a6070c7c1834003812a000a97ec70f09e5424627e9090a5af13fc97e520d80ae113c1e9907b9e5e08a4984400380063472500cfdb210923ce50088f29adb10f49af484b89f2212c86d4a3f8d4e195a001d3ef07321064637800307b20f841ed8a3f1ada004450091551a2234246898cc11a1e41ec97a8f2f086213fc3038d15051a47da6b6c8f3142234446848d131a1a015c22792f5091a3cbc1e993731a2a35b4146860723ef19848db5195819e48348504a3f947e0f6c1ec8d1b00ae113c4818f2f07a605dc11482aaa06f198434d4a3f87c20f6c81b845507b2106451f801100823f44146939d19ea4bd467e4a3f91e6284451f919526e647dc2188a11232a15e420c839925ae346a4fec9fd07f54b5ea0092a4a3ef34fc97a8d5ea32b355c97a8d3ca06f4e3497a8d429ecb436c43c80ce9cdf12a40ad855a9403004400a816d027e4c0a4fac07d003a032c18f81c6819f13f424181310a59001e17180ce80074fbc6378d05000e27d40018a009adb10cc2189371091a358a001c003002200c4020866304d64efc8c48cf519fa3cbc6b69308800710641cc88f3142228fc7379373000610c49fe4003800610cc6b14e6f8832355469e8f6500ae3cbc98494191adb08a483d4a3f891a346a500c4190732350c6b6848d08663584a058d5901aa457c42a49f59a4a115420c839913ea004402091551fa20a34a098431147e46524facd2513ea10c473792f5091a3cbc146940e93eb28444798d2508320e6450089f52836505c6aa49f59a4a284450088f30a9627d2003cd25274a10bc20c8007002a0044018804122aa40dc33193bf23ee33e496b80d4a3ef09ac2d4814d243210641cc866323f24efc23f8cbf24064d7c41a5037a8260a446b14007885e10641cc88f31422504400193ff085e356c6658661052209ac27f935f103a41fc9f28855110a001c421845b281a40da001c4190732358c6668d550cc20a4427e93c504d641fc41a885523ee000c22d8523240550461cc845302f216748aa934f00960154155836d0ade15c425484f70786466c42153a5947e1154692842f08320e64a088a01002201048aa8fd1051a504c8cad3ff283d280620c839911e646549ff901b2052115466590c50cc60bfc9b0889b10aa1a0422d87330aee15fc6ae89f1140146564798419073246549d28d5526e633ec2eb91aea74b406c8148455083205e42ce91b3269e0a34a0f841907324e749d288570202116c0e6858513e2340aa0fd39d19f14656690826b269e0a348ca85cb203640a40809155003e11548d9859d02f240a40e6941d04220832a0ed01b2052115418f90c4a82311546928419283a004402094111fa1507651f8d25085e10641cc88f313ea506e9ff94198732355c66585d1282b13fc8d749f588325054a0b934f13ea50461469410a82f0e646af93730ba246ba4fac419269e0a348aa801f0b3a05e480d902908aa09ac8ca85cb218a04047eb89f4a82b35546ab934f051a4ec2a09d39d19f550469ce93b119f9503e9d88d5ea81b153c1e1540b9422425c00a804104ca486467f8cd109fe501aa04c73308fe1522a03c2910cca074c83f5405852219948db4ee38baa099c7715403909222a2a00d19b110127d64fa81cc8e0f0c1c10887070cad41ee227907aa7ff13e49fec0d52336215a06ac43101a94fee3ca9000a43305b490c53f9850e39529fbc54d08b54c3698690daa7eb031c17586ef0a914fce1af838ca7e30d7c15553efa7c234729f6c423075e3f6c34153eb8cc24b6a9f4c32902154f9e33084390f714f96330843910914f8e9f08c74a7b70d8c3bb484d89264f6a35ec84d0d794f869ea8d04a7bf436c24181372447488c41d53dd8c360f5a9edc0a322754f663848656a7af075c2e446818cc609ac34044b18962428a9eac09719b54f4e7dc85d727a34eac41e53c7a78e15c29e7c57919c94e964b8866304d648a4842868119f6340c39993a4a79b12d41eb53cb8c260f5a9e4c6610d014f1e3ac828d0d3946fe2bb845a916f22dc45f42b788720ada830d1bf27690ade30485d10cc2108c1d790270c7e20f415b9060a78b13f491851958cc64ea4813889b00063f1c8ca53c386c20e2a75fc5d70ba23afa9e0c5d727654efe01e85d704ea409a11dcfff04754ef627284df0a814eee01e90dc9f43013c7d04db588a636d29dcc84120bd4ede3048c1c86cf039c1b353b58cc609bc84753b18ba2198c13593b10006409a6c1cd8324c54ece3309026a76345845279194a75f10c42c0845aa75b0d9415545698ad21ea29d5c8a327514d56229818126aa04929d4c26b1f3d4e3e9c78ce6a74f0a4434e51f78cc247da9cec2750cc64e729d2c7671b5908461218210a7470294092539da73a4e5a9d0c5090a8d4e7e30a8ff4a73b293c84750c189fe430409450b3826e120c859539b8a1204829a5c50f2695))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec7de87d509061f8404e80cf02b603c405c54399ef6196a9c3c27d270d29fe349874b0d1a44841f684b3287229faa17c7490b5e4d929c3c2490bda4e1c93342b385fa0acaa12c089010a3b72a0ec08519cd4076646901d2856504e0428cda85670bec15953c7a6de35542bf8d5c8667022419953b38b2a4b7a9c9c4110a8d40b68169392a73f169482591d6a727336c80e938da856348a9bdd42b19d129fe8f48a7ea6d70a34168521d888213fc0b3921ca6d30b4416b835f1fba49429aec30715220b548f6c3630d612a4614e8a90a21704d40344a9185420c1a529c425006e2a4452991ed0ba20ebc41f87cf04e201a4042910b24f632328f6d1ed1a454cce029836117f14c96999807ca4f711247cf51eda3da4d04548525788fe454a91ac139026a32c28f6d02d14a5442e09c8d1ea1f70fd499250d188923e7c68f50499ede0b42816c08519193e7e2d284649e130fd49344eb787ea493a60cc3f51f312fe6981820c97b3074c8fd4a91952234725e2c4e50a912a460498a5380fe336a4b6c055273d1ea641b910a8e1703840854333810a338203fd42f0e163cbc19983d900fe1ea49c9902d284221423d4d42b285e1c2c797833300fe19cc03287a907120b54124838905120b4a3d4cd5307b6351a385c70b285e0a7c151829b06660f6403f8425242a1ea2428cd6b07ba351a3d4c3d90ce621449ae902d089e240c02b941307a605cc259861f060e040436086c507061de46a985b50e1a43ec91a87a90a7e1d52385d42f053e0a8c38583890b6a1c2493690ce8fff113c9bd470ba85650bc199807f084a198c151828d1aa60f641cc83db1a8e35c4227848d1206015c1e98d6502da181c96b8cd4866750bc199845525921c2ca1783331ca605cc151902920361ffc1c4906d04e225b4123830692db00dc3318a53006e462467e47ffa85e0ccc1518e53203625b43ff8f0505a925b6a17807f066609c438582a31e5e0e9c1fb901b1ca6064415a8673006e10941ca8f09075e2f1441f87cf00d21ffc16a8bf904aa0cb4190832f06960c245488bd918320dec36a80af12d91c2ea1790ef066700dc13883330e16198c8c48d688e170ccc03f870b1f3e09248368d708e170ccc03f942f053e35c41c4926d0e1650bc199807f1d6e35c27cfc33304e201fc01b8d710712294c6804f05848e27223ffc38313910cce3ff827106651ffe3ff8f9f049241b47824f9f8ffe09c47cf838905a6019433982889f3f01fc01b93c11a053d7633091888fff09c43ff83329d13145420b43338cc200dc19947ffa8561ffc12482711e0a0e2468e828d0e123a22782c07f1a511c2e38590d09d1300dc21284332766172c32b8607271a22a4442897110ba4f2422d87330aee1eba3ffc0650ce60a2414682710ffe50bc03f8e8905fe340c75bc3890b6a49ea744d42f053e0a6c9b583068fff3ee43ff9148915f0e24169407fa85e01fc447c4492591147ea1a93b280ff347403f942f084a147c428c3db07c20f641cc8d4124da113c4818f2f00ae0f4c3318d5f02da0a341518607199e4b5c6b4451f84e201fc7cf4333a312348a03fd42b285e0ccc03f90ef1aa101fe199807f285e147c97a8d268a3f0f6c8778d44866701fc68e8661285e0f6c21983330eb615fc68d844f1206015c457816d09fe330a199d42f07b609c4219866107b210941cc833326d21cdc9e4889b10a248c427b93c728950ccea1785a91a420ccc8aa407f8a3e01fc4478d1d049250bc01b84250afe10c422d8857106e0ebc2e58d2705464494008801f05aa5074106451f84e23a2428f84331a393a264478e891a393aa618d92569d1310f4330942f084a0e64a2788551ada347c3ab8cc2911f50bc446d26d1a410cce229934f00aa0a7c08090c5070647b203fc03700fe1cdc13883330bae5092199d42f00fe09c444690ef1a0101fe03f90ef285d01fe75482711e0a0ccca178037084a223c6808fb9107e20e43e7885900d2358ca278f5d0b5201fc8248e89025e3ada782d42f02f24d3c729828d20c23402754c333285e00dc21283990d2a1984a28888f04e24ecc2eb8cfb1d52513c67c88550b5241246b68cbe9d533c142d4807f2092398c9058ea8a8a350bc936d15502f21674229934f00aa0a7c936838321890ccea178673074e113c48183ed02ee05cc7b7937b07060cca28fc737006e10941cc8661279227b444d889f0f7220e428f9180911b1cdc01b8425073219849d993c90bae27b444d88a3024e04cc96d885d19f640cc4468ea8a89f15fc22d4f098bae17447844821884a41ac4109062a85f4074a1783d9242951360b8941ea89750ec6905449887e1ee2a1dc43d2875511e39b93c886671c3c084865d28361bcc199544581123232a21c089191151062eb8cfca87f100ca1ecfbd0a6150ee39b8661084a0e642bd84f925b6475444d83a9286d50e600e83d0a11b423486d542fa85e09c47cfc037084a348c2e883af107a228c7cf54378cc219eaa1ac5d70ba233f2a19c4010a5550c62038462a85f50ac80e542d89f2348280ed01d19194d6e00a935a94a7175c7dc883d0fe620149da8a531e5550ae1fa92148cb30fb432c542985120b42953d13d07a24a9c1e95427839e03840e554258cc64fb2a11d0f1024950862db84668f5735cc39587aaa83f12d4225856ca837197432d85bf0c05) (ReplayFast.packedGroup 6 0xb2c19393f28aab00dc2aa80689faf263c7eb513f87de44fa859c42121654a8e1f792a2a773016c1ce536b893a169428481450a851a8635082290739449e3a49126a6b73fdc0a591292586503298ad25b262a1a242a3506d854641b285ac5bf21694c1e287806307424c1a9acc01100b63f341db535580aa4eb40405275888a49d298bcb8f0c0a0eea0d7c50b0a1a104422887670a361a343558745035d4c3e11285c50c414c361339406a5d70714928839106be0b42940c78b21c50b8618780b305c149de78582731de148e659f8b3b0f062c92071c0e101c601f23fecdcd0ffa362223ac6690b91039e26384dd07a102fe0738113017e11d2747c39f04c539767e8836b00f936de7478e5d1b6d3a3e91c8df9026a3a3a91cc1370272364a23cc7490a3503a623c80e9015146ce0a385090b52283c2a2931726b5465e224846497032e0415e8b88a2e7015c22783d2a253052c0829128a23b0fb4309865a9f2708cc7714f8b8cce098a50dc3f314353cee2f583e7076d2a4e3bc87a4913f17ac3454847809a3e4a40cc6890c051f8e1ed94548fb30fcc40c47d587ce51e23dbc2a308aa199c357471d8a1e4d5231ec429084a3cea2e1c5e92221162e13082da8a0350b468f4485a5b61f12237c3e725d50ff6024916e86730ce42a2439d8b86187a19cc4c30a8d0b6e0498c72852b12cc822426199b6001600291c3103609848cb8d1d052a128499883d91a3e161c20e84390736116c66193c510a909868e180051a3a00fc8bb82611a490a5601f91771a49098621c839b23661074130858708b621549e28cc322be0ff469042619036347a000cf5d281e00049dc889a846b09bc635423187b6294a094c4070a8d02e6212911c800b336c9ac8d1d290204a41188235000a1f8a05bc41b2452215c06a4005887210641ed803d000a32dc65a827f0cca18242ea90ab0c7e20f4117888526d61a6a002c03d07b610646918609215a1754855930f035a0014027883d106a20ec2c5858103521edc42087d50c7a0f0405b80b924c61f647c5423588720ef467e8ca519fe48e41ef848504fe0e9c20c845b275e3f241fb858b19f606c40088d03236a0e145fd42319952520468e935902522a4c6788231077a0ad40079172846308c41ec83df25c234ca118c3bd046241f493b423184de074c28b8039083a198421c839b028e4a0469186090ba6211c88a84fb046a08c414a889b113e3f1c42087b9073a1fc4130905f0782079c38e804f08de207c16d83390a014a06137841d0b0243049408ccea4ef19cc1fb83951a66174c60b4a9387b64f02094d481152604a43f1c7e31fb2346291cccf321b233fa094cca91a3a0f6c20c8439261a04a28edc0111f9104a60948d1e952752049ac81291a3a2a4c8ed83d922e710741cd8d1920fa3f64404815304ca172c8b984fb1136347c8af8d20a3b7520468e935902522a4ca4381531a3245cc20e8d1f1a4213e49f34a9387b62a4c93b8ca495270f6c20e8439261a49dc67c41299a3a52045498128a3670f6c68c4a9387b64fd2094d4811a3a04a420c841d152504a6654948127ee04a4549cd2523b63462094d3f7290204a403987e384fe3492094d3f7290234741de82b5028e2a4c42b87e3106e48e423f91b30b16330c094800f1a42164c60a51b3807620dc1d785cb1a4a34a413f91e913b52a4e68e8439077a0ad422d93af035a06c40078d2123662a4c9f48bfaa90f41f468c53f7a90234749ac93f6a8d719fc2e5800f10114fde9e093f5a7ea34629e0d3c110ae20dc7dc8cf0a7834fdc9e082651f92004469084531fa20a348308cf0a7834f04678425f866a3f1c12f530d8b0e4c32a28c47f26614fd624c83f326614d6645a9480a4034d640a95045814e51427d0c32327e9173602490448aab51ac3e444858cca182401d83db083210e41cd885710ba215441b910d110a210490183af08da1a6499383c1090a173438c85551f4146d622991b48bcf414c02483bb0b96179c33d8f6124014d962f8927ca4ef09bc9e051df8b4e1d249b291df0d1540ce2e59276913b1074819889d288d4c4e24c85a70e92276c9b28505262552163a48692a907005489d54819a3a51fe3f78c6ea8fb024c674547b87e651e62f583b2a69706049a554779e1234a2a3aca5318dd459e8b388a4a88f109ca2354738e6e50da0bfc061232214240a3817ea8e316642324d9b884e366a11bc31b046d51be8af887325e5442e019910aa8c309bc940c6630ba64a0422d53e787364fdc9f38854a7ef10749d748878fce221a94ac4330f9a1f143e388850f72215c9fb8698a22b199494a91489ec7102488a4f578ba65182455c26f1e55147628e83aa853f018414f911e908b22a44558837108a0ebc000905e9e9f3d5c7b183dd1e9d3d5e1ed83e11ead46ce22991b2a78300f49e0546d8b96431a8c3c03d230e4522a35c8390761447620c84211bd53cce070911c9cef39dc09d8f3286af1b0c1ab54698eb615fca33c5a9188d51961c485af039d518e9a38e370d25518613c86611381517e3a786c10ce13bde1388ef6a8bb1c24928545b824a055a24bc59f25bd028e24b80a30199516660f8c1d0c622e42a2bccc3025e32a28ded1bd02453bde1368ef6a8ab294c6925453809a42b2a28c48f08f9512e281941e8fc3091c120830681e3166496f40cfa1b6)) (q (ReplayFast.packedGroup 6 0xb1c164819b03470fd484e8f990cba3b042df865a833703ac01f8fc905920b1c5c688b5056a02ac9588bd70346118c22280eb007e3f2416482c7171a02ac15a88b525622f5c0d184630892119c7cc919f1fc6061c5b28f09203e304427384cd151e066c5fe41a3861a189c3268647180a302436f91f281d700fc8cf8fc9103645dc45a8fe30ea6125c0d187dd01d63c2403a81871b2e1d4c1328b8f07d6229c5a98465085a111c221861d16aa0b343cf8b611ef231325aacb5f00ee2efa5a9c7a10f3a2d4a453c7531b2e2e3c1f5860716b21d4c6cb8b8f07d609945aa87a1059a1e7c232842d08862d844538c4e96c301d40c38edb19f92d5603a818716c12d4e5e1807716c50fae13282c9058e2d4c1f58c0b0f3a4ac4232842d08862d54601862d17112d5603a818719fa2d547524b53888e11943ce8c0a87d7473c60340eb807e45dc40d87dd03463f2445a80eb05920b1c5f08b8f1b2e1d4c6058c0317121e742328467088e11241f58e330c5a301a075c7dd0346206c01f917717c222d401f917710361d4c7f1919f092e03ac5a94b59888e1ab43c9846481d711240408f8f08ca03ac3d08bf103112d4e45a881b007e45dc5c7875316a644fc70c4b53989e1e7c60147dd8346206c01f91770ea6125c7e4919f116a3f8c02f8bf7171e3b645ac8755262e1b0c36086ef0a2a19c44af861d16a61f745e08e191c663fc41668c02978311247278f8e8fbb1bdc1648baf0fb92d4e5c78b5305920b1c5ea4b5380ea061c5c78bc116a633f47748eeb214a3b5a4afc3a112bd2d5675c8b4716ba07845aa4b5396a62f067f882cd16c32d8403b8bc096b33b6445a881b007e45dc5fb8b8f0ea6125c7e48265233e3f8c3628b5905921e841668465085a112422181870c3a3fc467e8e331db73a945a9ceb91e6e0a5c5a94eb982c6057475c4ea59dd23b947528eeb1db6198c0b381d3108f0a5c4234ff19fe22e6c3148b9c9fe318dc3188c4a96b31c7c40d803f22ee1bdc5ac4ed9903600fc8bb87531d9f111c4674bd598062f545c4863727cd3b06a1c82d48347068c5fbc81b007e45dc5f0cf090ea5068e0d186f706e2206c01f91770ea62f843aa871f0fb92f860d186f706e2206c01f91770ea622d435f8be125be11943d684470ef22ebc5f8c30105f6095416a4be1807e45dc40d85b10ea520b64168ec10baa3b620d1c81b007e45dc8cf8fe30156068a5acc7530fbb16c43d647d38fa61f725abc449030d257e2218416905b17442e98ebc83471d4c3bd8ff1056a068c37586e30dde313c5fa882d17c1068e3a985b10eaa1c7c38983710ea63fc445a92df08ca119c3d68449289a4ac40c381a317c62f745ab81b10aa63b3a0d1c77b056a0c2c9698b5917ee2fc41a681a30aa6257a969c30b0ef60ad4448882f1a42203c9698c3d18a6154c5bb544d8eaa1b145c783f10c0520b6185882c8c9319240cb482d912220b496945c5844a17140ec53e783c233f28f9c1e1042e47ca8abc33f068202842899156a7530c0417d824e8feb22ac3fa93a8a78b199c2289108a3531ac435582290c4143361b0838c9f031674287944c9def4284443855a95170fbc9274a85950a02c45454a85950a02cc5794d9b809a366a777c39f23520b62153c2a71f011eee3dd833a9b730c8471b4bb386420c1a5d7c36d21992eb63c88946969f1b5449f918a925b0ddc732918a92571e145cf490f9256243c2a8892c969b3bbc6dc4b4b96962eb45a6855717652d2e5d78b4b0a9e2d3a5d7c5510aa62eba62ed3e718ba4f1460742359a4a3bdc11a5111873e178c88854b19a4608cc6785441a8823c8a8cac421232943e62da90f8a7cf1d649f34555884a1552a39c42728e500061ee8000800b0644002496d848625b29fec39b27f952be20e84faa95b10749e44f6588423d929dfc095277d4c2604a930881ab106c06a53c3836e4f0a995c06326550fae11483eaa6cf10a49b3510d87364432848c4212121528e2cb94a29f4f099c7d344758bca11d28bcc0a122f10b8637082e0a08b141482242958a220a5231ec41f0c79499e13e9266a0c71084831515780c6455a0b4c0d902d1460e2259182a13f00ec84f5289887a4a22883c063220d053e21c814ea2ff10448bf54ab8e4e105a2b2c565203e0202a54c3ef0769529e22392c8a94b16c4919506787ba51522bac4cf0ae9011e02381050942419aa51c5031f75428e2a88d20a0f3181c25487672146114483c54a197a601dc5be549f88aa527680d9029218943e61c390f8a4031654900459f8b3e3482005c66310f621cc402800b00ee4ed22eec2851fb1170e2ee85c2a9370ebc43c852e9e77010c79d447583ae186423a54998cde0b629b6cd2926da435aa4bc14921514126892805305464e24824509582924252437d12500ae21ba8f1d1252036478aa4ac13f20f9524e22492a2a923109c8d5c661235613eaa47c6c90bf95236140868c9dc708cc2108ee28a67120c299548b8d56248c783548986e634a2917c661245d521e204868aa8f30f64934542d888e1192a06c83510824c9a89fc047227d47e623f91f8a80f011c3f452e187de4b829fbc44926ad14762e8866108460e644b8883710921474a1b524984ee49227e0c13b1f8241aa9fac7590ab14fa69e28c5ca7cf31749f393c58f0a4f129f3c77d18194f163c58c60a783) (q (ReplayFast.packedGroup 6 0x46325acc3d9249d2d5e39b833696ab0f940074a9b8afe36fa54bc3e9249d29fe0208a0e9427248c1a8481d884a0eba3f5d02d1ba117f6333901b05461edc91d80810d623e2434542b182024bf2118cd191a3a08c4920947484633c8c79682311ba109760fa8db88437086c017422f8e4e1dc20f3c3990842457a0bfc21d0561044e01b842b22ce503a056c06108aa3eda004c061015a34948bb827f0022006402191251a32349c1cc8665022634745098419001213dc0bf81e704c2346c22789031e5e494c8b98e5d082e0a6c9a1839d049a0b5c195865d0bd212cc89041e78226347450980ad1a4a45dc0218d19073200448928d270cca106400491dd22aa14020bfc1131a3a284c0568d2522ee010c68c83990022449469386650832002415a800f02fe4774246850082ff044c0568d25056a003c797829b089e34745099177008634641cc8011224a349c3328419001200fc654827f00e6006466d817f0a02441c0a9417f889e349c332839900c205fc66190c123063482089c0ad1a4a45dc0218d19007e32a413f807300221124232846300fa06e41ec8cdb240234848c790d0815b044c45a8449036633c468c826f0bae108c0568d1b00ae3cbc892828d1a4e461c0e8c3d908c5044e3318673056a018468e8a13083a074468d839b015a002468c84f7073e010c8b5800f076e3d5467886f102262a5c146822f04c2349c22a81e7082e19b42fe422f9fd64d3c28041e7873e018422a9499082d044e4018fc71072226c08941d19a3a1074509866300ae113c797828d03a234641cc800903ce0f6444c8d210a0213fc0bf8cc283cf418402841d180ae44946938f2f051a107450986631fb245ac54b826519e23f1c88a889b0c0e19fc8b985d307ce348a0d9c44925b902b61cd81d1107a20d441d87f3100a1fac12e800b116a11246548cf10072074c13785d7276a22ac0f3828d045e3e3c04082d508ca0044025815b06e206f42bb806f0f62336c09380ad036509763318d1d07b622d4678826f007a175c81341d183a23474982805083a3108c45a844919e242ac3de8d2280131ee441a889b00120144089cd1b0226349468e82b504de4c14a358d18822734748bb8011007e010c8928ca91a32349c1ed826121b6477468f400988061f9440e88050f7220d403083a100ae113c4818f2f224a0a346938a971a32002413288b519e209bc6929177007e32a408983d907a6181c8db4113807a436c9dd83ad075e347c691847f0b9629fa004c15b211e0974678800903a242a4020802f024e044c0878cc2952f3f648b58265211e33c2509c433085e349c94c8d1a87e30fc47cc4847811e323239cc5930a0612d444c941f24ba016450946df8a7a1d4a0cdc6d523161ce4460415f99f2355c1198d0c80f30fa47cc400b801600fc7e48265233e206c8bb88b51fc634940af8ebb1d9a3a7433181d3084e13f439b8d29092e34840cd86df085a111c22484431da6383c765910d009a0a5c3e880788dbf3b3439b88cf1a51066e0ad902508920204481828d1d960e6c21b907e82bf206c0cd803f1f9209948cf800b22ee349454d8a971e62198c45a8ef503a6427479487bd1d6e10b422384491a423cd4718815f108d066e01f881b233e002c8bb8d2515362a5c0cd88b51fc61cdc69484971a42057c2be8f09227e16c41ca86de96a70fc47d64a979d662a5c7584a9b807e45dc692800b1f9209948cf881b15363ac489f87371a523ab48ad85b11d5e119400084471d692a6e313819b007e45dc692800b233e206c45a8fe3227e0e5468f87371a52125c690815f0afa16c436f4a8fa5d220d236fc6df16d9066e01f91771a4a22d454785d103352a3e01f91771a4a002c40d88b5151e0e9c2eb94411dea2a5e39b9476951f00fc8bb8d250016206c45a913f07fe3c24a20419b8ba644fc778409985fe0c0c1c7400b83360264005803f22ee22d489f87dc914f34942e98cf0905b20b4600819f16e520b60d881a116c91f7669a8d330ba633ca3e9c82d1dad066e0cd8099007e01bc0938fc904ca467c40d9177227e34947568f210cc613f42138ffd084e4bcc2978d210aee4b7a2e3c6c90d8a14520cdc00b007e45dc45a819b227e0e520cdc099007e01bc0938fc904ca467c40d91771fc634947668e9d1d92198c21384fd24b61a0c23f943d114102667f1809919b50666224808081d70e9c75f882d1dd10266005803f22ee22d41d3839501d6467c7f180ab0336171c60d819901322de20ccc1a1033230fc2728a9681330ad403280990dbf119496f8b568133115c2cc84e3099613940c38c55186e2a5c03a831d01b603dc3e980988b8f002c01f9177116a171a0cdc00b007e45dc45a83a7072a03ac8cf8fe30336171ea1a8cff0baa359a0cdc3d91f923eb4927818716f2067c0d08199180a30fc54b82c9059a139c5e6923700ee38ca005ceb7033603ac01f806f024e467c40d9177116a3f8c00543eb86c63fa4a16877883b31afc3628602834700b40ec86c90d8a171c744400b9e121ef421684470892061c69481a300160fac3ad8b7b18c2067c3bb836318190fae80b8bd0801734946908eb51df23cd471a842700164bca0d1ced31c1e0a5c5e8419b81d6467c7f1819b03461ef475b83f50892119c273818715362dec0d59024834700fc7e482c70592068a0cdc03f1f92) (ReplayFast.packedGroup 6 0x82c02a893716e5082e08c832305d602ec4d38aa9166e0ba40628fdd0d52066406390a90416080c1648573282249a41b38ae1154626d403b8d7c84171aa40ea82d104162f0c1138b79080a0e7c492846328320d9a59bc32305d23f741bf82eb0176269c08c88a7a1522e7a0ccc119018e0c8c31388a703321ba419884e909ce0bac4d3837f07123f743cf854901761f848548b9d166e2e7e14c8123133222c620388b0966f2c2449b8ac70c7218cc59b4b9da5a224d259ccb9f28b218bc31d8b9c96372cec91e8ac695530d845d94a6b8ade2ce2531c3632605260e0dd8b8e83d72be456a825b15d106664c181eb0332229c19182d103de080c1008a5b246e2aa4531822b14ba2dcc58d8a6b169706fc0854b1b8376042a535c19903d629ac453898305a2080c5978323155207bc1008a5b246e298c1158a5d16e60c045a588e90232031c8b6812109a6142408584e5071230a461a8b77187a31442a885250f123d9a531c8a70c4e4c0c7ee836106fa01744a783cb81764e945b983a10c4101761e5805d1b42188a4c1ca6b03d6229c191835f17862aa437982eb01762ed45318983130a4542531c63114ca298c5bc4a6b83d62c6c5e18a6b15512f0e1af8229260529ae4538b1b06be0c8c37982eb017629ac5dac227260529ae5358a6d22a12e7ea2c8c570c662e7a58dc1eb16360b425d9c99903092d9e1b0837d20de0a6258dc199114e080c6274635864606fc060810a83d7229c08c81fd05960b340cc8bb51796096c5f94199914e066412081eb06fa2eca12cc10505d507ae0cc82cd02320b2c45381eb048207ec2e580c70646042c06090a92496096431a84e509a62ecc1f48f2f06c20d8c2b78b1b16732a9c6904635912e3e1c1b0906f167218d45f28b0916ce065474e4b39976e2fd412d8bce91fb11343588411220a368a12cc323021602ec16586270792225c7c38259032e0d8c1d2866d0d62102c22a8f4c912f225c59c8c1c87930c8c08580bb09ca0fdca0b8465081611247a641998b96229c063924b178623f42e588a70c4e2f840f782c915522c841e48b730c720f2c981805d07ee0d840cc4b21964229b21e4c3c9171d2f861e488a717c201145c74be1914e172c10581d507924da25ebc159273a05425e1c5cb246d2d2e453832303de08045549303045618e44ba802e963715bc68e8d21238a2d2c0338d76879306fc0dd837d11fa172c453811906462aa4981822903aa08ac1688201079210142038639005e04844bac2eb0d8602a21e4c8a70b962aa41be930304520b4413e8201246e031c92581bf0712071447e8627064611940828bc305d623a47d086c30d82187435483c90152484c6948d251a3a34842e8857f07fe311247ec5cb114e189c06383230816004c0128413145e2c6c105924b04fa48dc554897505d623a435f854725a207141be838908ca4c0c5e1877311fa34a25e1c61b07ed25d651784150826102c4538627018e0c8c172810525a2150c2a387a124a21d3c18086c526ba187a453c323268e4ac45e18aa9018e4b0c45392a10182104c2a38323268e41a452d80610c4e0b2c16694631c322f5c082806300c24b440c2897497af189c7f74bc3818e4b0c45392a10182104c2a38323268e296c20a840b05d21b04958862717360b2c7c391ed1ee52e6e0608b1b020a4b4258dc9390c6e2442453c8a716352e3660b8c4b0c5e313a59cc63518ad2c6e191862704aa4a8419182e90d824ac49a38627155218841d09237079617145b948a786464a8406080bb018a4b0c9589347114e086c31c8aa88c5b2ce43168ac895ff2bdc57e878315fd26668de811c8c73089431c48a7881e2c6c166868b1fbe229c11a899896372aa4114840f0d162c6a590c63713092c6e7ef942882330c8c1ae811917ae0ba2554cff11ef2313a4d9c323074244f45b948c78a52149c512463984562dca1b3d3951a65046ea2a8d3282330d744d98323163649441c58b211552046c6b9872b06820cfc35f830702321f8417580c50d522f84463802100aa08ac1b3859b0c721e9438484d50ad611148548a3198f626d6a128c98931308dc3678bfc8fc73d646fc8f530fc63d0a31cc59b0f4a135427482d10406262431c8b9d0c562e4231cc62d0c7230724c4c627186a2e6c60b89b51895231e5f089b306460d741a0830716360e2c5908aa9067e046435f82eb018a1aa410987e10e5a1b143958d73171a2dcc11684050d622f0c191838b080a1f8415a92510ef6076c06386b10c3a51744638a31131229e4369823717fb3ffc37c48c794da1b3c37c88c70ff608dc4c24be186460d741a083070d7e0bac58d838b0fc21cb4362872b1ae62c845549251171a26cc1648227053640e45b9818d073e1a3c6d685fa96432f5c4d34aa986460d741a0833f0d7e2aa41754b1b820a2f82554d05b080e10348ab4aa7954e2aa458d855716552aa62a9855116412a9e5548aa70a9e2aca5fbc0551c710d0e392834297c30c8c1ae82eb17af1afc1a04bd59b86023c6bd4bd180aa01ea5e6c4270856376a5e1c6270c392f0679282771b912efe26983d309812e3e191810a86cf0d745c681bb031a0d9c02a802f008a042a5c6c1d5060d2de68a8934696e7031497d421b843e086a5b2c71b12b60a4485c4b6381aa14b41ec945096c3010403747b583a61ed47954b5f884e)))) (q (q (ReplayFast.packedGroup 6 0x2c9c57e86790e2e1cd429188d10e79196e7548acb15821e2469445e196222c5c55e8b190f12262211bc1db056a0b2459d8ac7046e2baa1dcc927127224441118918841708040df80c102a222d49504201840218d42b9420180c6046c08c80c70646080405d80c120de048c96c81bb06c22aa4203840d0a22144c26984e5041611941dc8fdd1ede015431c8b7927b10ee61fb9069249a4d1a105c05707720f5a100c32302160c8c17586f30dd21afc95081ef02360f6408c80c7038a0df40dd81bf07124e6c3f0916d02421dd432d84d3228a099455392391ece380c74a8eed1e8d07be08d819902320c8c09381ef04021ff42f0820b25420bac4c186a91b6e1bcc1be87e10cb5082e3fe8127023241bc8ac81bb041517860f781270bc11ff60f781270bc208040cc89f9038a04143f1c1271f420ffa354c4e51f41196e837811d21fe4a822f0d0a90b9f01b406292a0853f10342a142018646173c14f86f305d64d1c2f081f303de080409380c70cb63d84168835f2606089c5b98a730a86151c3a092ea8cb70c8c2e7829f0de60bac9a380bb03de049c08c832305a20d7c9818105114d173e0f781270236046406382491b724a8427280c50a9201b45b38f6e853f046c14f84e90cad0a7e57081ef824e07bc0e285cf053e04147d045cfa1520414950429f8232066408d83d9059207bc0e2837d03760e2414f810507ff1ff43ef8a7a853f0994093939b024241bc8b6840708223c1c9508465010215cc358827d205a0a7c68e8d291a4a22746e9429f9af637ec6fb8dfd0eb652820f7c12703de0a7c2b983ff053115ce854840b9fbe4a821ffc1ef024e046c0638bc4853f049c06393a104170c8c085812702320c8c05d8fdf16ce082c98141ef824e046419186ef1c6e23a413e80bb03de456409185130ea907be09383231c6e42a40f7829f04fa080c47486ef0402031c14c8543239610343918f610e9e17241dcc6391fb90a7e272811a8403104c031805f00c2049c0cc80c70402151c14c81c5127a40b46e64201818e046c209806300be23a427281270a86080208dc11b145e24d408d8a2f0826018c02f840b0332031c1918463053e104c031805f0a860a641c48a491a3a34a42c292ce853f071496889f90a8e38dc273865a846f08547544223842a08dc18d86d32021082e8378123037622c45544201820a0a620f5c13b1cd5046e0cc8119018e082c36686ef0dd21bcc08d92a1015603040f5851722b215240e2881b04022cec5848b15165e2cf41d482f31412230437c877b0efa49441b18b3e840315240e289f90cba0804166836106c60dfc2c984cf04461a4c6928d211a520a7c5bd855718710a7e3be8bb70cf2313a111c69318c2314c5dd86791a4907ae08d92a1020a07aa100cf6f0cb907ae0f5811b2542030405d80c504161bcc37486ef0d7e066408c80c704020dfc3d28f9d04462e7483789992696478c845422384161bcc37480c70232066408d92a1018a03040f5820106fe3e747ee846707722c241b389b3044a119c584836722e626d47ef8c7a8403494410082cd0cba3f7c928836316ce48e46b5420186c601b45b387e283d7082c37980c702364a8406283b901821ba437781190402197416582cd1ede1a4c036837f16ce0ffc0f58aa3046a2b42100c11b254203047ef811b0332082c37980c7254203141dc8d330236066467e81c504161bcc06392a1018a0ee406080bb0dd21bbc366811904020d7c928930324d2088c14d8227136626645b9836713f22492100c1c5018e04640cc80bb018208045b382992606048c4cc84072699080626781c5040249443bd879b24d20a7c5828b0f16162c1c5818b0d08d61c5437c85cf116d0a7e59b939484030d8c1bf8d6b167a08045518b2e84032c3c3be8b0a8237082c19182e5176a082c37486f305ca0c8c08c8b4b2152196c5e580c70ae61afc361819902160df40dd83890fc2046c87f80a904fa45b43ba86a882370c8c063819904161bbc37486f305ca2f2c32d810b06fa4c0c3f08389169642a42b986bf053e046c10082c90d261aa635487e3a47234a2354cf2318f601fc73b420183aa119c85482d1040209f4354802f17661f8c49288c71439046e2338773053a0b44100827d02350a7e191811904161bcc17286e91696031c0cc810b037604741be93030fc2119c00882271caa09f414f4bcb86462d2c7d08bb5838a042a105c32305d60414105411ba152298c3f08bb305a2080c2b9811b1ba10a7e32d829f26062ece12086a905a20d9c10183b8853f42a414f87e105a2080c2b9811a853f2f946d3420b86460ba4105829f0cb613542738bb28cb7092432e865b04062b825d9c32305d2031c4d3904b21524e7c275870925b249441af8081173f3474521ca4318dd2cde9298a30853f031c4d3820b06464e7c17589d1023202ec06282e903322cdc1b383a1215228c47978057053d2cde8ac90a913f22c22570cbc305a1082e1058ae124a20d7c19182e9166e2e7c32e820305a10ffe3a98b3d07fe34925cfc119134e082c928832305d60d8c5cf8b6725b213542738a6a973f0c8c4d390a905d12e767688eb3025a3cc259bc1991a452b86928811906460bac4d382e90332031c0fe8249249642a45b38f23165e2c24551c3a91629082e19182e906fe1f8419182eb134e0ba47ee81d5166e) (ReplayFast.packedGroup 6 0x4a840fa82bb158d133e5a2873d16520a645a0439382c20c8c09482230b9e005c981836114c6046c37482eb112e229a0b2cae3153e2b7c5788aef15d22b9c36e85530efe4afc14c88e115da21ac39a84d515c90586191889d233a04a411185cf002e4c0c1b08347044e298c08d80c7038a0e443bd87a3167a05845718a9f15e22bb457486dd07262adc37d88bf12b64afc2ab84cf15c90586191919d165e0d1c59e86d716762ab459f816107262b1a0b0c21506361bec45f895b11f24afc739816102ca0a4474d489d8252088c2e78017023622c444e42998f060a6245bcd0504d63492458cd050b962b5c13586931a49229e0828390913b04a411185cf002e089c531811b0232341444e92b11162229c56b489d9a0a031c191889d11632ba415c8ad4913b4d1c0fe889d114f09ac69285ed04d2374244ecadb15a62b745678acd15b22ad436c877d16ca22fc37d48978e1213540eac56f03a91ff636986d9168118d64ad92b48b9f06fc96042238c6a088c40d85ce8ae70c6c70e4223844623a44118fde8447005c1138a63023615cc1c881bf018e2c541c881bf038a0c8c08292a105d6076c02086e90de601b40fa822315de1ff45734223912e1ff45a08acb166618dc111489784162b0459382238576088a3fec5231aba18563c4877f168515ce4f88615025203142b9806e8e7b2ca4558855316891aa6557807715d9185619189f10215173e5b092a08ae703040a94129a6060d8408c8129082218d4090440b881615cc045808f1db915ce72380971c2904a631a812888173b14714808d1e2d0fae5938af716560a6637c88db2569082e5938b230c6e2b02094c22702324c0c1b08121080e047400e8083064641bc17586f30dd21b0400a88e914c6046c3588129038a01bc2328dc482530e443d284e5099e16c41e886250caa04a40378a30802f4c0c1b0822714c6046c08c8323024e0fac0e283910f46005c837811d02420bac2678015003a101c20885090d821bcc27286b107a2189432a806f1b6e04a644b8b8c802f0fac08d81c507221e84093822714c6031c191812900be0a64207840b00da004400b820a8817031c1f5811b038a0e443d0812705324e4c1918a63044e04a42b9840a85330c8c063811b14c6089c1f581c507221e8409482990b9e4674306c68b1a490a6619180c70236298c11383eb038a0e443d081290532173e093912f0b9d0a6608d83eb038a0e442d382990ae70c8c8ce811b07d607141c887a303ea139430642998ce60a12094c12705324e4c09486b10d52437c8ce868e87d7049c9818361044e298c08d8119018e0fac1c8857320de185414c85492396412c3a486b10d530a1c6928d0504d61aa475a8ed30256374a354c2911749196e32d85250a4e30aa32dcc250a5230fa32bcf211d5a04b47644615824e3f7c2b9460da46e19745ce457387d62e3a1e4c3c917aa37aa1f5d30306c2089c08d8119020a049c9508b6107d512b60478d0487d7049c7d087e3023a048400e840721ea0ba21e4ce310773021c68242e985d2343463b808719290ba6637813b195108de64a808f1a9108ae68288471a39089e1af930284170c8c5b9810a83bf06ec1b0818883ab2a9c6af40bb864602ec4ba41998efa2caa08dc32303aa0ba41138fdd06fe1afc11b80c7268e41a496192b10236139426987a50332077c3bc81ef07d60fda0f7c05b089a4f720efc2370646075417486c1044e0dfc7ee819925864ac408d84e50f4a1d9c269896b03be031c9a3906903de26cc96f83f683df007c96f83f708960f5a0efc225136618720ccc22703aa4b0c958811b09ca1e94269832305d23f741bf86bf268e08dc105857303de066415a80c71ede4f6430a877912d618e4207893112761834489868b03be0a2448b4227846e0754958820b03de046c96c84e509a60414928836324722a9c2b78d6484032cf43be8b3e83ab076c11b80bb041608040f7811b03320ad408c80c7095a1394082822b06c22aa40c4845308ca07541d0839f0c1a09241fb41d584564b6411b8105023202ec1058aa900c2089c5b981d51fb908ae08d82b504560fd41f6800e8457089c06382b5033207bc10581db095a046c2b9822b0c1a134c27283b9046e02ec062820b03de0664191835f223e243c4b58d5e8773031c15a819903de082c0ed84ad023615cc11b82270456183426984e50dee0ee45b981d514c629aa115c2cb049201ec3f54227846e0414062820b0ae6046c0cc80c7003e089c0fe8249048241a41e480570fd5089e00f8237020a12b437b80bb018a082c08c822704560d84554805517f108ae11b820b03de046c0cc865b14c608ac32b8d228cb7008400d84d309ca2a9c2b78d5f0cae18e47ee92391ac9089e11b81050646467432d822726d1196e191919d05a1183648989290c1a1b4c5e18ea9042e24ca306c91b1226088c49444ad895a08da2f0c8950c1912b610581ef0236139426984ad14c617841b08a6a8bc34c0c256c1ef0232082c08d84e915fa24ec49c80c7162e134c58f84e5164e041405d80ab060207549288b730ef601545548aaf01ba1cd42a8886d11c64ad45a1879516821b6429184ac846f082c0f7811b03320ad408c80c706464a8417588e903b61b3437486f309ca042c1be81bb0712134c08087e1042608dc2f0865b16822abc58f8ad91662)) (q (ReplayFast.packedGroup 6 0x2014400860b0bb220e442e88a92406116c34e846d0a32153438c86bc8e6b13e421386770e6e15ec8e988a08e2f115482446dd87ba294a35cc425215917f622391971f5a0a8c79785fc8d530a8c4b684550492449404082d50022007c99940539fa2014c16893890fc11a4656382c51601196e4779262891302d424446398f220d42319c7a111ed18b619587108c2b0d8c78345cf8db60b7207dc2e1144203ea2c8c6e30d12365c3a987090bf50c96374832481ef036c07b458f81b611ac05984af136e03da244c6d905be204c255886311b2122435c873a8b1b3d8c45c4551845e251c347454987b23e62293c6270d2a1dec3ad89471846316c317863318be25545d144d58cca10e442944d384fe431a267c4dd09ae1eba238c609222911a60ad9210882b16cc1e7c3ef08cd0f2e0de807c87931d6c2c18b748727174c3fa4367a7fa1f121a9c3e922e50d1e0ed828486770e6c21d8d9a86473f6450d8284863720a400883e7079e19bc7aa83b708e2411a176c6af0ee50966997846484773434636813b194d089e59d8ac70c762c22111c73114e5087ea0d839484370e7c347860284171ca47d8405d88a601720fdc0031b89075e04a8c8083ab0d9c9ca90088333025c6ec4165826236620b0cdbb1699046e08d8d0c82534c249df8d0a8243338c0428c94823b112c1fb411b99c6024463b41198826103401740c7a4922d32062c167232902ee6c78e83012a39a202ec05500f9005e08d8323002e0c041c581c5037606fc02e821d17a2031408282ed254207d40fd806d023a031c05d811902421a4445b4121882a103c10d4119922a245c10d40c78232046c191801706020e2c0e281bb037e017408292a105d61ba43618243018e088410f812122da45142038bbf09d60f5c96483f6823b031c2a482e8818b005c191811b060205841c5405d8646046c00b830107160584191811b002e0c041c580c502520c8c08d801706020e2c0df81c5018e152402e811d0a52347a08ec3230236005c180838d0ef60e2c0e28213023a31245cc810506360c8c95082eb03b61bcc61f863704764b3208ec05d0252046c191801706020e2c082811902360c8c00b8301071606ec0df81c5018e1524950811d16c21f8a08ec525023a048400a801d080e01f40378465079104a60638c2f0646046c00b8301071606fc0e280c70a9201741c6877b037604640948b93184e2da45f386cf06a6043438b833b1a0a209441382c1118623645d592cd25aa467432d412980ba0c8c08d801706020e343bd838b037e06ec08c80c70a4e04a45b58bef06a6043438b833b1d62209c83788d905d61b3496a412980ba149c191811b002e0c041c6877b071606ec08c80c70d9e04a418d81650c6e18c40cc92d5200a235a0ccc0c7064627644eb8be917d61bcc31c82ea82cb1dec29386cf0df6230443f92d517d904a65a48b8506a6043438b87bb25a90176191811b002e0c041c581bf018e2c54191811b002e0c041c581bf038a0594399812900ba0e343bd81bb03221ff459281991676148c37c88c91116164422c8aad161215442698b1c83331ccc3fe877b0322148c59d86f9111216320b2c12900ba0c8c08d801706020e2c0df81bb038a0e3408c80c7167a1e5458a8b3b15f62ab45928b3f0da6154c14c41298646046c00b8301018a0e2a02ec3230236005c180838b00ba0316374825880bb0174191811b002e0c041c581bf0376071406380c517862f440948161820a23a2094c20b0a9206640b28ac680bb0c8c08d801706020e2c3798258802f298c9818361002e04a411185cf02c2189c02e833109aa1e8c535405d82c2046c1a3805c82cb18dc5998ae915562c4c291807702c9066658b8b4115da1aa4564852302cb0aec71240c5818a18b459840c5818a2b0c3148ac4818b18c431b8b2c80bb058409482230b9e02ec00b8227018e0c8c02e86f302ca4d1a02ec0170252088c2e78161246e2c6c313930306c2089c08d832300ba0bac36086211b3a139435b8dc480bb0174531811b09ca1e94453405d818e089c9818017025202ec11185cf02c21bbc1918e3711d2046c0b28347246e2c6c313836114c6075408281990722075c3a4805d1736296a02ec0c500ba0f2a1a3c6271fc907560638227002e04a405d82230b9e058437783231c6e23a408d8165018a189c5318b1b202606649fc93a48333187c47e862082cb189c53181fd163626fc2df88fd0c3d058609482230b9e005c08d80c702c223a40cc8165162a1b4c59d41998f3e229a0b2c11b02c2066447481290446173c00b930306c2089c531811902ca0d1c4f8877b018e075405586f9118228241c9854b154e37146ce84c108d20fac592857d0342122455243eb98d24efc9848ec287271be4464888b07d60e4c6e2858f01024c246da41d588ce134c78481d487270684550829915650d1e08d8161114e23a20ccc1c50f420e420b2c0170252088c2e78b3a82c304a411185cf002e4c0c1b08a630232031c191889d233a05841c9816515f22aac59a8b1316622c8c2a987fd053105961c981610252088c2e7801726060d845318119018e0d1c0b28aff099e18540cc8b26868f1b4436e8b1682cb046c5318161072605943d2839082cb031c08c811b14c64c0c1a38361002e04a411185cf113a05841138323233a05941c081051a2e) (q (ReplayFast.packedGroup 6 0x3d822a1c7430bca219c22a85ed089e4a4c2fb82452622075422984070e861d240ff8041002a1a24375861f167218b4945847d099a150c60a8127123229ec6f493b71c0d29ee53d8de7276e380253dc5270afe37ca48cd3110dd624646988d390a4e15fc7a0491983fe00c42e58425103a20fc3e782d700d234141608b908c3f17b42fb80410062172c9238c7b1ad60754699842d103a20e442c8d4d289e357a122c019002617942fb85ed0d0e1bac12282a70c3d09163a180151542101c122853909960f0623e928a848b1a1c2f685f70026006455084070d46179412291cf002a172c020804514f60f643a18749023a07fc018928b10ce44ec23e84a9096624641e08ab11c8a38fc7208aad1c852ac6695881d010a20d466f8d3f195a3e54557d1e7222e331a1e0d02d0782210c41b881d1a6234e499c8d3687830f0471d8c9c923331fc63d89191bd2379c556c75b266e2e8c3188c5e923318246408c5b12321e0c6204aa18dd61a1c00980190bca187e7b08416848b091434481ff05a23412153c449089e0fda122c2b5002a010453d87490022187c17d824527e60d841534a7b8e86179437584dd25163d84268847c8c3f1a1c15a86eb0bda17dc009801900821d2400885e5048a0e441c682fd1ec21a8c2d482ab21d606dc153c07b18de021c64642458d121a1c2f685f7002600640208749023a07fc694824525f211742d483f71a3a113c5214245848a0a9c15f861598162ffc3c18c0e854f2edc5d3878f176109165508b8a823b091438f804503fe010400c8013002217942fb85ed0d0e1a24375928b023a187c35184070a2229ec783861512460c041b7836d054e48ec1678aab87d23712554c0871a0d29ee3a4879502ae0ffc3b7c2d70d223412351c417209e111c1fb461f8e3e011402080151556251c845877921961d24a118a7b02ae0ffc58d8d22823b082c3f1811d082d091602281ff008217942fb85ed0d12172c122861f0e921e4c3ca87910d46433c5d78a7b059e2ce47918f311ba239d4787826910411a8e30f87932466091438f820503fe17942fb85ed0d0e1a24375928b0d462a8c0ea461f848a1c7c10281ff0bca17dc2f686870d121bac3ba928b0c3e1a8a122c71f0bca1a1c3758aa90ede1d9c1224aa98d0e07fc2f285ed0dd62aa45558b39154d2aae3c8902f05f64002554c01900261acc1058416954f17b469146a585ae3712351c71f008a010400a81db0d462eb44a3908b0ef2432c3bd8749284629ec0ab83ff16722ab2351c0450082006400981db15462a9c554877b0e921e543c886a30d4a105c288815707fe2c2c579822721c51a8e0ed8b3915561a8c288815707fe2ab658590e315e52aae16786af08aa3712554c71f002209147f3836f06da0a9c1678dc4954f0064009844708be105c3c98f07154b0c0431089228c3f0db41808019002600441ec861f0aa22a8c0ea86211f512a8e0098011089a0f4423b912c8c3f0f64180876f0fc6187c0ea84bb07a909161a8801900261dcc105824495432e8c495878709c62e5a3ddc7230f7517fe2ff8fcd04192a7e18a903106f529ee18087690c3d29be5cb863b1885233615088cc94d725c443a841d0b0a1cdca19908494c710e482e41658fbe05946e14a5b8a7e3822484c0b312112666392875490c3218491a89991b99218672b8daa8f7f0c743df86ff8da61bfa245c3190da218dc37f40f788d603dc430848a815f0c3c05786db20751ff616587fc9493068403b8e12891314a42444a2f8a7e1812128d18b258a189c0ed825094430c9c166838c943f06fc5374a1d864e0b341c54a09863e0e2a4fec35f05920e2a17ac2f105ea0dec73292cc93f344f41eb49d78cc636fa4dbc6e70c59020e8a3808292130c3c96348ef8daa242207aca5711de03d207ec0fd002d26d6114830693671aac11486b0933304dc6c448c9a61e18841d2802e844b0c1c3f08ff5044a081a45dc6670d55077e07081de82c300f446440c782c2031c45d8dbc82c3031c0b04989882602b24c1c5070e42151a4bacc43188a1e2c5ff496d8156515a4b5c40708c9255603f8d24927b411c93e493b8a0a141c82383b30946101c2088f610c22172400f83d2927318649eb49339ec212546d1910892630bfc17d818c85331b4c2a78298924f03841b78f86924b3d8405190f70a8d104e2828413080e170a48dd1b1278924661de86092526315a48ac5112515244e331826f0cfd231e1ee88c692230c445a7490f8e7e1d1453948fd89f21cdc89948e3a7523f2a46dc6ef05d523663908a1e91af0c0417d825691a31084347868d0e66172ca4d48c98baa3caa463c66304d6462245bc2190d2e3daa458c6d124a9229e06092a0913b0d840c647f986961fe244bd21902da007403d488b89f210f48ea488988ea440c36547398b261ce48f5917a90ef120c1cc852d10e621dc3dc88390cbe42fc831487f90ea21248fe852e90d713e4a24486388464302414c50f023d209e213873713fa2d5a412c47f25cd204e84090de90031e643b947fd864e087412747f5825231b23f1c4450a16105a3ddc47725151cf672e82aa8e770fbc87e471987ca43f235ecbc7203e308a30dce5d0311182e14793b08bb3016c30d83d28a9b106c708845a8a331824148911488db0f6c20c8433007a0e641488fa70cca445498691871006) (ReplayFast.packedGroup 6 0x7ac69745338e4624520f5c0450bee1ccc0f583368a57362c6ee8ddb086213e42bf841b01aa2f74525885710ea21fc05a852a87ab0f3411383d901ca011402080310e66172c05c83af107221641ea85330d66187c06a8c788d6702e46f68deb1b1a13e42bd848324e5187e6fb85638862513a299c0b91c0637d46ca89191bf90f5611383d90b9600c4072804101720ebc41d8fbd079a011439983d5278e3524299813b090614c427c8d4a8a673a2c2bd8e8488bb3a442bf8e8c87ab089c1ec85cb0062039402080b9075e20e442c83cd0d12011400887331a3a022404a936307aa10b21e6c5f7044e17b41fb8011089612d41e683d6885b356c64a91251a19091611380e50032004c2fb85ed0dd6091422e83f7078e10b2157c7df055d117634385ed044e091408e85e507d21172157c2af1cf51176537861c848b089c072801900261bac122845d085b1c843a842bf88424f7a122c22701ca011402080110bee17b41fb84cb07ae101c15382bf07fe049c00a80e5048a16e40ff80410d12187c08f42bf844e17b42fb84cb00220fdc1eb82a709c6039412285b903fe2c6c0e18689008207fc3524245844e00442fb85ed079a16641fb844b2799089e02081ff008a039415f842d048a089c00c8013002a17942fb85ed0dd61d443908725089611142b1942303aa0ffc0ab8b08844f168c3ce8226848b07fc21682bf01ca011402082450f3a2ce411385b70d650ba609383ff0a2247ba113c15910c2089a122c42d008a0ba429989570dea0f741228cac8deb01142fb8caa8a6714cc174842d023a17942f686870dea0f741228d3f0dd629bc30e8d470a4e351237ac533085a04742f285f70bda1a1c37586f514de187469c8d310a4e34da37ac0130d0e50c44af45338a66039402085f70e66172c6a58c751a5a1bd46a442e983fe10b415f80e5008a010400985e50bda1a1c34486eb150a255c7cc943108c6257c224861d167213ac2d982d705d22a8e0ac876e92af14cc4ab4a858a6610b415f80e503fe17dc54286b315463522359c1ff008200442f285ed0d121acc1688dc51e5e3f4422a861c95472ce426c8c13090634b2542c1ff085a0afc0728205008a010400985e50bda1a1c7cc943112be187454285b302b12a1659c84d909ce2a146094a6f888e150e4d989bf0d5514ce21682bf008a07fc01880110bca17dc2f686890dd6172c2a1853314dd1ace2f285ed239e08a455189be8a6715dc39983d50112025464786b31a0d0f5620d83e1103a20ec41c8fbd10b24d8c1ea8cb3027614ca1eac43107aa022404a8cb9194e44946414a6f8a86106c21682bf0aee011402080310bee1ccc63c8c6518e213e424183e124e51ace16882a305ae473c3d0862d1671150e072804118ee10b415f857701ca07fc01885f70b96107c6aa8d2f08620f8440e883910b2024ca27936319c6357404480951ab632548368d0c885b0afc2bb80e5008a01042fb85ed0d121ccc2e5842d0a861acc6ab8d33196a357c21883d48a8710b402080110bda150a216c2bf008a010400c80130bee17b434387330b9610b45378aa71bde2ac63f184450e424a2a553c5770852493c7438f3d0276120c911906294df10b415f80e50bda16647ac442d857e15dc0728045008217dc2f686890e66172c21686b2848b004c008868712be110c12246b39bf2364c6ef8dff09f21084241927120c510b65378463085a357c65a8d331aae0f5627c8429027621da15fc5ed057e0f543594a6f9eb23a1c79e8f5f0deb04ec24184f90f751ace2338d4c87ab0afc0728045008200442fb85ed0d120f542a1cc7b01260224673915519310f5622b92470d0a355c63d8d33196a357c03384f90af210c443b42bf808a07fc02080310bee1a1c34487330d66150c15f83d51546490434286f518e234c40498089012a2acc66e8c8f1a0e41b469c46f588361bd46328c791233120c27c857924e51bd60338089012a1bd427c857911a11bd66878c9705460b421eac11d0d0e0f3448c42bf8a861acc22b81ff002217dc2f686890dd60afc0ea83e1113234c42bc8bb114de2e5c27582c105ae341a15fc6b308ae047410281ff008200442f285ed03b61a24375868507aa4a4c59c84eb17f60b5c5c882bf1a090f561ea91cf1e5e0b446e245438d66039408e820503fe010400885e50bee17b40ed86890dd61bd45538c771a5e0f841ea8089239e3cbc64a43d596720f5460a84eb098e150c60986e117b52a9e92092931a7a4edc6ad46f58d66039408e81ff008217942f686870d121bac5538aa30c4226cc22a86f4954f115c59c86ab09d611543524aa380261a1c551904f0e464a2a550ccad19064a6c65c4957808a32ba48cc4510d551eee210920f20c51ace2338d1c8a872f6c5d48b9118462fec18682bf0f0e0d3c4ab82dc88fb004400a84b308fa101c1e844eb8f3e18b21e6c019002617942f686870d66105c390850b251509163dd83d081cb17b4122891903fe2a845538b391562150c3a180450082006400985e50d0e1a243758f61082e219c87584f509d603941e6862105fa042c0df86a4956715fc60a4ab188be110c2239292955b219c89d4aa19232150c12281ff008217b434486eb0e9218b423386a494f73c4c1478e3c923316942a180410b522e7a30fc1bd0d49150e00c80130d0e150c20b85e50dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f236ccd290df2136451687230742272c26684e309ce28ec50b890507520c3c27686d914c91be6538877f14991b661df858e8c7b103c20680190056139c3748a730e620d747da8aca895f27fc17cca711a521e3437c84d905f21c8c235c3a915a50be66948371074a0e8c1d086410dca13b4273863d145a26144828a65099a403c36c8313042e28ec4f1846b01b60d2447c82f9101621b43e184af13960efc4b9833095a7138c50b49c5862a03644e246f99a520dc437c4ad18e4619041d4ca5d075228b2567ca2d016a272a561cac313fd2b36371887e8f1b29c43c68a4c959703341924ac9874a0e7c98c47bb805a00643dd820e958b29343c78a6c958729dc3c38a4c956f1be46944ab58de6180a51cca6d14ee1df453840f592ba24145368a2d1396036418880b301e903be206802d00421014015856d01de40641838f6f14712ace3c18a6c89c334a400c802b0196034c0e284e10d0d2ac620287bd173d2aae207840506be47b2553c39f1a692a8e1648fc9173d2a8675b93da950b050c0a2838f11260d749c24a7b803201ba53ccfd1173d136e00c802b0196136c0694a6f880a505c271846285e30e44694801900de283c48e875305e129565e08f0a936b297433c8a708f132c8452e43cb874a0e8417e83270c421dba178c2f1079629643be8a5487971e0c3c48a8085e329e453e877f14a108fe0108405079508e611f82f1047125ce37c864d142d21c626b8a2c8bb721c42ed495f873e0e8478f495794f60a5c1488e1e924b3714a0b8391003200ac0e2891d019624661ff8936922b261419389fe92030c9c1c6476d8eda29b243fc71f14e5173e18585ce81ef0c3c05980f690df49dc6e448518dca18023efc3f712e51eee32082068edf29b4532876d8c622612391c39f1a311be65388a6d0f1627fa37ac021080a0b247e846878d0e2932351c40d005606d4a2d468794e21e24536463d94ee1e0453845f790a2294a2bac40d080a15d42b845e584421892299c01922ee0e42295c2851f910f5620785ed29190f36080940a878f152c26043c181b6240219bc6d30df10ba624c83e507650abe0318509225909160b8916c823b047472642278a8203242a241eb820a12740a5892482d71db48dd411d814e4a2a072c16b274502e634485f701ca089c1ec82af03d61cfc08e804503fe010400a8733048a0b5c19b82e90aee16d443081590d2237046c38dc31b5202e49ef4337866e091434480e503d601140ff8041088611942db886115450cde12285ed0bee089c0f5873f023a00541fb85b105d31eb417484dd09a20f02122c2af03d6089c1ec80e5008a07fc02080190062004c2fb85ed0d0e1a2439985cb0f420ba420b82a7048a049c0ac8dcf15560fdc63b85a118e210841d7883b1f7a31e427c853109063192122c5ed0bca089c0098687003207ac3d082e9082e17dc35183370f3e0394122804503fe010400a8b1b23de0ffa19bc3c70c390ba62e586890d0e17dc072822707b20abc0f5873f008a010400c80310026005420384f708ca0f3494582e91b9202e41d7883b1f7a37344689119090636342bc8d90855f09140f5822701ca01140ff80410032004c00885f70bda1a1c344833707aa0a9c20b852b1fa201f472e82af10c205643b787a10716119417f83cd0a660622157c16d02e60abc0ab876f0f3e0e1c4da8b1a8c3f15e4690452b8bda17dc11383d5054e09140f580e5008a07fc02080110bca1a247e8886f1b9e0b5c8e7886102b21e7c58d43d5866e07ac0ff85f70d12323c04380851a0e373c66e4337866e10a40f5822707b207fc02080190062004c2fb85ed0d0e1a2439985cb103a20ec7de83d50276120c3dd911909f20a9c2958dcf1b8a1684690452b973e111464b808519c90f560228ca8866f039468f424581ca17b46ab80450bda32d419b85f70bda1ccc2e582451a6604ec24187bb09f2357a19bc041040b17b46e841eb844e0f640728045008200c42fb85ed0e6607ac1028df91b26377c702848307f237fc122c3d5079908160f5822707b2039402280190062004c2fb85ed0d0e1a2439985cb1aae34cc65a8d6b0852207409d848310760fe47de8d5f223211141e641eb844e0f640728045006217dc2f687330b9609140f582050a564b7c30f881d106a20ec4208fbd08ca50b41538443084a2a8431e813b066e325c69f8d630d670134993463d9ab6325494d8d3c8c3f09140f5820525be04742fb85ed08ca111c22192931a6234dc99c8d2a8a5707ac1ea85ed0bee08140f5811d008214ac6ee861f088e110c9498de12672375a30fc1eb048a1192295c1eb048a25ac10281eb044e039408e80410032004c2fb85ed0d0e1a8c4af92930a5637dc6fd93391bc914ae022804118ca081411383d9008200c4399848318f20fe621084f90af649ca102c1eb048a089c1ec80e5023a011402085f70bda1a1c1028de31b2a37f41cc842121b620d41ea8e0309f2465c6c094490d6e19945378e0687ab00640098687156108160f5824525be089c1ec80e5008a00c42fb86890e66172c69c8399084a207441a883b1f7a357465d8d650276120c27c83f923fd07ae12285f707aa34e42fb8d2d079a1a242fb8041044e0f640728205008a1ccc295863d03d6215c2b18d3083d71ccc34485f70082011410280e5044e0f6429588751a62) (ReplayFast.packedGroup 6 0x1b3e15e863c8d9b023464542bd935e0af44ff463d818234122b6c2ff0ad918be188921724c518ae1d183a101da1302306c40d005604949e181228adb0c1412b456994fa153c52845238c524a021dfc019143e01ba1a5c697217106ae1a581ab035a27da1a5c8f5036223fa17cc73d05590bde7e88e5d22690bb60018a67143228f41df895e849312bc1d183a101da13042cd8568846f148c11b421381de18f4540417d880a0e841ec8463272903061d083a5018205f4313819714e22994077824914da0b1c52e862b04250b1e20783a5073e214437281f911c9092653880ef07420e94060817d0c4e065c532862f0427285c1cf83a111f905f63918a7104260bb414d8d230182092416682c7056a05f42eb8cf082fb03bc3bd840f0d1627ec4d5834b0e12297c0be831723c10bb620782130c190a6e4da899c843f16dca0b42138182103c1d2839f080a0e84109877b05f203bc31e8a0715020b3416583630d1e087c0cb85fb0d5e1afc3b9421f881e0e7c20282490c8a076417642139a52103c1d2839f0426087c34783950bf62b240ed87031396217c53642139a52030415a801900421014126864f01c2084c5368fd1135e2ac47e482cd233a27fc4e5834b062e24b2109c0c1081e0b1c3478212843f23e4060839f0032008420281f9059a0b1c1ca88510f5e3f448bb85b51461084e00c80c1058e3f24165839f0492193c07081d90f4e1ebc558836d0b360a8c3bc40e18712435a060c2b50032101453880ef122a189c4c286fb070a0e241bf87090f7a25cc06080e101fe22d48bb8fc9059205f448282131df629b2109c31905ee08544d489b1035a26020bec3a5073e1b3436b86cf0c06297a07fc021080a2e7c7e8807d053605f49a1815113ce0552070c2b501de0e240108405074229ec5cf8fd105460a6c0078f828183245453880ef0df610143de8389003215b45cf806f0032245420287bd14e203bc37d83890e1226144b987a50ada2e7c1c2840d018203fc8c8872b01c103fe5388915130a1bec07780c1071200640a88153116a45dc4fa40c1856a0e7c20287bd0ada03bc3848389070a189c00c80ab01fe03045cf8fdd116a45dc10989b92822087c4d086cd238229b24dcc3d913710386085815301c24e8a4fac709081a0e7c8a593bd0936087ca0849b98742042c055800f134303bc3bd8a19122226e24b9c0ef0f3610143de87090712189c15a83a5074225cc53686cf1df6084c10b862514c925ce2078019004210148928aa30d61258e070889c924f06ac06d902a8df729c4077891505aa2614313877b056a0e941d0891f0f4e3df44ff8a6d14ca0c4c36786fb042e258a48fca7101de1c2448a491791f203ba3efc8f9073e0e840ea87de922b29c407788f9073e0e840ea83f7142d23f61fb88f98b62505a428c3a5073e2142472c68f0bf521c620891f484470d8c111486d865a249a40ec42711f91f8e1d187e289ab0e6c26a480b884e2d5a1b8c37127d115162ce8544900300dc40e46ff863a1bfa3e1c1b7267d1f062118bcc8f77164ca2546df8f421b7a275c6e309d5176622685d88f1b0d8c9fd40ef8e6603ba067c131019d1dfe20392c88e6310848464103820627d2374c033241505a604981688dcf09bc84f4687883a5182326c421240d192601994008c8f10a47e044e1884e39b2263c423272d0f2e1cd93e4845b0e941d0864881df34a411686870c7a29dc25780ef06c60e3c27084c7045a12bc194831f079624144e58a571182259448488708797189c1e5456d804210141949324898f131c270c22d14d9131e25780ef0c7a29dc1b182f90d9e285c26382b5071e0e941d089152382085410b89af1efa2992263c4af01de0e4211ac1a5194508b6257832b01de18f43e08a76844f3f2453c40ef85f227fc398840d01de13640e18547038600ac00c81c5019a01bc20681bd023e0ffc192891f125223940598ca881df18f420683a3080a0e84077830306c60d8452c89670ae213048518a4081df03bc398832b071903be398832b0c7a1c8c694840d073e006420283a106fa29dc1138a7b029a45dc0df81b7282e131c50b83f709a203ba113c63d14ee0df4398832b09c220043bb86bf0c5a2a842a28f6f060e08d42b6862d06561c8c694840d005a006401083a105920a2411684ed0c8e083450b82eb044e131a2b6c40f005a00841d0868f0d160b24276822c8a8b10342028175096d1386398840f080a0e8427082c90d5e13b434587310742103c20284e105921abc276802d059a0cac20680190512083437482eb044e1512270c731065608d627082348a8b1c8c694840f005a006420283a105920b343579417051213b4263820d142e191c19844e1881e1a3c39887231a52103401683a10f760cc437482eb049250ac81c82270c9a285c263cd251a3a1cdc1ed8d3c846b103c347837d0e620cac31e840d080a00ac95882350e5613840df81b7024a151437384c70c5a03be2b680ef27b51516206801900561e32270c63d081e1a3c39892b1046a1cac206854509c21dfa3c6c0d10a82055a11ac23513411dfe206802b024608d41ff89168e6334a455b87310d0e00ac20681c3023e28e44ae89371f0a40844f14731837a1a1a37cc1f5049d1b662d98dc48c7b34a43ac863d1471088e207840d06ba088a31ec7591a5212bc37c86d909b2)) (q (ReplayFast.packedGroup 6 0x250a07ac0c11a521e843cf8795081e1014193821301ea088436b864b15561ac41c58021080a0aa403e9155037618ac27940f59a52084c193862701821e84a0b879f08fe00640fc81910702089c6e2806f1f920efc9e1825d01e9089e202802100fa45540dd862b0fed07e60608d290f2a101420786ab0426089c0fc4237921e0a12113c021080a0bda0fcc0c11a521e542028213064e189c3d094170f3e11fc206801907460e845cf806f1f924f0c50e825d11c615c4181835d03b607e426084ef1d4202ac1138a7714da278c14c8a3a844f291452889c30da218ba109c0c10f42505c00c8021080a0e24166821282ff030469487a1282e0064010840502fe0e241bf8985143a084e165822682ff0304694879f0f2a084c1c383810fbe0e841d282490c3a34a4202823704a229dc5368a6514ba0cdc45f89cf116e26bc0bf821d21890aee48780c0846f03041d2839f0dd6243c2fd421387420e940608795049218743cf839f0746084c12886eb0bf6180439f928a842703043d09417004210142058e5d07160c9c3ef42038a96153c315897a83371b3466c40ef8406148a060c63d0426261453880ef0336084c10d831f0182103c1cf801905820aec4ce89af233a0d7c1c5868b043e08dc0378d1d012a023c6e480031aed08de53880ef0426086c060819b063e0e2c10f840d0042101451193c3038628b403e8541046e29320cdc2130c7a086c06089150c4e29c448f8a6d069603bc3bd89cb21c6076c8c588c112ca0e941cf83a3130a0aec0f089af14ba12dc4828909145a1bc430186cb0ce61c4c0cd434b81de1dec4e590e303b62614160828313390cb60e28fa2864334241ed8d0a85f300dc89142ed86ba0d02163c3a5073e180403885fa8537023c64d4249881e00640138021080a00ac1d089b311921aaa10dc985058a27fa10cc09518dd084e060840f080a084c10e8a7101de0c8410d81db04920d7c10c81f9053608b43cc86ab05550a6e077877b074a0e844e58a6d21c6189c111c197044508661098249064e086c0ed8321043229c4077877b043a030414d82c7139629b4871862704ad092610d81db0642086453880ef0ef6092414d82c713fe272c5368d830b9d092610d821914e2084c10e80c1081e10140fc8249045a093c355821314e2086410d824901de1e5c1b6832f05da19cc1cb821d01820e7c20282a900060be422c8dd9218a04a217cc21314e2086410d8249043a030432989ac85db29c4077821b0432084c10e80c1081e0e9400c83a3080a3f240fc8249045a093c355876113c1093e010840505f1092607783a507421e9c7be834a8437086433980c1003214ac1d083a5042629c407787fd043a0304127832f0f4e3df41298627065a0c8410c8673072e1dec207839f00421014145829b043619443788dc500fa000c124886f05da264447689930166244225bc35f077d0c8610c8213043a030419086f9096d148e1d2839f156912de20783a5053607f4379821a84330304538840f1a4a1a2c1638219042603bc3d3836d0d1e0e8c89a876112823d4210cc2190ffa084a10cc40f043207e434780191f920e5c0608d7f00062a9a10cca710a46103c34581db072e084c10e80c1080a1b3c2f081f5043208b41978923096e0aa210cc0ef074a0e843d38f7d04311b3e1d283a11ef6076c10e85e103ea0ab425b832f0431178601680191f92083c6bf8321096d148e193840f0d160e5c109821d0182241c25bc39f0042101403e800313923c4494f8f3e872f245c538434b83b60a6c0fa821884a329b4111ca650c52297210cca6513fe29b452e85231395084e538839714ee0e5c202840f0d621b5c11182c704a20af434582130ef603041cf8715135e299452e82190d2e0d2c2dd8f131e3a23842e885e084a3103c10984050d621e8c53b89af282e10140108fd10182299434b86e484470e5c1098405081e1ac436b87a7044629c453b877b135e1c5453282190d2e0d2c470889514da429c52e422394e20e5c3d2877b080a103c35880c1096e0c0411186f3135e29dc36b8a650e2a0c9c1a588df11c225944618a6d04a2272a25bc3270b6a0e2a257ce2d1d8e02146e342c78c9e0b1a1cbc4b706c612bc36785770ed61da41b4802b081a0dbc092840500423f4406082bd0df626bc1d0883300561034092839f072e255c20c895d00ee389c7168e211c1a19941ed84ff1b7d1bee15e840500423f4447c8eab1e36388c78a81670df62512367c4b7074a0e8c1b184af0eca400c36544b7881e101453880ef0d9e1e6c3cc84b70d5e1d9c11083a5074218843258459282e10140108fd1135e324c03b895d0c5601dc4ae8221074a0e84310864b10da13ca22cca4d08b2285a25bca7101de1b3c3cd84b70e0626bca0b840500423f440608a4d0dca0a4414b80191c4e15e42c08e25190e283c6e24703a82e347225bca7101de1b3c3cd8763135e1b5ca0b840500423f4406086e50e0612dc047863c896f29340608327282e29943818459142e10140108fd1081e10341d2839f00320e8c1d082911c42387c3048e290ca21a2c52e8e2b0bae385c12187071b8a01bc9e184b68e0710140108fd10df70a5c1488e228dcb006437d8f1b1c96022c04380771dc237cc372895c8df738d400c808f011a01dc0448ec712ba371c372c1b700dd1b5e1d283a10bc9) (ReplayFast.packedGroup 6 0x9e0fc898c802f00640108405018601bc06380171cba0b0400b84050032030c03780c7004e008472e86d8804f030c00b8021080a3974063801900de03041c887a10175005e0638019018601bc00b80c1081a00ac01387a107220e340de823f063e056408f80fd1b8a24a42d683fe804f031c00c80c300de03041cf80270722243ca0b87f502520fac0fd8198804f005c51680270216030406380c302b20e3448780c7071a087c00c80c300de0e7c0018a55050e2672085c0c7018605641c6821f0215056600c802b2029009e0638019018601bc160839f0746030437684a7282e0304063840f074a009c20287231e4e000a08ac7410d95042e0638019018601bc6e240fd8dda0e7c00c83a300560cb429c80cb094d031e06080c70f42505c1c48019018601bc10180c1018e1e841c487950032030c0378017081a101401580fd125e28944ca80671b5606940ca88ff0216256207ec0c707120064061806f01fa24da085c4c90ad647bc0ef40fd835236ac033899c818f031c69480fd02162acc526410b818e042c26e941708b2347207ec0c102161bb407ac87f14ed031e39180c3002e0304207839f074628b429c86ed094e135c26d8a17258605f42de8752818703042068019080a00ac07a80c3018e14f436f82490a6603f40aa8fb524a20344319872509ae4e1423185b901ff06045cf40c7818e2932061c0c70182005c3bd87a10f3e28945288a230dda02cc06189c3015623fc18792630daa24fa07ec40f081a0e94013840506ba0d847939384818f03f40ac816901ea0304206810b0a7e0554109879f11f204549c28361018e0e142bb80fe818f030407a810b02d214fc0aa8213046a1cfc2068115270a0d840f0802d11f2288c0ac801907160c9c10380c711da06b41f542358182042c29f816901ea0554109890f0c09045606080f5021605a429f8155042623e401084050e4a0454113c07d173d0856392811512b9084e37680b3081a34a45428783065629b20acc0c1002e28b4061c0c302b1078607a81690aee505c0f082030721078607a81690aee505c0f082038dea2e7a0f0c0c102d2243c14340fd8182005c07e416981ea030400b81690156206c8cf810b1fc20d0c0f080fd81fa29da0f0c577282e24144f181ad01e6338467187d70b0a15e431a416981820564085c017145903f63ca80fc81eb030400b81c3036e042c7f1815901ea254c512840d080a1d642b885531a41056637680b28217070c52681c3282e10140db8017081a03d43ac8571145a042c694878312ba29b42a984dd08b2352a085c405004201f4a0b83891b8903d600b80c101ea288c377887f146903d606081b7037e064400b810b0ef61e543cf89d301ea196c53e410b8182005c07eca2d14ee1c7c52d40f5946a259c48686ed01660364187870481670e7c1d1853f094d005e06080f5044e02cc37788e910fe005c41180fd1fc606dc20684050ae22934a0b8a77120a257418c855306b631e40b48d4a81fb005c05980c10dde21fc18f92c311d2089c20680190042101407e8fc9233e22d44fe93c31fa215c44ae8a4d0342409207ec0210166030400b8823063e089c2028a4d282e24145cf81ad00fa39741f587c30f3e03fa00bc0c1016623a4113847f00321014015806f019a005c07e80e30177505c5cf40b3803211fc01580b301a6089c14f806f01ea03040108937159e2934a0b81a90a4a07846c78e8301763964044845d070646d470540b381ea030400c820304261dec3ca879f03c2272c53b8a6d061a02cc2b9890511960ca40df81591f9227f44d7821506b2207c06b810a82b303040598905037e0ca40ac87410e1602cc48281bf00560bb45eb42139a52080c1138019004210144e58a4d282e084c48281ad016632bc6518235036e319403e8089190508d66578ca30b0a283c6584203818203d4055823503c30e941cf877b0f3e272c53686e10c5e076c0ee81e10406297211ac019005611fc0688213837e0ca496c838f06c615d41b1835f06021014010807d044e0e941d089af12ba2aac53b8a4d282e068431282131dce2922113c47f0182103400c802b0f42089c0e1853d0dbe092429981551fa62a12113c47f01820064015823511d2089c0668303002d08d600c806f08fe00ac0698299003200ac069840d046a06f408f85a9123108d600c802b01a624dc4828acf04690a6606087a1038a253a0eec9cb03ba2672124c0c10f42070c29e86df0a66056211cc2e110221fec11c422791d21e8400c802b1f6a3f0c0e280cc84071bac40c4197874a0e8c3b7878902fe1bac523417f874a0e84124861c81eb030420783a50032008420283a101ea1dec4c2832702fe2aac10182cd059644947e486b10d5e3e1c1a881970c96118c2a28b9e84072aac480417f81821e3436b8299040626bc113877b02fe0a6437b80c10f1a006415c8fc905e2288414093a885731014010828d1fa20304193877b081e0e9401382b9133a0974510828706ba3c9c30689248583505c6e242b9857238b46e384af269201dc033825b129206dc490429981820b34165899d269226bc12d89e282ff03040bf82cb135e1b5c3c68d27044f29dc109c69714c9080e1af913482ff03041938019004210149f9838d07223f44536890b14de4ea46e28a0f07aa1d4a07ac17f01ea26120fcc2030aa6))) (q (q (ReplayFast.packedGroup 6 0x2b422a805f1f160454209860f0d16437c50988ba82fb476c89241698f6e183c08a415984fe45920aad0451b45047e40484d724b5045600b866708aa01844c490ec82171b0c28a40f589ea03d427940ff8d4e2eba07ec13d20dd03e61108645137d03d63788e5a81e724c4799818c81df005c78394ab0ee90376019896d00d1020e0c48082818f35a41198d0081870fbca5240c1885613ea05dc0d309be032a059c433086a38d2016c2ff1b6500ae210946e804f13e4986402188464f2200cd1a71fb6131a00bc01713fe0304013802114da00ac00c8d290f0a03d2015c627074a0e843758223032d008601386270e460084271817d142d009e00c8d29002e03044ff802b14da1e1453b80270dd621fa013c01713fe030401080191a5200ac536878514ee3e244ae834d033e1c7c01389cb06161c8c0168a2d0752285c2658a3b01ba205452b854b11961dd4418836d057a0dd2016c019004223dc060402b8e46008426c846b0182008427389050032136451686e3004e272c00b83a5073e0e8c320821b130a08e436581db03ba1a240ec402780321c8c6948021002e03041d086ef10fe27fc53b878514da136427384cd09c6241451d8a1707522b44276898514ca085c10d892680330304010879d003202cc37780c30056066401683170ef602ec1a7802706ed030e30383a5073e189c3b6825103fa1802013c82f11860664013802c805702cc0cc80c1002e00aa05dc02101821e4c53b40b3804203043c98a7701820084059801704360ad4202840f0f26006430386ab032a0af2059c0b3139606641a7802d062e03043bd89e301764ae41bd40bb834e067c10a8936816706641a7802d0032181c01080c10f3a1dec4e58317074a0e7c448892d105e189c128880f0dd618040ed92c4805b0084060879d14d9006601080c10f3a29b401080c10f261dec532817f0c4e00b44e586d5231622fc46088cb12b6259441880b3018200844e5879303321dec20783a50746101448786cb0dd629747b8899d01fe278c87486b10dae0062059c199004203043c98a77069e1dec00b87130e4a1d744f1869511221b5c10d402d818200843c9817f0c4e066453b834f062e1dec00b83a507460e8437786cb0e261c0445f88cb12b620c43ae83770d2a3dec15e4019805a006410680c1002e0b5411b402b843609740614027862e1dec38040218216008406083a5074634a43a381148043005c0608019005601bc7e480c70dde208c059825d10fe06ac07e8d2900420aec4cc811f004e243451a898d062a0b141bd8a9f105e02ac46183251c3a29f2013c021018e0304377887f003200ac7e4806f01fa34a415d8999023e03bc41180170356097401388ff12fe277c52282c501760bd44584027818200640158fc900de031c37780fd1a52008415d87550e2621fc4cc811f01de208c00b81ab04ba02cc07c831501e6009c4ec8a2912ee122c05d40f991e223ac162831306f620ac4ad92b3256a239c2a5854f0c5623ea079c0c1003200ac7e4806f018e1bbc07e8d2900420aec3aa871310fe266408f8823002e06ac12e8315004e387407982c501762a7c0aa89e481e703f469480c1018e00640158fc904ba261c38487de81770c541d183a1058a0dec54f882f105602ac3ed895b11b60c9407c92b505fe0f1c51e402181fa030406386ef10fe0064015806f1046005c0d58fc904ba02cc4fb802111ea27bc4b78a0b13aa0c6405d88e111861f6c70e80f3140605560558324818f005c06389fe81771c6c1aa875925661d7c05d894c8043005c4fb80c1003200ac0378021080a1c9491290e900fa25344d181a100ee321c09f8344818f031c52640ff8616224416e82b5068d031e06080c70ef61e1c3c78a77257629b2063c1b101820064015806f1a520aec063871f0f2228bc3aa8169061603fc4f1834906f220bc461815914d903fe00b83690f55031e0d8802b0182055407f86bf0e4a047c06381a51a520aec0158017081e10140d482b5043608b410e86ab049d06a60d48d28834b34a415d802b002e069415e81a9818200647e4839f1a4a341445a8cf10e12164452e85d32881069606080ff0e4a047c35f8155036200ac063ca8d018e0de441788c30dfa498c38086d10c4e0b1c4e340ff9a520aec07f4195843a093a063c9cd018e27920aacd29002e505c3d68d1d09d2116207fc0171ae9031e1858a7d14d220ac4ad92b52566152c2b480c712c100ae0ca802b073e505c0858d29002e0aec3d683a11a4a1c24118402b805603fca0b801702aa0734082872b0d4505562028021044d03fe202802100fa505c00b81cb173d00ae0608195282e042c69482bb0e3e18143c8802106de03fc3bc912502aa2e7c01080c10e3e0dbc3bc9125002e1034015942723de063a0aac62b173e06d427740ff8182505c43f86ef021634a415d871f0c0a06940d480ff02a906a600c802b036a05c475141a5803200ac069893710c205c41ff4199802e27fa085c01701822b0c566810a832b03f4694941701823474682839f012a023c6e48d77121e000a0b4c0c10dde272a0acd2630dfa1b4c4de411f869e0d244f440b3819202ca013c34f117e232c4ad88310ebe0dec162802681fb005c07e810b958a27fa07ec77b002e03043718d851585031e3158a3c81870b0c4ce40bb8a9618ac4f9854f1415) (ReplayFast.packedGroup 6 0x199c1c0838d11a221cc698884f08620b321c6c41b0a5e0e062c393ce86ef14541bb84772795062620d818886d31ccc1c04133924604ca041c0831a3904be116834e8107033c68d8c6f025e020c6e2412fa5325112041c083015a4a642838505025e02541b48d06825f020c05684f725320abc2268399012a1fd4097935b02290da68b882e881fb2ab43654083819e020c67a8c6b06d231ac94c9442810731bc0448c8d01064a6407e438b812a3442166c44d11760b341eb4133a2fa01640994387861e23ba099d13d1ede1c3c88e4083819e34f41c583870106033c04a8d088107033c0418d3f23921fba041c0cf0106350487787ee810713e42bc82a308aa033c313826d010634ac9208159012604cc0408cdb02da330a041c0cf0cce020c34590c30e66191c656438b819e31ca1c3c0cf1ff631ca1bcc03d0832175431f434f8c3601f20bec42102f90be62e283d683df3bcc1368dca82ff199c827844d06f61a2c39f83790a2a11dc0f7417da0c621e40c640cf82fe0be422a80cf00e204a413e82a300a5033e68e817f19b6025c682817f077a336c0498097085e0be480d80cf0f6e44940be8c6b0c0e26fc008804b18f60f7c1e28843106e0d3c638841927750d3e00783b685f305fc0c18d1c82ff05fc68e41d585420df4169417f83aa0be4038817f01f90be6a2281d500e2318c0ea807123890bc62bd84f9042d08de4be8562842f120c01d864c83ab08dc10b80cf077a075468e8d051a32348c678824f88323e4a097ccc118da33bc097809d083e09b412742379a3a0e1c17c90291fd6085c06783bd04a61154333806122120d5468f949f069e0bfc80d89f10e1a0ae417882370c3d0e1e10b816486d30254677432f86d231ea10bc2f92036033c1de87b72392394c10b862102da171c05642f98456347417c8fe306fd0be606783bd05f20fdc1c2805f04fe47747d7851b268a1bac3a886010712373c36482d321260a7412a921b05fe0cbc0d784c109e106be3338451035e07821c2cd1d06ff511463742f99a3a511486c8c6321b24712141d345068e1dd42a1423982820e120acc5d5084a0be2067c0cf00e217b40ac823902510566067807102b23ecc0b24269812a31c20acc0cf00e209a2067c0cf050605641604283a902033c0ac82c1019e43bc134c1590c4e06568168c62819f033c9f7412982524f8a067c0cf1fc6059668e80fd84323412067c0cf01fa23cc1154115994e025463240fd8cce371422a80cf02da0a0c814807d003a03f46b9868e81fb049428985110506250434991e91c5d033e11580fd1a3a1f646548cf108aa406c81490c5022a00e46618d191a3e06540678585070e34a207ec22b08aa0e6c07e82690432329c0b28c6d083e33046778d0d013a09b427e824f849e1eca163c785167d033e20d83db019d09a6685822b08aa03f41cd8caf18ea0dfc1348cf71992352483581d3013a10a427e87c50f62093e8a788dc82b3199c68e808d19b60e2c81a805f1fc609fc8bb8159225647747d7851b00620b1c093813f0b9617a4399824f1a320f6c1d78d2110763ef441a8f950312332c4a88cb0871712b468e43858a1242621c0c42925c50dfe01a80331cc5085e03082a308aa1edc80d9029237626fc12d821682d3058c81140fd9eda05a207cc16d01f9020e22a82a32376199c05687b700c2246c1ac834701f226fc783830505fa41b4041437ba68a0dda1bcc515034611ec01743778b8e1454361860086d308cc635435d8e3e1e4c3a8435b8f260d42154c6af12460aa2085c68b042a042c3a8435980c645d40f04355a96234121a7c0ad0cce1154030834f0a86246c783434fa4b61a2c37682150ea10d2e0d18349805e11ec0544347860226fc49140a38296041402484a5014629842d4904b046a49321a2c4fd199d0d0e66181331a3d0cde0998cc2865b09a4682432b8cd6219a194c4911ea90c7e87e84d721a90c6680d8e531e0a41b2189cc7718e2079c63c430da456210a143c66b050d0c2e33293a685ef0fcc87e42f5880e276a178c5b5172d0bb62e5880085c317ac409942e85bb11540308f55076e128c2ef8932859b12a49fa42cb827e42a2163c41b083234ba162c66304de06aa161d1dd1a490b060048c8c857b33cc2e98d34857713f48cd8d24857316d422a901b20520404937429f9422323a003c0072371093e228825d049e1d443079198853325c433b908714d50976228825c850f14340f0426381421caca11425d8a1a19bc0f041b580ba4eb20b4c1690369096e33390de84a35224682424f88a20854127417d84fe05f2127c4511f620782124c3e121b908fe13c81aa83bb01340ee42398d522e7a11bc5610ace1eb200bc01721e508d600b89828463005c46c422d802e426a06fc01701bd089e00b8b78815b005c0564223802e44e2110c0171f15087e00b85c28437005c8a84217802e4a0a10ac0170e41084e00b82628407005c7d541f9802e3dfa0f0c017082d00be00b802e83bf198c9da8a4f0355044627f92d709aa096c3f3811082ff0a8c22a817e83bb0a5c3328a6283b347a48f741b5802e02b4209828323d106ae20e8f8c835341d452794ac834b0a5c238419f990e023c66c4199828e029c8f8419785de4ac4453849b09e906561ed8f64831b120c296418989f215e4297417f84fa014a08ac0170cce)) (q (ReplayFast.packedGroup 6 0x1d0c07e402580b2007c0168475089a199c0b7802d003e0164012866702d64bbc0944059804a007c0cf8058804b00b400f866708ea1134012874b0e863c9c7b081230d95009600f85a902be00b47cb80251f5e0a0423a80b924890096016815f1f2e009417d8faf0502032a012c02d02be3ebc00f8f9704b60abc22686670b5200940fa856d03ee07a489480df1fae063c07d8119039a0d4478393bc804b007c0af8667004a1d2c34540258b5200b423a8f61225a004c01281eb041a0bac4d28997039905be8058f2682bf007c0af816b805a17d423a8f61201644b20afc02d0bea11d4226866720ae1d0c7938f612516048e43380232209034e62180d31889047601d803718c9046622692a681f7235c2b682571f0e087435a40e983ae354a072cc47188a1e045ff40e3a27a4684183401f805a01c400f40df80c2015c1a480ac81a71df462340b9836e02e2068c0e9005d032e226949d1b8903260e490cd039d02f61b780ee817700dc9bb40b99206371200fc01f02c9029e1c58c7a813f1ebc3b090e081070dbc1b586b0803f34742268667005a09f400f805901ca17d40538157008a027c05e80c903e607f44d382e3010644f41138119255e222439f871f066226cc18390af097206e4277409f805a016413e81d5005a007c0538157008a016413e809f01720e0c0db81bf227a42bc5488224817300b413e801f014e055c04f804501ca016494c82d70482048c7ba92af01a202e439f81931ba902e6249928a814f0164053837d0195029e05d802d01ca17d494c827d01be007c01680a701760ffc07285f500b24a64226847501960e2431680b90fc24f0425f81752376082c29040cb814e007c05d83ff005a03942fa80592532032c12380d30e22038a065c0cb0059029e05d802d01ca17d494c827d014e037e0fe8eff0d4902ee016804501ca016405d81f304fa11340fe8083013e0b8c89e802f2532037c1c4818b1ba9037e01680e500b202ec13e81fd05ad029e016805904fa075405340d79a460f8468c40a7803e016407280bb07fe00b42fa81912532113413e913703b6029c08e862d017207b40ff87e12782035c8dd83511fce4abc36380df21262bd454380fb162902e613e815f0172277410a8025040d057e69487eb16360b4459d86a7040104761ff86a503da07fc3f08935045a037c0e340a7805a016494c83890196029c3f040cb84fa1a9205dc02d04fa0754022809f019602ec2ec8f7481cb3e5c01640e39a522cec580859d0f1e2c92069c667119a168c1c494270fc1029e1c485b5284d02966238c430f0a2ffa04fc045003a00a404f87e1040e0b8c1838a9120a9007e226802d00b2007c05280a704fa0bec04188db03fa1a4a053c0e304fa1a4c8f488e9014e0b5a052c059089a00b423a80a5023a17d487880e5005a113402c811d014a018c0698123848e44f40fc40d3805a113402c80a501a609f416b82d1070606dc0df829d227a42bc183411d814a09f434991e90412029c072c2a102de45048dd40a78fc235cc07240a584fa005401480a5014e081c107928b048e1f84548816a81a70164016844d0cce09f423a80d30bea43c408e929102461cac19e89b3060e1f8499a401f889a00b413e8475014204f400f80d3054205bc2fa82632375038e13e85f503fa3bfc16b40d383b21a4a041c2a101c5016694c8b9e803f0284022827d0106034c06580bb09920f4400f80590fc2081a071d1bb06c60b3a041c0a100c60b9417190f122f247bc89e821b0d2500b668e80e30106017c0168221089a44b428281a302be087c12d41a399e2020c0d1802c835f010c8b741a3833e348c68281af07c2068a0d7c24f034734647f593e0833f017c896844d0442199c13f851b08f23c9c30c948a833704dc0be417f8e5e0d02016c02d19e1057e22686670c26522a016c02d01c7033c68d402d835e08ac01681af091a4f82016c02d035e038a08bc19b012e067a085c72b257a0d02071c4ad191900b6041805f022e00b402182ff034500b697a81af06aa045c97a808300be44b41bd844d0cce042c08b92f50106017c896837b00ae05fc8f4806b072e015c226808300be44b408b92f506f6439c10a851508ee0f5c303817f08e611f41ec838d0e8a0bbc8f4806b035e094c067834f271e038c016815f15062aec18a837682bf0de432b4117a5ea240c0d7808300be44b4479919f022e41f4166815f271e08cc6838ca71a1e33641cf918e859b020c02f912d1206045c47992f504a60b349e383910b722b045c381a719b50b3602f912d1206045c039907d2036401c184919f11e6144402b844d1cba199c3bd82cd0e1a1a2c84983a30f5e28241d043a3a036240c803877b0612045c226834b0c3243c437983a086ef2af45418ab90b1e2afa1a5c05706ed0bfe02b805f225a11347f1949f20360bfc1a54377a2e6132c1eb42cd80be44b416686670d121d141bb43a197062b1c5d0848917290e7e68383e11a210e5e87c949e871b017c7f1803f0347015c226901b12060d3c0d1822c870300fc0a1806c86ef43c430c867d0b910b3608b8902835f020c02f912d089a199c15a827f0d1a4dfc37582150ea206bc8958fc91fb200441bb8fc9006200447ec812700be199c0d7868d225a4dfc375873309ee1a54878813f0b7e0b34216808d19c50b3622683d307b2) (q (ReplayFast.packedGroup 6 0x336c04b8d14815f15fc03380b10ef6007c06d804300e241f4069891d04a602bc62e901f018e3412069c77b037603943ac81b701a606fc4db84d11ea9036e00f80d983c63452063c0c7170102be26c84e32661019e2bf80b10ef6007c057806703460364623875b01f5036697285b880cf02bc2bf80b1074e1dec00f81bd0eb606ec2dc8517063e126406c89470a6a14f46189315167e06a462f86d300ce4b0c5f18311016a0bcc43284ab05bd019e00f877b128e02c424c82b500ce07ac34482e901b5019e6078067034e36aa06cc0b10ef60c7c00f80d90eee4f6c0e340d981621dec2dc831f18c203dc1b880d904fe2e7c1308cdb0126075a06cc0b10932007c349868f01b23f643358b9f04c207bc8b783e508fa45c20dec0af0162007c07dd0d9133d03663bd81c0815f0ad42bf80b10ef6007c0ef875b015e17ac0d18c4703e6036429c87d501b7003c1d940d983e602c486c81f5070902be0ef875b0afe007c0dd85a903be1d6c00f877b0afe06ec0578947016206a462f819100b20c7c06d81bd038607149618b7d167e2a745f180d9070d036e3ad877b0352317c1d3801f0ce6303c18b80db18a603ec62d91cf1ee60b5207dc6d10b7618a42ed40db8ef606a43ad90d9056a007c2f9868917760b5c7b980db1ba22d5407d41a9921613ac16b868903d102be3bd801f015e4f6c2a8819f04fa0762057cc61032202c43bd831f01ee31741c181bd038607145be81a9153a03640578be3268e446c83482e681ef0e9c19884e709b213345f18a9d186230ec36d80f683771dec62393db128e06ea065c19f0662139c26c84cd17c62a7461880cb187507d605885eb0ef6007c02c947b07e6130c26c86550cba494c2f241f3816207b644f90b728f507a626c84e3076507663bd801f18ba1ddc0e3d01f17e103963bd80e483832edc0e381ea81cb03940ddc19f12e9068e1178947113d036e03381bb0382036c54e40b19a3a068c04b80b119b506e611787710e5207820d1cd05037200240d18c6e83af303c1648f2f18e506e60588182834702c43f741778126321a058c0b11a4105be14881d882bf10f4332829128064102058cd1d03be1dec00f857f016205bc0af901f0b5206e20b7c16f083202c40ef81a30ef6007c0af8777203e05dc6ce809503ae3f8c68d83db1a3e4a1465441d79ff20c4c42a856283730a445e4415f82de077c0d1875b0afe1064623815f0322346c1ed8c2309ca138c26b84cb07ee2a7462f8c311876189c18e83c10dfd057e21e8057089e057c0f98fd10c0e116c14683d90d3e240c1e888ad02b612a4441855e82df02c40d180750ef6007c0eb816f0eee407c0bb809500f631c4008829e82df075ca3481de8163077c0d1877b003e07a468c8419007a02c40dc816f28d106e605881df0afe1d6c0d1877b003e519c9ed8947203e07b416a86410b5225d20b7c777203e05dc6ce83210ac6215c3d481ec816302c468240db832206e40e18b7d181e0d344e240b19a3207a40ed81df0eb6068c0c8877b003e02c49ed8771128e407c0f682d51e5e19049a2865103ee1af460f8c210ff22fea058c1a303d2346401e841902de076c0ef875b00ea02c41608c6e816315fc6238419238e07d40fb85631846215c27284e309ae132c3e38a9d18be30c461d80690162036c3df41f787b6346a0fad265250e0d0c59f41d783be068c00f875b0ef634bc0eb839b14ea34ac80f8f2e83af13e4332857f087a1d6c0eb80b724520a3444088a91e5e1564806925e83e74a24303815e83d333c40f481df0afe1d6c0d1877b003e01c46368071087a09f47d98c7118f619941cc841907c202dc6df8c7709fe319c2a89357054e308a0f6c777128e407c0bb9487010107ae2a88bba83d334646788d0503be1d6c0d1877b003e09f47d981eb03d22eea0f5c037083e077c2bf875b03461dec00f8d2300ce0f842b18857106e0ebc2e58693128e311c59f8c23250e0fda0f4d3db203e0b4a0c6c13b20d63efc0c641e3812a31fa0ecc66503b23e9a0d1c22b1a3a0e140d18cf11a32348420c917700621dec00f827f0aa244ac0938fe323ba0ad40d181910afe05bc0f4875b188e2eec0e081c303722a7416b82d3181e2df4947821d05660c541a68be304aa078c62983750c9e20bc62f88c314ad07a62bf843104fe356c65c84f90231077e00f8d2683b322cc34e416f87c208dc0b741d7a4524cb20eacb8912562e8a0e6c01f033e039426c84e31ea9071e3be8bb8837f311c5b785571865029605286150f1e1e1c62f41bb96760b1c58041a984022cea0d1c071070905fe0bf833f00c607820cfc7770ee20bec35f87108333166c2584193880e522a0c6c4210319063e2828198831709bc0d4417584ce1462075c3ed01d502ee21280ba82df1064124416b84de077a0afc44f0695048e0dd89628233108443b40fd84ce11b207dc54b0a4d03ae916873881bf0e6439840cf87ce24ea065c30f0b1d02e607587d2813f08b40c7401f819e007c68d40598d821b143a8402d8b3a42f2012c7290d9611dc23984f080470d1c0778542803f00b400f802325ee11343338613124622ec2f68a0d08ea0d441ad86390f2a28fc04f824b042212f44fc4023803e199c01685ed24ce113430992f50552090c32c401f803e0094110900b003e00941108023005a11d47cb90570bea) (ReplayFast.packedGroup 6 0x4494008901b21de12642d483bb137e40fc208866f0cda15048b186eb06321d3a0a2c4a50a12051443440a381464d6a086c5932539038620e905901c2177c2f788a31ec221748df8fec81c341640a585df0bde3d8407040fba2de0f94174849908fa17cc88840cf87ce45cc3088617089e0184067910924a63f5423780570ffe4dd41c1824d0ce2085419c85a9032e0f32070c4a520b240cc2a340bf893245bc1f282e90b5211f42f185f3093208f48b8400f801e3412037c049249a419426283b680b74d3c0da871c805b10c40d3400f9a32016c0ab800902ae346c007802d28fd011e0498c7b07be4eba016d0ef0546472480d802d008e0c649b7404785461154040816d21de47249b9842f0736106c02380bf1a45011e22b801f1a4900b622b801f05124cf2007cd1b02ae115c0078261133d003e68d81570a2e003c63783431a4e2234217841b0cca0e6c66184fd08063ef488688570af20624296806f0e6611fc691947b01c242ec6928d29021a33c2007cd1b0736055c28b8c6f005a003c13880471a4e1404654923101f5011e0b6907720e603e2007c157005a0e6c20d84571a4e3494690915f001e1f1487e8047238e41ac6544157991a0dfc22b8183003e346c0ab916b011a336c7f18d251952330c19d8cf083070dfc646916b21b23f6469282651a4e0a5c0f78cf082af52540c140bf87be275a037c3df26c5016e68c805b017e346402d929900dd04ce8e18c6880df3464037805a8213145c91a899a80df01bca3f40f598f2024c672406f8ffe4994481815b070612349b9841b0a2e43940ab806f1a4a31bc6618ca904e22372037c5171e5e07cc79783e5021245cc0e784c303d5016e02d837f1a4e060c0998457003e145ca4a8fd904f603d202dc37f008643647ec806f04ca049c0c18695292a016c2198d210af24dcc20d81230b963494a5788a111463ef442e8b6283eb00d413c9167047d02fe1f280be83d3205c0f441f3889e015c030925307ae0f9c8e786a10b8e07820f5d47b1f9e0eca0bfc5f303d505ee1a0872d02fd016e02d817a836f0f94194417b87ca121c9ac908281c73fbc35d405b87ce112c24384b50b3a016c0db817b0562038a0f7d149149e198420d845728d507b6399873726d904360e9826f09f215e42198737288e1d6c44d88a11f8e213c7de91fb0aba04340c4402d8a1e1c74395802c83d744841ac40bfa2e6015c030804322d64cc403785c5017e240a0f4c4310af2156a033c4571a52019c69041b78896167424384b50022006c4dd8eee82671134309831b026503d602f83e510124cc407a86f1211206dc1f293311012017c841825d2169069e2bc890302b6428477b87e50952216c0d3925282a709fc8bb8073007e054a04dc03d0135067604e803b09fa04b40be9063212206747f941e3a34a1f1495540bf817e00ba0eccf9b20d505be3ad816e83af08cc1c941cd884649ac83141c782761cdc83586490f961004a1e41c58eb62cfa0e1d1a511361a020e0d22720f238ea068c3d1252e03420ccc1991b4506fe27f930c837b0e64210930c837700d413980688347068c54941b78b8e36920d4c3e52419029e68280a7000608aa00cc6610031029e0538d18834f0f6406a41a38f5e0d8c3d240a7814e34740d18165025d068e0d183230346069c0538d211a3a0a6c04b8cdb086223cc6ac841b1a86359c668839b07be0aec42b80d4831f4cac336844d0a12017c8298da51266063a0d3c1a3014e34746b783e526622024378805f004a0a6a0d1cd1d014e04be04a8c7c814f029c68e812f02cb3fac9ea412f814e347469093d5083a10c483e81271a3e15e427c81231a5216d42e58a4b235d048e404925b08fe0f642a6411f9932174c64440e982464f1a053c129014e03a207fd2531cde3672053cd1d1a4216d405380ff07e60254635827505161a1207fc0a704a602541978c6b04ea047a053c04901fe029c2f890d2814f029c82884992496172c20e8431012a31cc633839b2829029e2da841d0862029c1ec809518e631dc1cd93fe814f025463980a718ee0f7c2bc8c1481ff11bc6e2804907ca43948b980ff24a5048e03083e500920edc7aa85f9004903fe25c85b51e5e08a44f880ff0e1a26b419282a50bfd03fe3d780ff0f59047e1458b7e81eb1b0ca474025889e015c929917301ce130c26485bf004a03d208ac53b20f903ee3e2906a81ef0a340b540e5892a24cc6d1893881b73d142e98efc81a7048c60140cb87ca3cbc1748fcf22e5031e0f8812e816b025463c4025842a130c3d28727004a0782057c7550c0a17e41dd406781621dec00f8067015e251c06580c701a603646e2875b03ea47343a5853d0a72045459f90d5186202d41778be2818f02c4065801f0ef602bc4a38067018d032e03380af01ca036c3bd80b1015e03940698067014e1d6c00f8947063e094c5d180cb18be18c431b863b18b6314c61183e52525032e3ad877b019607a41de92932671036e05880d301b5039600f877b015e251c033857f016203940218fd920fa1a241dd880909ba02941c881b7098a06fa072c01f0afe06ec3ad806701b1034e08f86891fb102be05881ed015d031e2bf8c470eb61f6406c40af80ce15fc00f80af0eb606ec0b2877b016241f448e804300e2007c0e6825318ba407c6828355170102be033801f015e))))) (q (q (q (ReplayFast.packedGroup 6 0x12a02ec3db1952436c41c885901aa3482025c59d02f245549a7805d00960aac1b6856f217a12a427b83c3017f4434421407d804e346a008c07d0022040a02dc16d00b5001622b8cdb02522e7c00282da804f009c22b81de804f009c046d3d5008d009e0238457003e009c04d808d029a44c45078015047234842198419073233c40df8cc2816f4c3467840279a3e02dc0238433013610641cc808f00e202fc64b8027191102fe15a8457003e113c02b890302b6483483d83d907ae12a469081e901a902de02382b5016e045c0238457003e112c02b84b507ae0ad483d40b7891a02ce4238046816304ac661409b8432011a046c05f0896140c0f08669050e05342cb9127011a21c2036c5d702f9019e0f388732165011e0368067008e3412036d47f00cf3414007806d0136019c8d980b70eae14240a0912708ae0e9c0584067813601b4682800f00ce0534854881b1986348416182c119e232a427f843101c1019e04d806d1a0a003c22b80b718de0e141d380b301ae479403340b388ae007c6938d2119860e6420c86651ada215441a87c5006e49fc400847f0b9602cc0349457017e16bc03340b384ca52142b18d28813701b468280eb23ba0b0c0a680a3058222d44c58d2719e21ccc0c5406d9a0a003c20c8399016603b41608d251a3e10d403685011a4215e404d8cc3059633c42eb91a51136244a04dc2c10732059c0628ca9007e4254a4b814904ca33c42eb8663234a214c44d87ed106a1f9c34191a7013614a48a6406d9a3e02cc6928d0501da003c06f8cc3059604fc8e8817119e2091465488290bae0cd400a906300da20f4132880517b1037e68280ed058210d468f80b31a4a003c20c83a7073213f433191a510e603dc65481310906037c29881ed01ad03de68280ed058210d468f84fd001e10641cc80b31a4a198c4298807234a20d444d9095292e099467881ab20ea4c146918d2725ee346a07ac663234a4c7a076c0b31a0a003c05bc95518dd02ce682800f016e44ac7f1813f01660b046908d1f198632a42bc80c48167341405b91770022003c895813f1fc6115c00f91551a4e347c66180b31952199406f83d907b6226468d40b781da003c22b8d05016e0f6c1c292651a3503b60078d0501d6347c05b845701da0e12058c0b11ba903b69b983db07b2115c00f83991a4e348468d84330af24a943329229110103ae22b80eb1a0902de68f80ed1a42115c00f8d270732199405b40ed88ae03ae936838481c3059c37340cf80be114c14381810e3a457404040cb8e9252142d3868f26fe15042e0832a817f052c904904b2191028e0a6898b29461bb4281805f08a2084c0cc82308127015c2278903069e03b417c822c801f003c682408d897645fa044c17f01a1004e08680ea801f34640078d1f00263fac023c08919b5004e00780131a3e115c046801f0146336c05f806108aa032c067839b085e024c8928c7d18f6012c20e83df0cc6038463280f701ea011c2c090c110aa1a1c6df8c67108231ac27b83c320a64424254815481ef007c0a840e188ae007c0518cdb019e024c63e80bf0cc610741cd80cb028a319c0a880f5008e4d8442a40cf81460b6c66d40cb817e449400883f305b902fe52180a388ae007c0ab837e811b004c22b837f011a336c2c5899e811b349c0078013011a347c1bf93711a3631bc06580a3019e07949368d2120a2107c05f8665083e0e6c07083df0c124a548e380dc81c333f4667826d0dd102fe3329313017d033e051841f073649b46b08d67196e19941ef8609252a41444b68cd102220372065cd2524da0b8403340bf8736328465a8cbb09fe0f7c54d408d9a3e0dfc20e926d011a31fc6a28d630cc609c482880bf014632e205fccd306ce0372046cd1f06fe49b4330808d014602fc07080cb20a20e6c0518661083a033c2e685cb04e2515c33f89c1113632849fe8cb28197414433080ca81c3198420e8c7918f612642d4905118ce4ff444d82c50bce31aa05fc41d18e635041388cad017e33d42e685cb208619fc4b6889b26f2097c44b40bf883a05ac0fa828d112e25b2046cd1f06fe49b49b88d1b18de02fc828808d07364d94067c661083a09c467d8cbf0dd23292046c661011902fe82880be8197330c690841d27fa226c11f8d22817f330c13c86610736107469093fd0dd2226ca5785cb20b232a2046c9d107b20382009c013001e06bc68f4089811a0b02009c01325320dfa009c00f0112471400980bf0196018422780fa819705dc07b40bf817e004e07b904d019e290c065844f07ca45bc17485cb093211f4009904d127a08d4093947d08ae470c8218ca2819f0f941da905128ae033c0658c83193a326464d8f571911033e0678c8c81ef318c030844f01ee03ec63e40f788ae19cc09980cf18f60ff479780f718d5043e04e8167021e221c90e408998ee107c0448d5921ca32c40bd8c950126240c671815b02f205b46aa8ccb1eee09b438c8cf8811331dc20f845721ca32c40448c952386338c24692651aaa240c2348cca82f7022463b410d828e0a5422584b50b264c1c8f5918522fd03ae02f844b096a140c3dd810d01d607844b4836f13f20614182839c82a30a8c22a80610b26140c747825d146e19b40c1818902a206049c088bd02f5062624c916920b2450c8b1418389320b64a41893c82af) (ReplayFast.packedGroup 6 0x59423285990302111c2328f9907b222d40bb8cad1a7a34fc8c7806282ef3e641ec88b5088e05dc65287bd00de32d20bbc181088e11947cc83d9116a017c0bb80638b6616c40318ce282ef064401d843b088e119421183990f7a16c4a1a8177075e20d441d88411f7a489c303812303c2197c3dc8183090613e409b8b5f1ac9060e0378d5682cb31cc632816518f24ecc63b81830b4231a20c1c5990306210499481370906436c0e0883b19023ef45af41838b3220d499490da82cb060463b866302c906062238f9e82ff198c138864880f301e4002417799ae33e46818137090605da0bec08b19b905ee0458ca282f331b40458c688137022c04d4177a0c605d643c8b5e818f022c0634173810a33720b8c085194505ae074833282cb10841cc886b106a21cc83190b30ba231a4a158c7a82bf1b1438f91a88143007c223866702be02820a5c14b1a19057e02c91a9154a0d4209fcd33057a08cc09f41578e6e0fe20aac08718f904fe13a81d311564c048c9406399d2328c66b8ced0cc600ec2eb826f0e6e4fb200bc063027e005a0a8c7370cf50526031850903c1050e045814881e7199c00f844700be03cc0f0410b8116329a079c5370221028600f84470cce4ab4141868a8107199c00f8063088e078428982230142050c0859391010603ca06dd43501b5052e0438c76815f0854057412f8e6e04ba0a4c08518d9051640d809e808b111402240c19f22030209fc5110a264a2c8f441338bae51ca097c59f1a51015666f805519cd03264c780c882570134a06409380c2024a057c049015d04a61ee82b680b70f7402d41238822064a08bc2fd26f904562fe801e822350b400f410d9f32007a082c04d195903de07b8ca282070af461e40fd809a03ee21090ac81ef09b40ec911281db021c68940eb810e3362074c0d100fe02d2073c447003d039621c817481c317442118971106e50dc1d5873324ad037e0458c6c81b3110413781a481af0454998409596c20252002c0051a3903560028df081a300146a740cd800a3b7a063c0051e3103160028f5a816f00146a540b5800a34b2059c005195d02a60028d50814f001466440a5800a34ea04fc0051a91026e0028ce0812f00146854095800a33da047c44b0a060782046c2d701c60b4a044d127080e36ba03eca0f008233fa03dc00518e901be2e884231f7220f4451891280b71744211884480ab10e466b81a5190d010e27c819a805f202c694402d89060672012c67b28120ec200ec303256d003e5b78e1b188d00160028d19000a003c04a8c6f000a003c0b28d1f003a15e40598d21003a1614002800f012e336c0bc8055005d0076002800f02ca347c0128005001e025c66d907d027e02cc021802d0736115c00e88c5024e10749b981230b9646ba021c005001e059468f8025000a003c04b8cdb005e05e40168457003a19cc4628fd904ca010c15a841d0646348c1ef845b10ae0a6402ac2b91a5100be002800f012e336c8aa805508a64d3c0bc801d0ce63f6415a828505560db42ce85710ade142c037402d9a360096059807b18de015c227890300c2010c7ec8025005a00bc0c78feb018e016a017c0571fb241f4093802d120601840468fe311e605cc0748d1f00864dcc03e8123036e00ba03ec4311a4101ee002800f012e123466d405ba0a6113c03080e524b50096002800f056a0074339845700b60092037c50d00dd01763319084805f02a40f8802e804b113c02b805f00864bb41f28f55076e4394053925322e6039c24f84c3004a3f3c7e680d10372367417e88f31126029202dca1b005b0074002800f0ce6011a00ecd25005a00140078457003e4dc402e809719b60074038807b00b601f468f8d27083641f409f8005001e33c41cd8175068a4c3203ec05d003a01c4002800f00b600b422b801f26e234dc67981751a6501ee002800f003a059468c405b803a1f6403d401d800a003c04a8c7100fa00740f28c76803b0014007805d012a01f40168457003e007404b8cdb07364dc420d805b011231ec304940481130014007809505ee31c203ec005001e017404a8457005a007c00e937118d601f40ba8c7a80fb0014007809500fa4b94638407d800a003c02e809518d600b422b801f003a025c66d839b26e231dc20d930d00b7001400782b508ae371404a801f09f213f405a805b18cd01760168d1a808b143c0f0402d81660014007805d008a34d40168feb273100b60228005001e4e64022807d1ac201746ac8fe311e632dc0168cd080fb00140078045091a4e62022c05d00f6115c00f80431e76011203dc0051a310176002800f025e017422b801f000a003c15a81a880bb0014134800e809713e40af4047856a1772022c3e524a612cc8728057089e018404483b680531cdc0e140278b52052c7fb849d020a4d6c022894b019a07246bc802906c2027a002c047011e001422b8047056a000c646400588ae007c0028d26803b036415a8046800b012c02e80052322011c00a80970472336a002c04b00ba14240138457000a011c0a082b5224e37140b6921926f2007403d83650b52399a02ec047011e323404d80710096011c013809719b6346c02e8457003e4dc420c83991456348427f80b680bb03f465f404b811a011c0478c8d01363f8c023807d08320f6c68f805d056a115c00f802726e2)) (q (ReplayFast.packedGroup 6 0x34199408fa10622649dc808e805f00bc69040b78c464ce2006c0b7001905060148d26801b003468c40b7882a0012053c42b04e2028a019c029285635a2006c075077201fc006814301a10036002807502ba40b40a885b30d6e003423f927f106a210494d8d1a801b003409385b308ca029c8258d1e801b16cc23286b70b42029c0ae84250066003423f80b70f8a20d4034880104ca51b205bc075205a05447ca8841253634fc5578d3c801b16cc35b85a1014e01d40ae902d02a20e9c006927f017620d41328f9510824a6c69f8d3d222e16346638d470aa205040e240a780ea05748168151090604ec77690db04ca20d441d88411f7a4a6c05385a10b661adc12c83691a7d029e03a815d205a054486d883510824a6c22084250732029488784fd09f2029c7c080b682bb0f6490a800482af50ac0024155a64e0f74186412b82564cea0a8c3a7001a349a0a1c5b30d6e40740a840c1806a09e42e980c100d103be7d38f9b037503a624c94a28147198c8d6409da0fa0032014c005001a007e1f78f98801b003404e931b003e00a204ec14319b501e61ee8d66801b03a400f809d014603a403c800d010603ba074c0e907720032077c08501d503a607794a701d200320a8c07f28aa0f6490a8f4e8287021400640ef80f200340b9945502ae0f74a0e407980f23064014c00d00ca01d46e2800d01d20ccc006c00d294e0012006c00d19ba022c0068d07001a00a4077800b18e103be05a800d801a11440779471003d0286333905702be0282077c0ef1a0a04fe0458cda81df03bc014800b000903be00680ef027e01ec2cc8c7d18d231ec2e888d318ee31f464085890e6e30f462286eb0e9904fe00693b300f5042e61e81ad152903be0068eb700f5020e00f81110b4a020a050d28b1f2d020e00f8ecf22b6028203ccc19003d018e1cc842120e1003600680630052206c03a80830cce007c223805f03c2171c7678667003e111c0f08123021a0fd41f48078810700fc1c082810105037e1298075030e03bc128815d012f0d545a34063801a31a404b80df003e111c09f400d873200a4031800518de002c0858ce919ca33646718423087e13e48cf81690019042e014800b03050036331826b051e003483f87d113d5018e0c0806281df01d40c38ccd198233540b4858306e62d6a03eccc707ba333a031c029103601ea014c029013a00a400f8447259201f4014801f01de0434767915b07ea3374050806281df025c014407d80fa00a404ec09d003d01f601480ef005201f404b801f088e328c085813f9d9e456c3de80a080fb01f401480ef803e028e2d9811080fb00a400f807d013b1664088407d8052007c03e80a3013a49e40ab40a380fa00a400f83bd012e0214043810d1d9e0fd40508cd880fb00a400f807d012e027608683d907d234fc66f918f1a79025e00f85a5022101f6014801f088e199c1de810d02223b3c1fa85a5014205e402f81e10046048c345805900f346a4310830101dd011621181750759010e13b81c68053010c01480451a61018e0458d06808b03c405a402980f2010c6958cab1a6a011468380631a5e13e4213843b073602d476780291a71018e0218cab00f234ac0228063155231c2031c043016a306465580791a5601146838d35011633740a68a0f16c200c409f8cf2808b10ec1cd8d35008a34bc21384f900c631c401980a280c734d421380b5116a3e641fa8ecf1a66198c8d28d39057a226c0a84045830202d2021c04500c6010a039c08b19d1018e07880d0808701146b080431a2605540228d610086344c03c8d4301a2111c65b80631ab2022c67485b311aa50ac6b78d671b620bc486d8127107a2d8403987f319fe48fc132816080c70344689804d00760e642d28c191ace4884668809d011633a403e90970466175413287b4808701e40228d4301a2010c63e9067010a4dec6b3404381a2111c65b88b51f321ef467f83d908ca359c7cf85770baa35640218062808b0114043804500f2059404b8143008a4ecc0b58ca720ce3adc65a416b810a05ac6868eb71a220f741388eec82d7419c03f8eb719cd025e04b804482870114043804500f2025c0a181659a1201fc0abc08519bd050e682807f28aa0f640b8807f0876111c01b84230732475c0428ce519c613e4051c13b03c5025e0b58096808b108c03c800502ca050c0ab8045195a342475b8d410ba2028c69e93d120c5028e051808b19bd01160ab800502ca01146538eb7030901160ab80050286017c0b2803b02ee011422385991d6e36c4469803b0cc609ac4638d571ad6280486d40459a1a3adc68883dd0ba2234c86d8d17107a1cdc45181cd07f6197c33a8045026233020bbc157028605940028d050312111c2ca8c191b6205da0c4c1650307022c6824157800a05942238079030632b46848d3f0076062469e84830116337c2d988d508c2351c1ec81568313111c60c8d410116337c6cf83d90c15060e0028165088e060c653810b194616cca158db10c1632d20c2ccb507ba182a0c1c00502ca060c21d8447030a022c60c81890076108c1cc8663118e357c4258d5683130f746d885b319cd06166878d0d030a529c66c41858a92463a0c1c181000905de463828f19ce41840a68b6119f9050e0b2800500f204746398c6d028631a4a1588c718f50596002844700f2) (q (ReplayFast.packedGroup 6 0x137c23340998efe3eea046c0c9039101b6036804d000a01d401c81db02821a5469280bf1a0a01ce2d28ea710364b8413f912b08ca032c12c90c7011a1d2c29f862d129e180427786c901324982036c06d028200e40e9804d000a16947d3826710061fc47d28ea719cd01b605f804d000a4b8466e806d028200e4026800503b602fc9708d2523ba4c6c072406d817e013400292e100da50ac699406d809a00142d280bf25c23a9c76b4051809a349405f80f30139013600a8d1e808300540a5403999e200e4026800d01aa01047e4803919e2013402880cd001a035413d80c680a300e4678800d009a035400a8a7f018901360389034807333c401c8071007222d400a8d591a2629fc0394039801a31f400a800d007231da022d27918e500e6006873b18e203b493c8c730072477c01582048073003403a802900720ab493c8c7301da31b4149873b18e21694640802b18f63adc07b8c79128e059201cc0ed0b4a1cec006827d24f204846388c7318f600ae30483dd03b9006e1f4801a802b005405f805101d50056002802b002a2a2c6904015802a00140a08039008a01342cc86b71a6a10846a194531acd013601c802b002a3582022c0390056005400283f5249e358201cc00500720fd4002924f0056348201cc02b1a42034c05f800501d6002c2cc86b7007232ac00280bf01d6002c082814101f632b201cc005249e0f642cc86b701a601b40a08441009a04dc01c8d190a3a120c42180450d66351a069c06d005602fc00280eb116a002c0a080d3249e0f646998005017e03ac0058141007a3ee406d883d1d32228c09940db809a04dc24180451ad5034e33080db1d263da47a28737039901b60158015017e001407588b5009a01d42d884971e120e5406d8055987a06840d8810b01a62dda015c04d02c600140a0844100560fbc9348055028634a202ac0151a4900ae0268163002a001405f80eb00160504220802b09f232dc65584270cc2175c1cc803d10921ee4440883500aa0ebca3c8cba805701342be84f9002a02fc00280eb116a04dc01585b124d23c241ec8395042e040c699402b8056013409b857d09f200546b7806d1a7103f67a48f4b01b23ce2015c04d026e058c27c80150282110402a888110ea42cc2708d34802b001405f80eb00160504220802921b203c413f912b024e456c015801504b21a3c34985770b6208bc94980fd09f2043c08c8d2b1a664ce469c410f995a32d499c8cba802b00ac00280bf01d600a402681910a2e01d400a40fd8056001405f80eb22b603c486c81411abe34c407e8d3e803b357c3048d3e802b45dc00a827f01e222d4046934902a60074168933d064e3fbc182810e803b03c400e82b306be043e44e838f024a16c44b5402b800a02fc0759177002a09fc0788029009a064428b807507ea1ef478484672862134c99785770e66053c0aa84f901d602fc002912b024e43640058141009a05ac0158d39021e32aa015c399005505ae6628067194105564ee8725024a24c444982d305ae0874965414f800a03c469040eb83060132071c8710ad6143439381e0809b336c0b580bf000a4c6c2d980290a2e01d40aa843f09f2013403880e31a4e0f3c0728665029e03ac684414f88420e64332930d01d633d2072cd071a560394679404d8052349c0aa80052636346c6928609009a13e421f8005084e19840a783cb07b222a434c875b284234a20aac0bf000a4c6c7f1808f005234fc6598d63009a055420a8d3082d7336c9c6800481c750ac03885b321b209fc23290c704b21bac9a287511b9e038c45741658eb62f4a0b0c39907363b520a1c143109e01520afc029001a31fc6398c6d18f631c4220866100b60a4c98541519e1231ea0a1c873113651cc412881c8257003463c412187ea117c2f690c681ef0fd42f6948708bd03b6006802918fd03ae1cd84410842468c35940bf801a31ba055c00d1901023e2d08004810b31c4006c00501e20032032c3f524e9015627c931c801b00140428055001a456c66f4055801a4c6c68d4027804e49e466f400d80ca003489f8d18801b019400680551955021e1f7932080cb050403a8065205a04ac83380ec80cb02ac047814100ea0194698808519ba009c90a942b1a5e0f64699842909f202fc94d4065a826021c032807501d650ac3f540eb809a050435c932707ba210c41b88010b9634142d98465218e09f467840ab811e01340a0800d1956021c6538085194616cc90a942b08ca0f6465a84090d724a6c652884304fa20dc176868c811f003489f805587de48540b8401b9132006c047400d8286456c0428143001a01d466f802919d603ac0558ce90242335c13c805502a2337407b945482a31984215839b1d6e33940a88ce3090a41aa02acce919ae09e402a4121810a00340558ce90286048466e83ef2952285467185cb0276410a090c00d010a00a467580ab19d2337c075814328aa419c67380f787b2119c9348eb70b4a33b4672943b19c502ae042800d19be03ac0148ceb009a050c055807501ee335c39d827d270e057c66e8ce7108605541ee883702422004a368f9e81ef050c006802919d60134055816119ba1ae467383f501ed05860a1800d005233ac05583ef01ef119c2d280f719c5057e39d938719ba4c9c67340eb801a03aa0aec3ef24e905462d283ce8287) (ReplayFast.packedGroup 6 0x16c44ee40658052044402f844903c201942cc851480cb00a408a8d05021a0f64224805f03c201c410188f3233e3484032868b128201cc0368e6b1ce2397c7718e7480e73b2475d8ecd1dc63b42036cd1f231e3462032c203203604348ad83f500b33b3c02c86210245012e21083990095015633385bc80a3111c3de8082800f041c003400b8016047a026c00b032901060058c9a8077002c6454039801638d2019c00b190900c60058c908057002c64a402980163232013c00b191100960058c628037002c64740198016325a00ac00b1905004e0058c98801f002c64f400d887a05ba005c015001a004c00783f50016493c6aa400f8032003c00a8029001a004c6ad8d57005634f4045808c8033004c006800b002a34bc5458d54802701dc006c00d24f20062006c01900360034009800f056a00e493a83f502bd006601c800d0032004c00782b50ce607ea00dc01300490036009800b001a31e4009800d02ba01ea00cc00d18e2004e009801b0032009c07480b4804f00c400cc0130036003c97085a102f9004e0a08027001e00e400d80290032168451980751946004c01d8cdf0252019467340198282006c007803900620534a51847f003100c604d800e804f022c007c00f0037002c690400f801e006c02f8039005219cc2c98503000a111424b927503c2009c262803122a5009e07181e08037006c81a4025801604aa00dc00b001a31e40078025007200a40068eb700363924013804118f60f740194041801e05740424033a0be03844214031842a517a013c00d0052003c00d8c72804b002c690802901524ecc007c00f002a003463b400f802a003c04388b51a19003e0058039002a355404f85991d4e2a2c92780891aad002e0058015013e003c40d80268017009c007881b004e003c0058025002a3432013c015001a31dc0079035227e10fc01c8029001a4dac2d28c7118fe319c1cc84230cc213fc424884324f231cc3598ea718f50096007800d004a44fc03d913f002a0512012c2b5001e10fc2a580390052003403a8025006201049b58c7118fe319c1cc84230cc20a4c0b384ff1092022c3e89243004d00c681a8025804a003c7f180150116338a012c81b001f003c0268025012a0012012c00f000a0134970802500a200cc507909714fe4c6c784803104ca00e40148cc519a601f428f403380a232f4045805100663302028c00f000a01349708033004a01b421f8039005213fc02880551a2a341c66c86610732218a02ac43f001e0014026802509fe04fc028d2e1212e29fc78482651a32050401c8399084650d48d54033800a013401285ab001e119c1ec88b90886101c45a806d087e00e4014867325c23a9c0198051197a058405c8cdd084600ec1d7883526be19847694051829a519426f8fba8067003c002804d25c200e433988b5004a16ac75383950a9600cc3ee807500a900ce0078005009a4b8401c8673116a00942d58ea7072a152c03a943500a900960268005001e152c01c867300ea00cc02883a700e622d404a818702d200942d28ea7286a0e545b681b1035a2d744a78a88812b169491040258072198c0198cbd02d20014007804d00e622d40368051007600e42118399087e3c349af8cf1024e226c41a85a50bae0092039c1830066336a028c051012a00cc0268005001e152c0148075116a169497092211d4e3c0c75e8f01030e01ca04ac04d000a43ec04a4051809a001400792e10066014204ac033009a0014007854b00ea169497092792442061c04b809500e6337204bc0291a6d025601c867301f901ce0b1802900e501460be800f000a01349708d06806701340078005212e0994507803114fe3fac0198d190b5a4ca401c8f5d012900ce98d8a7f1fd600e40148d371a0235140288032812b50ac04a402180423f6c8c04095807200a46b4851f1a65023698d8ce281130f640378d2e810f005467c40198032025203bc015013d003e81a8015001a31dc00790fb00da03b493c9269007200341ec83ef18f631cc638929b084600ec2e890b0801f00a40068c7f0b4a003c75380ab0eb600e4330843f001a31ec634927918e6182434c805b010e31c2007c00d1902058c2d2854b00521d6c2c1800e80e7160c2a583c927b6251c0cf8b5b105a1e2c5b8406d801a319403b806d116a329a036cca5011a02cc03692e100e6022203bc0b3011a05ec0c88a7f212e32941328076811b0054658406d80da169475392790072108c0828cad215a32d2036c0390052169493c8ea700da3a02039c5a5007200a40398e7e81134b847304077805232e403b843f0072198497085a5194632ac0a68399084647e400c4077801a3192039cea724f239f406c8e7880db3a5c028c3dd00dd00e602680050b4a01440368191009a349400280bf0072076c03a80730072076c00280bf1a4a0134028808900da06441c8807681133a9c9708749092e49a42328407290e276c9a284dd034501de05f804d0112051c692806d0322001403a808d04a201dc96f8186811b1d249348465099e0bd203bc0051d4e00e40ed825300ea0144156806d011a01dc04b408d96a206845de4089800a02fc692804d244244ac03681910072076c75380890e920e449d980de81130014026846727161192036c04d1a4a02fc00280750b4a01b48ee85a1029a4884044808d0132)))) (q (q (ReplayFast.packedGroup 6 0xcb42128007017601a42aa87cd1146009c03c8d42804f17443318d6b210a355a011c085088e4a8c68c847f26a2008c000832d068602ea011c47f0002127419694570175007e00080070122344a00ed34118f500060038d25000600f4014802f000a000494c8f2f1a3e0a3400e8c7918fe007c1f18d18803f10f427c8427073247dc3038352803b00bc014800500024a6468f8427004e00f400e8d691abe10f427c83e31a32020c1cc807f03c604e466d401d805200bc002800104e24a6468f803d07c6346403f8a530ba2336c1ec813908ce044c2d88d63104e35c2000c02f1a3e009c6918001000a00a4042801d0272336c0118d26803b09c400e80891a31007600e800514a61b742e883d9104e49a46a3401d8002009c002803d000631e469f8d5f1ac61b7400f8d188003009c014802f000a112408b803d00061a5468f8623000231e469f8d5f003a1b7468c802d1aca44fc0bf8cb2805b00bc002803d004e357c0018c791a3e109c0148449000e465c2db8cdb0272030467d802d025e3162016c061015d0006044802f1a3e009c0028d190002294ca1d83d924d217da000cd19087a19840138029000a11240018c7b18e618241ee805b00021a6c0378265051a014c6354027800a3c240178005005200f40038003004e31e46408c770e6e00b463f875b1d4e01943a98c60805b000c017802718ee320439b803d18f213e4002802916a634641cc87c125321c5c6398265086e03d42e585d70d5231aa013c00500522d4c68c806b14a5008e22482a301024a64030808f21de235405e80770d61001e042805919b6001c011827d008d008e02c8cdb009a000c6358047009a009c0028449022e3eb48cb8023009e3402003c005009a001c01384490046340401691971f5a045c027c5990f7a16c41f48cfb0aca33f468180b719e900b6003804d00b2336c001804718d5001e04280070115005e68280031d3d001e0028087005e005c68f803d005a3464210839900b2336c002800307b20fa4028873300aa1994027857d00ce51bc4458127027211fc0128c650892045c9c48006809f1ccc02c8cdb000a0fa41fa83d9007a005c68f804d003234fc00e80610892465c08b82150aee16c427284d700a6188c15f828d185a298c54c8a270902013c4068bde80ab108402c8cdb000631fc6b18d45027200dc2be84f900be2344439865f25d1014600283e907b200bc00b8d1f007a00b468c842100061a4c34785cb0cbe014463f8d631a8a2a3c40040518d2617d4347937f005e00f40168d191a3e014402c8cdb000a000c0128c79232e448403384d7099644046324051800a1a3c32f86930b964cbc1f483f507b200bc01e802d1a32347c400883d106a22140f380191a7e00740298439207900b639d8004802f016466d800501ce008c89b8f9720ae01540158d190b96005c661802d002a01444268a9701410146028800481173414036805981160012025c003009631fa026c005009a4d0402c404d80b2189c001804c810b000c6374059800631bc0148005010a00bc68f8429006a3eb40468cdb02720fbc68c826d00d201640f387c4811b223c0024085800a021466d808b911e00a2042c029000a00bc0118fad1a3e35a41ec813904da05641f78d188047045401140599f5a0f640ac80f11abd008e0428029015a0184073866722b6044480d8ecf0b32169401180590d1502161fa8003010a3eb40124085808e50ac66d404781223412004d49319b5000e0148009000600be0238004801b49ec0024003801a000c6788d1f1a4a00a400292f116c2049c01e8663084e11246908d1b25d221cc467802e807b03c40024003807a000c00680d1008f49ec01440038052011c01e800d056a021468c93110005021606b921f0009011e0238d1908460f649e9403d810a00f40028fad005500f6042800d1ab200141f783f51a32355c01e842303ad0216002800d010a022468c8421010e0f641fa8f931acd022600283ef010f3eb401440858052109c00280471a3201ac9e94047801a076c0234083806e346203ec00f00321d6c01c40778812045c81482a30cde19b43ba86210d5901d602b8a0480e711246cf407184ee1f1c4b892a9245e049c8ec406d8122336a035c44903a10196224856480bf10a4979401b803600ec89f827720d6005201fc44917ee02049f881ca801b00a400281b30052017c006866b000a112410a868b001a00a4002844900e21ef49a2400d800a00a493d8005007e003468f80651a4634140388d1919e22d6477140658052033c2d08152801b00a40068d211a3e0194004c0091a09019633384f900e2349c21e8cf1037a346201fc005001a10243de400d800a00a402f844900e2078403286c30d921f8c2888d2100ea0034682919708c60f6403b807d0c023ebc345835706ba1e844bc91a900e6024c129803f00d61a44036812d1ca101f69a0802880ef00a4224805f03c20194288807508c6465c03883f504a60d5403b400d80be00a422481e100ca144403a8d0500be00a422481e10fc601c48cb84630b623bd469086c90d860d5c694868b001a180479a8643024501d602f8029089207843bf815280cb00a422487bd00521124232802900e2017c22481e100ca01d41aa8253286201de3bf85990b62138c3b8839103aa34a203ac029089209fc232868d0d1e) (ReplayFast.packedGroup 5 0x198401093fd0e66009a009c01b0046007c13b803b1a321094041800b004a0e6c007803d07ba00bc00c8039002610dc33085a5093a005437480330a1201c44548f0900fa0c2a017c3d90036002c0178022803f006c01d8d19084a001c041847f008200c41d683d925fe007c66d4031800e002c24e8cb70082006c01d8d19084a20fc3e7802d006100ee24c800a8063006c00580dd22164fdc66d402f80e601b2012c01b004601b401280a500624d4c0054025800a002c22180251b5e336a013d3230065009600d801d8122008a00dc00b000601ec02280030016127424c8d19023a01ec012800f18fe001c63e802302520072005c003000a006c68c800b004e44fc63240278006002c0078c7f08fe347c0038c7d004e336c01e8c790afa13e42138005004a006c68c81370a5a21ec4398885109e0fbc0178c730736457a017c43d06a603fc303828d206d009e001800b000a009400d94931a31002e68f800b0272336c002801b1a32524c250802e8017008c036800500363464003800b29260102005c027000a006c68c80230cc209dca4984a107de00544e085cb142a50ac0054027801e001400d8d19004600e4004c0910011006e0078d27001e347c0028001000e000c00d8c7d0082009c0238003000e006c63e802d000e006c002800318fa008c23f80bb01220f6490a8cda804f001c00d8d1f196e1994001800718fa00f46b0842107324b6c3e2802d20d5006e0018c6f004e008c330847f1a3e001401e803704ee006c05d89ed07b21cdc6b280912842336a013c00f1a3e001401e8001000600ec0138c790032011e09c83370056336a01dc127001e347c0028001000600bc01f8c65026e04c466d803b18cd00fe68f802f024e00140008337021200ee0b685b3007d00be001802502760052013c029000a10f40078d1f09f2008c33084210732000c013804b04d6028c64085d102a100ae22480f9240a05b49aa4027800a347c210839908fe00dc09c92db19b620d49a883ac80470004682401b89f210f4330842b073200dc03193eb287e1f3c41a80690cf20ec2007c0051d9e021423f8001000e111c01180410076003c13b801b0056126460c849d0936123c68c8013002a368c2e8814912da155200dc0070082000401d8277007a0064048881d0e6a336c43e87cf00361744a1580128047111c01192dd1a31008e042802d0046336c23f803d0002109401b802707b24c440178d0f1a1a04e49c19366805f0214011806c805b00041964027800202ec09c813501620244686936b194d008e223808508fe000481492a30b66406ca158d190106040401193f7240a05b402b81c9024e)) (q (ReplayFast.packedGroup 4 0x35846ac8cb709f23bb40c683d90aee119a00bc019002e003400d401982ae006200bc085003e00b483587cb1f7a3bb41ec87c50276120c00c84250732001433180172842008496d880b25d2351c9468d70804300f40008d0f0086359200bc01f010a00b483587cb1f7a336c85980168033007c0428425001a00b401e801919b6442c3e687cb11463ef40108d572166357a010c00d010a00b400080268033001400f8085006e1094006802d0002198c01080690f9a1f143e488a31f2a20e400c802300ae240c902815b004a009e2e8916110423432012cd572142333a00cc085084a003401e933b0032355a011c0011a1245846a04021803e021401b800d0002000c09d896d0476355c0b688c7120634f200fc085006e00340168005000232c46538663003e32d44638fc5195a229402b87cf01224aac66d9205066d007e0008ca7010a055c0364017807a000400b401b8002000c08d4019a5d2357a004c0070002002200ac02d000a347c34a800b007a19842808d21087a005483494070b96346c1cd9490802b00b4002800b007e32a4009c9c10b964962007c421073200f43e293eb1a4100260048d128017001400d800b0046024466d93530016008c00d803b1a3211fc00f82770026024466d85ad24fe20d42128083004a003c01e80190072) (q (ReplayFast.packedGroup 3 0x260068d1e8007003400280010006005c68c80092926046a004c085001210ac00b8d19001a00f40008019007e002c6538cb3197213e400d80ef1949002e00480190cc60034042803f000a005c68c802d0016004a00cc009010a00b400c801f20d61f34451805c803f0214004842b002e3464002803d0002329c65984f9003632941f8803503ae32d200cc0171a32001400c80c31975006e01e8cb3000a002c024924b0fd2172c656839b086e029a00cc005002e34640618009010a00b483587cd0856001400b8d190016000468b83ef0766172c9d54009800a005c68c80090109005e0068085005a001401e8007002e) (ReplayFast.packedGroup 2 0x1480850002001400180070012007466d4009889200ac0b6813d0022527a003c0071a4a000c002913f010a002419b800b1a4e00f49b98429005a3464041839900d2078c3e688a3000a00f40008d211a0a10dc8b08d1b00ea348a005c085001210a4006802d002a3464041800f00d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33632 : (runProg 6 (evenMask 217) (s33632,get4 s33632 0) p33632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h4 h8 h30 h56 h68 h85 h94 h102 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5985 u4 4) u30 30) u68 68) u94 94)
  have u89 := (R (R (R (R Z5986 u4 4) u30 30) u68 68) u94 94)
  have u59 := (R (R (R (R Z5987 u4 4) u30 30) u68 68) u94 94)
  have u123 := (R (R (R (R Z5988 u4 4) u30 30) u68 68) u94 94)
  have u21 := (R (R (R (R (R Z6807 u4 4) u30 30) u68 68) u85 85) u94 94)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4542,Z926,Z926⟩,⟨(R u37 Z1885 37),Z5736,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2591,Z7029,Z2591,Z2591⟩⟩,⟨⟨(R Z350 u72 72),Z3752,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1140,Z4732,Z1140,Z1140⟩,⟨Z2134,(R (R Z6730 u4 4) u68 68),Z2134,Z2134⟩,⟨(R Z2777 u56 56),Z7263,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z4098,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R (R Z5144 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2299,(R (R Z6804 u4 4) u68 68),Z2299,Z2299⟩,⟨(R (R Z3077 u44 44) u59 59),Z7529,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z765,Z4290,Z765,Z765⟩,⟨Z1642,(R (R Z5336 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2444,Z6900,Z2444,Z2444⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4590,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1910 37),(R (R Z5784 u56 56) u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2644 u123 123),Z7109,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,Z5061,Z1183,Z1183⟩,⟨(R u108 Z2158 108),(R (R Z6748 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2845,Z7299,Z2845,Z2845⟩⟩,⟨⟨Z668,Z4144,Z668,Z668⟩,⟨(R u91 Z1422 91),Z5171,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2339,(R (R (R (R Z6834 u4 4) u30 30) u68 68) u94 94),Z2339,Z2339⟩,⟨(R u121 Z3136 121),(R (R Z7691 u30 30) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4368,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5413 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2470,Z6924,Z2470,Z2470⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z4648,Z1016,Z1016⟩,⟨(R u37 Z1974 37),(R (R Z5843 u56 56) u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2675,Z7141,Z2675,Z2675⟩⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,⟨(R u8 Z1213 8),Z5081,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2222 u123 123),(R (R Z6767 u4 4) u68 68),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2932 121),Z7408,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z701,Z4190,Z701,Z701⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5190,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨(R Z2376 u102 102),(R (R Z6852 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3187,Z7746,Z3187,Z3187⟩⟩,⟨⟨Z816,Z4442,Z816,Z816⟩,⟨Z1786,(R (R Z5538 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u121 Z2519 121),Z6972,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3339⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3708,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4686,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z5871 u56 56) u120 120),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u37 Z2703 37),Z7205,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3883,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1331 u25 25),Z5105,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2265 108),(R (R Z6785 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2956 57),Z7466,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z731,Z4244,Z731,Z731⟩,⟨(R u91 Z1585 91),(R (R Z5264 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2412,(R (R Z6875 u4 4) u68 68),Z2412,Z2412⟩,⟨Z3239,Z7810,Z3239,Z3239⟩⟩,⟨⟨Z898,(R (R Z4498 u56 56) u120 120),Z898,Z898⟩,⟨Z1830,(R (R Z5647 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2571,Z6999,Z2571,Z2571⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3539,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z4550,Z931,Z931⟩,⟨(R u101 Z1896 101),Z5745,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2600,Z7038,Z2600,Z2600⟩⟩,⟨⟨(R u8 Z357 8),Z3760,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4931,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2140 u44 44),(R (R Z6734 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2797,Z7270,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z610 108),Z4114,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,(R (R Z5153 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R (R Z6820 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u108 Z3095 108),Z7563,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z773,Z4308,Z773,Z773⟩,⟨Z1652,(R (R Z5369 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2451,(R (R Z6906 u30 30) u94 94),Z2451,Z2451⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4600,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1914 37),(R (R Z5803 u56 56) u120 120),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2649,Z7114,Z2649,Z2649⟩⟩,⟨⟨(R Z455 u89 89),Z3820,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1195 u85 85),Z5066,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,(R (R (R (R Z6753 u4 4) u30 30) u68 68) u94 94),Z2170,Z2170⟩,⟨Z2852,Z7312,Z2852,Z2852⟩⟩,⟨⟨Z672,Z4156,Z672,Z672⟩,⟨(R u91 Z1426 91),Z5176,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R (R (R (R Z6838 u4 4) u30 30) u68 68) u94 94),Z2348,Z2348⟩,⟨(R u121 Z3143 121),(R (R Z7699 u30 30) u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4396,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1726,(R (R Z5469 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u108 Z2474 108),Z6934,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R (R Z4658 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u101 Z1988 101),Z5850,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2682,Z7149,Z2682,Z2682⟩⟩,⟨⟨Z504,Z3863,Z504,Z504⟩,⟨Z1229,Z5085,Z1229,Z1229⟩,⟨(R u108 Z2253 108),(R (R Z6771 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2942 121),(R (R Z7434 u30 30) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,Z4208,Z708,Z708⟩,⟨(R u27 Z1554 27),Z5199,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2381 u102 102),(R (R Z6857 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3198,Z7765,Z3198,Z3198⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4454 u56 56) u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1799,(R (R Z5568 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2537,(R (R Z6982 u30 30) u94 94),Z2537,Z2537⟩,Z3375⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3718,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1098 21),Z4706,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2064,(R (R Z6716 u4 4) u68 68),Z2064,Z2064⟩,⟨(R u101 Z2732 101),Z7232,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z554 91),Z4058,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1355 u89 89) u94 94),Z5109,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u108 Z2269 108),(R (R Z6790 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2976 121),Z7483,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z749,Z4262,Z749,Z749⟩,⟨(R u91 Z1592 91),Z5278,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2427,(R (R Z6879 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3246,Z7845,Z3246,Z3246⟩⟩,⟨⟨Z910,Z4512,Z910,Z910⟩,⟨(R u108 Z1849 108),Z5674,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2578,Z7008,Z2578,Z2578⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z4562,Z935,Z935⟩,⟨(R u101 Z1901 101),Z5752,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2623,Z7072,Z2623,Z2623⟩⟩,⟨⟨(R u8 Z367 8),Z3776,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1152 21),Z5015,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2145 108),(R (R Z6739 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2804 u102 102),Z7282,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z643 u5 5),Z4126,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z5158,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R (R Z6825 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3100 u123 123),Z7649,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z777,Z4320,Z777,Z777⟩,⟨(R Z1656 u94 94),(R (R Z5378 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2461 u44 44),Z6912,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3291⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z993,Z4616,Z993,Z993⟩,⟨(R u37 Z1960 37),(R (R Z5813 u56 56) u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2656,(R (R Z7122 u30 30) u94 94),Z2656,Z2656⟩⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,⟨Z1199,Z5071,Z1199,Z1199⟩,⟨(R u108 Z2197 108),(R (R Z6758 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z2856 u120 120),(R (R Z7347 u30 30) u94 94),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z678,Z4168,Z678,Z678⟩,⟨(R u91 Z1430 91),Z5180,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2354,(R (R Z6843 u4 4) u68 68),Z2354,Z2354⟩,⟨Z3155,(R (R Z7719 u30 30) u94 94),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z797 8),Z4412,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1737,(R (R Z5490 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u108 Z2478 108),Z6938,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,Z4664,Z1037,Z1037⟩,⟨(R u101 Z1998 101),(R (R Z5858 u56 56) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2689,(R (R Z7177 u30 30) u94 94),Z2689,Z2689⟩⟩,⟨⟨Z509,Z3873,Z509,Z509⟩,⟨(R (R Z1250 u72 72) u120 120),Z5092,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2257 108),(R (R Z6776 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2948 57),(R (R Z7440 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z718 u94 94),Z4218,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1564 27),Z5224,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,(R (R Z6861 u4 4) u68 68),Z2389,Z2389⟩,⟨(R Z3207 u94 94),Z7774,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z830,Z4466,Z830,Z830⟩,⟨Z1813,(R (R Z5582 u56 56) u120 120),Z1813,Z1813⟩,⟨Z2553,(R (R Z6988 u30 30) u94 94),Z2553,Z2553⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3741,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1105 21),(R (R Z4716 u56 56) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),(R (R Z6721 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2748 u85 85),(R (R Z7242 u30 30) u94 94),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨(R u27 Z1364 27),Z5114,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2273 108),(R (R (R (R Z6795 u4 4) u30 30) u68 68) u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2980 121),(R (R Z7512 u30 30) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z754,Z4274,Z754,Z754⟩,⟨Z1606,Z5295,Z1606,Z1606⟩,⟨Z2432,(R (R Z6883 u4 4) u68 68),Z2432,Z2432⟩,(R Z3258 u123 123)⟩,⟨⟨Z916,Z4522,Z916,Z916⟩,⟨Z1856,(R (R Z5689 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2583,Z7013,Z2583,Z2583⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4580,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1906 37),Z5776,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2632,Z7085,Z2632,Z2632⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3799,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1173,(R (R Z5047 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u108 Z2154 108),(R (R Z6744 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2827 u56 56),Z7289,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z656,Z4134,Z656,Z656⟩,⟨(R u27 Z1402 27),Z5163,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2330,(R (R (R (R Z6829 u4 4) u30 30) u68 68) u94 94),Z2330,Z2330⟩,⟨(R u57 Z3117 57),Z7664,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4348,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5401,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2466 108),Z6920,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1012 u4 4),(R (R Z4634 u56 56) u120 120),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1970 37),(R (R Z5833 u56 56) u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2663,Z7133,Z2663,Z2663⟩⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,⟨(R u8 Z1204 8),Z5075,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2205 108),(R (R Z6762 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2924 57),Z7388,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z686,Z4178,Z686,Z686⟩,⟨(R u21 Z1467 21),Z5184,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2367,(R (R Z6847 u4 4) u68 68),Z2367,Z2367⟩,⟨(R Z3180 u30 30),Z7740,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z807,Z4432,Z807,Z807⟩,⟨Z1762,(R (R Z5504 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2485,Z6947,Z2485,Z2485⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1041 u68 68),Z4672,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u8 Z2029 8),(R (R Z5864 u56 56) u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2696 u120 120),Z7196,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3879,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R (R Z6781 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2952 57),Z7450,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4228,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1571 27),(R (R Z5254 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,(R (R Z6871 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3211,Z7804,Z3211,Z3211⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4480,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨Z2561,Z6993,Z2561,Z2561⟩,Z3433⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3746,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1114,Z4724,Z1114,Z1114⟩,⟨(R u121 Z2106 121),(R (R Z6726 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2771,Z7248,Z2771,Z2771⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4090,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5132,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2278 37),(R (R Z6800 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7520 u30 30) u94 94),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z759,Z4282,Z759,Z759⟩,⟨(R Z1629 u30 30),Z5301,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2437,Z6891,Z2437,Z2437⟩,(R Z3263 u123 123)⟩,⟨⟨Z922,Z4530,Z922,Z922⟩,⟨(R u37 Z1873 37),Z5711,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2587,Z7023,Z2587,Z2587⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z4544,Z927,Z927⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z5739 u56 56) u120 120),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2592,Z7030,Z2592,Z2592⟩⟩,⟨⟨Z352,Z3754,Z352,Z352⟩,⟨(R (R Z1142 u85 85) u94 94),Z4905,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2135,(R (R Z6731 u4 4) u68 68),Z2135,Z2135⟩,⟨Z2778,Z7266,Z2778,Z2778⟩⟩,⟨⟨Z603,(R (R Z4106 u56 56) u120 120),Z603,Z603⟩,⟨(R u91 Z1388 91),Z5148,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R Z6805 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3090 108),Z7530,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z768,(R (R Z4298 u56 56) u120 120),Z768,Z768⟩,⟨Z1649,(R (R Z5348 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2445,Z6901,Z2445,Z2445⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4594,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1911 37),(R (R Z5785 u56 56) u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2645 u123 123),Z7110,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,Z5063,Z1184,Z1184⟩,⟨Z2160,(R (R Z6749 u4 4) u68 68),Z2160,Z2160⟩,⟨Z2847,Z7301,Z2847,Z2847⟩⟩,⟨⟨Z669,Z4146,Z669,Z669⟩,⟨(R u91 Z1423 91),Z5172,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R (R (R (R Z6835 u4 4) u30 30) u68 68) u94 94),Z2341,Z2341⟩,⟨(R u121 Z3137 121),(R (R Z7693 u30 30) u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z787,Z4380,Z787,Z787⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5414 u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2471,Z6926,Z2471,Z2471⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z4650,Z1019,Z1019⟩,⟨(R u101 Z1985 101),(R (R Z5847 u56 56) u120 120),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2676,Z7143,Z2676,Z2676⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R u8 Z1215 8),Z5082,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2250 108),(R (R (R (R Z6768 u4 4) u30 30) u68 68) u94 94),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2933 121),Z7426,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z702,Z4192,Z702,Z702⟩,⟨(R (R Z1496 u89 89) u94 94),Z5191,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2377 u102 102),(R (R Z6853 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3192,Z7755,Z3192,Z3192⟩⟩,⟨⟨Z819,Z4444,Z819,Z819⟩,⟨Z1787,Z5539,Z1787,Z1787⟩,⟨(R u121 Z2525 121),Z6976,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3713,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4694 u56 56) u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R Z6713 u4 4) u68 68),(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R (R Z2060 u72 72) u102 102) u120 120)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7207,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3885,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1347,Z5106,Z1347,Z1347⟩,⟨(R u108 Z2266 108),(R (R Z6787 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2973 121),Z7475,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,Z4246,Z733,Z733⟩,⟨(R u91 Z1586 91),Z5265,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2417,(R (R Z6876 u4 4) u68 68),Z2417,Z2417⟩,⟨Z3240,Z7812,Z3240,Z3240⟩⟩,⟨⟨Z901,(R (R Z4500 u56 56) u120 120),Z901,Z901⟩,⟨Z1845,(R (R Z5649 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2573,Z7000,Z2573,Z2573⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z4552,Z932,Z932⟩,⟨(R u101 Z1897 101),(R (R Z5747 u56 56) u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2606,Z7047,Z2606,Z2606⟩⟩,⟨⟨(R u8 Z361 8),Z3762,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1147 u94 94),Z4981,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2141 u44 44),(R (R Z6736 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7271,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4118,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1395 27),Z5154,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R (R Z6821 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3096,(R (R Z7633 u30 30) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z774,Z4310,Z774,Z774⟩,⟨(R Z1653 u94 94),Z5370,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2455,Z6907,Z2455,Z2455⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R (R Z4606 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1915 37),Z5805,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2650,Z7115,Z2650,Z2650⟩⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨(R Z1196 u85 85),Z5067,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z6754 u4 4) u68 68),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R Z2853 u120 120),Z7335,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z673,Z4158,Z673,Z673⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2350,(R (R Z6839 u4 4) u68 68),Z2350,Z2350⟩,⟨(R u121 Z3144 121),(R (R Z7700 u30 30) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4400,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1733,Z5474,Z1733,Z1733⟩,⟨Z2475,(R (R Z6935 u30 30) u94 94),Z2475,Z2475⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z1030,(R (R Z4659 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u101 Z1995 101),(R (R Z5853 u56 56) u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2683,Z7150,Z2683,Z2683⟩⟩,⟨⟨Z506,Z3864,Z506,Z506⟩,⟨Z1232,Z5086,Z1232,Z1232⟩,⟨(R u108 Z2254 108),(R (R Z6773 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7435 u30 30) u94 94),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z710,Z4210,Z710,Z710⟩,⟨(R u27 Z1558 27),Z5214,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2382,(R (R Z6858 u4 4) u68 68),Z2382,Z2382⟩,⟨Z3201,Z7767,Z3201,Z3201⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4456 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1801,(R (R Z5573 u56 56) u120 120),Z1801,Z1801⟩,⟨Z2541,(R (R Z6983 u30 30) u94 94),Z2541,Z2541⟩,Z3376⟩⟩,⟨⟨⟨Z290,Z3719,Z290,Z290⟩,⟨(R u21 Z1099 21),(R (R Z4710 u56 56) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2067 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2734 101),(R (R Z7238 u30 30) u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z555 91),Z4060,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z5111 u56 56) u120 120),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u108 Z2270 108),(R (R Z6791 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2977 121),Z7484,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,Z4266,Z751,Z751⟩,⟨(R u91 Z1596 91),Z5282,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2429,(R (R Z6880 u4 4) u68 68),Z2429,Z2429⟩,Z3247⟩,⟨⟨Z911,Z4514,Z911,Z911⟩,⟨Z1850,Z5675,Z1850,Z1850⟩,⟨Z2579,Z7010,Z2579,Z2579⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4566,Z936,Z936⟩,⟨(R u101 Z1902 101),(R (R Z5757 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2626,Z7074,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z368 8),Z3784,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1158,(R (R Z5017 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u108 Z2147 108),(R (R Z6740 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7283,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,⟨(R u27 Z1399 27),Z5159,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R (R Z6826 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7650,Z3105,Z3105⟩⟩,⟨⟨Z778,Z4336,Z778,Z778⟩,⟨Z1657,Z5383,Z1657,Z1657⟩,⟨(R u108 Z2462 108),Z6913,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,Z4618,Z1002,Z1002⟩,⟨(R u37 Z1961 37),(R (R Z5819 u56 56) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2657,(R (R Z7124 u30 30) u94 94),Z2657,Z2657⟩⟩,⟨⟨Z475,Z3825,Z475,Z475⟩,⟨(R Z1200 u85 85),Z5072,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2198 108),(R (R Z6759 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z2857 u120 120),(R (R Z7349 u30 30) u94 94),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z680,Z4172,Z680,Z680⟩,⟨Z1446,Z5181,Z1446,Z1446⟩,⟨Z2355,(R (R Z6844 u4 4) u68 68),Z2355,Z2355⟩,⟨Z3158,(R (R Z7720 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z800,Z4418,Z800,Z800⟩,⟨(R Z1759 u102 102),Z5493,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u108 Z2479 108),Z6940,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u68 68),Z4666,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1999 101),(R (R Z5859 u56 56) u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2693,Z7178,Z2693,Z2693⟩⟩,⟨⟨Z510,Z3874,Z510,Z510⟩,⟨(R (R Z1251 u72 72) u120 120),Z5093,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2258 108),(R (R Z6777 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2949 57),(R (R Z7442 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4220,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1565 27),(R (R Z5231 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,(R (R Z6862 u4 4) u68 68),Z2392,Z2392⟩,⟨(R Z3208 u94 94),Z7783,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4468,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1814,(R (R Z5583 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2554,(R (R Z6990 u30 30) u94 94),Z2554,Z2554⟩,Z3395⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z3742,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1107,(R (R Z4718 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u121 Z2096 121),(R (R Z6722 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2753,(R (R Z7243 u30 30) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4078,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1365 27),Z5117,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2274 108),(R (R Z6796 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2981 121),(R (R Z7513 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z755,Z4276,Z755,Z755⟩,⟨Z1626,Z5296,Z1626,Z1626⟩,⟨Z2433,Z6885,Z2433,Z2433⟩,(R Z3259 u123 123)⟩,⟨⟨Z918,Z4524,Z918,Z918⟩,⟨(R u108 Z1858 108),(R (R Z5694 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2584,Z7014,Z2584,Z2584⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z4582,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1907 37),Z5777,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2639,Z7091,Z2639,Z2639⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1180,(R (R Z5052 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u108 Z2155 108),(R (R Z6745 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2829 u56 56),Z7295,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z660,Z4136,Z660,Z660⟩,⟨(R u27 Z1403 27),Z5165,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2332,(R (R (R (R Z6830 u4 4) u30 30) u68 68) u94 94),Z2332,Z2332⟩,⟨(R u57 Z3118 57),Z7665,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z783,(R (R Z4354 u56 56) u120 120),Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5404 u56 56) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2467 108),(R (R Z6921 u30 30) u94 94),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1013 u4 4),(R (R Z4636 u56 56) u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1971 37),(R (R Z5834 u56 56) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2667,Z7134,Z2667,Z2667⟩⟩,⟨⟨Z488,Z3840,Z488,Z488⟩,⟨(R u8 Z1207 8),Z5077,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2207,(R (R Z6763 u4 4) u68 68),Z2207,Z2207⟩,⟨(R u57 Z2926 57),(R (R Z7400 u30 30) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z689,Z4180,Z689,Z689⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z5187 u56 56) u120 120),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2368,(R (R Z6848 u4 4) u68 68),Z2368,Z2368⟩,⟨(R Z3181 u30 30),Z7742,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z809,Z4434,Z809,Z809⟩,⟨(R Z1763 u102 102),(R (R Z5505 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2490 57),(R (R Z6948 u30 30) u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1044 21),(R (R Z4678 u56 56) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2032 u56 56),(R (R Z5865 u56 56) u120 120),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R Z2698 u120 120),Z7197,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3880,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1327,Z5100,Z1327,Z1327⟩,⟨(R u108 Z2262 108),(R (R (R (R Z6782 u4 4) u30 30) u68 68) u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2953 57),Z7457,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,(R (R Z4238 u56 56) u120 120),Z724,Z724⟩,⟨(R u27 Z1572 27),Z5261,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,(R (R Z6872 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3219,Z7805,Z3219,Z3219⟩⟩,⟨⟨Z883,Z4482,Z883,Z883⟩,⟨Z1819,(R (R Z5613 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2562,Z6995,Z2562,Z2562⟩,Z3434⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3747,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1133,Z4726,Z1133,Z1133⟩,⟨(R u121 Z2109 121),(R (R Z6727 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2774 u56 56),Z7251,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4092,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z5134 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),(R (R Z6801 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3074 u59 59),Z7525,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z760,Z4284,Z760,Z760⟩,⟨Z1631,(R (R Z5308 u56 56) u120 120),Z1631,Z1631⟩,⟨Z2438,Z6895,Z2438,Z2438⟩,Z3264⟩,⟨⟨Z923,Z4532,Z923,Z923⟩,⟨(R u37 Z1876 37),(R (R Z5713 u56 56) u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2588,Z7025,Z2588,Z2588⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4546,Z929,Z929⟩,⟨(R u101 Z1894 101),Z5741,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2593,Z7033,Z2593,Z2593⟩⟩,⟨⟨(R u8 Z355 8),Z3756,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4911,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2137,(R (R Z6732 u4 4) u68 68),Z2137,Z2137⟩,⟨(R Z2779 u56 56),Z7267,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4108 u56 56) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1390 91),Z5149,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R (R (R (R Z6818 u4 4) u30 30) u68 68) u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3092 108),Z7540,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z771,(R (R Z4300 u56 56) u120 120),Z771,Z771⟩,⟨Z1650,Z5354,Z1650,Z1650⟩,⟨Z2449,Z6902,Z2449,Z2449⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4596,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1912 37),Z5796,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2646 u123 123),Z7112,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z5064,Z1193,Z1193⟩,⟨Z2161,(R (R Z6750 u4 4) u68 68),Z2161,Z2161⟩,⟨Z2849,Z7303,Z2849,Z2849⟩⟩,⟨⟨Z670,Z4152,Z670,Z670⟩,⟨(R u91 Z1424 91),(R (R Z5174 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,(R (R (R (R Z6836 u4 4) u30 30) u68 68) u94 94),Z2342,Z2342⟩,⟨(R u121 Z3138 121),(R (R Z7694 u30 30) u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4382,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5427 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2472 108),Z6927,(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,Z4652,Z1022,Z1022⟩,⟨(R u101 Z1986 101),(R (R Z5848 u56 56) u120 120),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2677,Z7144,Z2677,Z2677⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨(R u8 Z1218 8),Z5083,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2251 108),(R (R Z6769 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2939 121),Z7430,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z704,Z4200,Z704,Z704⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5192,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R Z2379 u102 102),(R (R Z6854 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3195,Z7759,Z3195,Z3195⟩⟩,⟨⟨Z822,Z4446,Z822,Z822⟩,⟨Z1788,Z5545,Z1788,Z1788⟩,⟨(R u121 Z2529 121),Z6979,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,⟨Z1095,(R (R Z4696 u56 56) u120 120),Z1095,Z1095⟩,⟨(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R Z6714 u4 4) u68 68),(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R (R Z2061 u72 72) u102 102) u120 120)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7209,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z4052,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1353,Z5107,Z1353,Z1353⟩,⟨(R u108 Z2267 108),(R (R Z6788 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2974 121),Z7479,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z737,Z4250,Z737,Z737⟩,⟨(R u91 Z1590 91),Z5266,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,(R (R Z6877 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3241,Z7835,Z3241,Z3241⟩⟩,⟨⟨Z906,Z4504,Z906,Z906⟩,⟨(R u108 Z1846 108),(R (R Z5668 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2574,Z7003,Z2574,Z2574⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z4554,Z933,Z933⟩,⟨(R u101 Z1898 101),(R (R Z5748 u56 56) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2616 u59 59),Z7056,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u8 Z362 8),Z3763,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨(R Z2143 u44 44),(R (R (R (R Z6737 u4 4) u30 30) u68 68) u94 94),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7278,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z621,Z4120,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5155,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R (R Z6823 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3097 108),(R (R Z7634 u30 30) u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z775,Z4312,Z775,Z775⟩,⟨(R Z1654 u94 94),Z5371,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2458 u44 44),Z6909,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R (R Z4608 u56 56) u120 120),Z985,Z985⟩,⟨Z1958,(R (R Z5807 u56 56) u120 120),Z1958,Z1958⟩,⟨Z2651,Z7116,Z2651,Z2651⟩⟩,⟨⟨Z462,Z3822,Z462,Z462⟩,⟨(R Z1197 u85 85),(R (R Z5069 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6755 u4 4) u68 68),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R Z2854 u120 120),(R (R Z7343 u30 30) u94 94),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z675,Z4162,Z675,Z675⟩,⟨(R u91 Z1428 91),Z5178,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2351,(R (R Z6840 u4 4) u68 68),Z2351,Z2351⟩,⟨(R u121 Z3149 121),(R (R Z7701 u30 30) u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4406 u56 56) u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1734,Z5481,Z1734,Z1734⟩,⟨Z2476,Z6936,Z2476,Z2476⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1033,(R (R Z4660 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u101 Z1996 101),Z5854,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2687,Z7167,Z2687,Z2687⟩⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,⟨Z1238,Z5088,Z1238,Z1238⟩,⟨(R u108 Z2255 108),(R (R Z6774 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2946,(R (R Z7438 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z712,Z4212,Z712,Z712⟩,⟨(R u27 Z1559 27),Z5215,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2385,(R (R Z6859 u4 4) u68 68),Z2385,Z2385⟩,⟨Z3205,Z7771,Z3205,Z3205⟩⟩,⟨⟨(R Z828 u72 72),Z4460,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1808,Z5575,Z1808,Z1808⟩,⟨Z2544,(R (R Z6986 u30 30) u94 94),Z2544,Z2544⟩,Z3378⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3722,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1101 21),(R (R Z4712 u56 56) u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u57 Z2070 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2738 101),(R (R Z7239 u30 30) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z4064,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u89 89),Z5112,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2271 108),(R (R Z6792 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2978 121),Z7488,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z752,Z4270,Z752,Z752⟩,⟨(R u91 Z1597 91),Z5292,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,(R (R Z6881 u4 4) u68 68),Z2430,Z2430⟩,Z3252⟩,⟨⟨Z913,Z4518,Z913,Z913⟩,⟨(R u108 Z1852 108),(R (R Z5676 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2580,Z7011,Z2580,Z2580⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),(R (R Z4574 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),(R (R Z5770 u56 56) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2627,Z7078,Z2627,Z2627⟩⟩,⟨⟨(R u8 Z369 8),Z3787,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1163 21),(R (R Z5043 u56 56) u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2148,(R (R Z6742 u4 4) u68 68),Z2148,Z2148⟩,⟨Z2806,Z7286,Z2806,Z2806⟩⟩,⟨⟨Z647,Z4130,Z647,Z647⟩,⟨(R u27 Z1400 27),(R (R Z5161 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,(R (R Z6827 u4 4) u68 68),Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z7662,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4344,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1658 u94 94),(R (R Z5386 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2463,Z6916,Z2463,Z2463⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z4620,Z1004,Z1004⟩,⟨(R u37 Z1962 37),(R (R Z5824 u56 56) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2661,(R (R Z7126 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1201,Z5073,Z1201,Z1201⟩,⟨(R u108 Z2201 108),(R (R Z6760 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2858,(R (R Z7351 u30 30) u94 94),Z2858,Z2858⟩⟩,⟨⟨Z682,(R (R Z4174 u56 56) u120 120),Z682,Z682⟩,⟨Z1447,Z5182,Z1447,Z1447⟩,⟨Z2358,(R (R Z6845 u4 4) u68 68),Z2358,Z2358⟩,⟨Z3161,(R (R Z7721 u30 30) u94 94),Z3161,Z3161⟩⟩,⟨⟨Z804,Z4426,Z804,Z804⟩,⟨(R Z1760 u102 102),(R (R Z5495 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u108 Z2480 108),Z6941,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u68 68),Z4668,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z2000 101),Z5860,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2694 u120 120),Z7182,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z511,Z3875,Z511,Z511⟩,⟨(R (R Z1252 u72 72) u120 120),Z5096,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2259 108),(R (R Z6778 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2950 57),Z7444,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4222,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1566 27),Z5236,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2394,(R (R Z6869 u4 4) u68 68),Z2394,Z2394⟩,⟨(R Z3209 u94 94),Z7789,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4472,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,(R (R Z5604 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2557,(R (R Z6991 u30 30) u94 94),Z2557,Z2557⟩,Z3417⟩⟩,⟨⟨⟨Z300,Z3743,Z300,Z300⟩,⟨Z1108,(R (R Z4719 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2100 121),(R (R Z6723 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2760,(R (R Z7244 u30 30) u94 94),Z2760,Z2760⟩⟩,⟨⟨(R Z588 u44 44),Z4080,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1371 27),(R (R Z5123 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2275 108),(R (R Z6797 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2982 121),(R (R Z7516 u30 30) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z757,Z4278,Z757,Z757⟩,⟨(R Z1627 u30 30),Z5297,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2434,Z6886,Z2434,Z2434⟩,(R Z3260 u123 123)⟩,⟨⟨Z920,Z4526,Z920,Z920⟩,⟨(R u108 Z1861 108),(R (R Z5702 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2585,Z7015,Z2585,Z2585⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4584,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1908 37),(R (R Z5779 u56 56) u120 120),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2641 u123 123),Z7092,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1181,(R (R Z5053 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u108 Z2156 108),(R (R Z6746 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2830 u56 56),(R (R Z7296 u30 30) u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z665,Z4138,Z665,Z665⟩,⟨(R u27 Z1404 27),(R (R Z5168 u56 56) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,(R (R (R (R Z6831 u4 4) u30 30) u68 68) u94 94),Z2335,Z2335⟩,⟨(R u57 Z3124 57),Z7685,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z784,(R (R Z4356 u56 56) u120 120),Z784,Z784⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5408 u56 56) u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2468 108),Z6922,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u4 4),Z4640,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1972 37),(R (R Z5839 u56 56) u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2668 u56 56),Z7135,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨(R u8 Z1209 8),Z5079,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2211,(R (R Z6764 u4 4) u68 68),Z2211,Z2211⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7401,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z698,Z4182,Z698,Z698⟩,⟨Z1489,(R (R Z5188 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2371,(R (R Z6850 u4 4) u68 68),Z2371,Z2371⟩,⟨(R Z3183 u30 30),Z7744,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z813,Z4436,Z813,Z813⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2511,Z6956,Z2511,Z2511⟩,Z3335⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3694,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4680 u56 56) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2042,(R (R Z5869 u56 56) u120 120),Z2042,Z2042⟩,⟨(R Z2699 u120 120),Z7198,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1329 u25 25) u30 30),Z5101,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u108 Z2263 108),(R (R Z6783 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2954 57),Z7464,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z726,(R (R Z4240 u56 56) u120 120),Z726,Z726⟩,⟨(R u91 Z1580 91),Z5262,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,(R (R Z6873 u4 4) u68 68),Z2406,Z2406⟩,⟨(R Z3233 u59 59),Z7806,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z894,Z4486,Z894,Z894⟩,⟨Z1821,(R (R Z5634 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2568,Z6996,Z2568,Z2568⟩,Z3436⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3749,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨Z2112,(R (R Z6728 u4 4) u68 68),Z2112,Z2112⟩,⟨(R Z2775 u56 56),Z7253,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z592,Z4094,Z592,Z592⟩,⟨(R u91 Z1380 91),Z5135,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),(R (R Z6802 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7526,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z761,Z4286,Z761,Z761⟩,⟨Z1640,(R (R Z5309 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2439,Z6897,Z2439,Z2439⟩,Z3265⟩,⟨⟨Z924,(R (R Z4538 u56 56) u120 120),Z924,Z924⟩,⟨(R u37 Z1878 37),Z5730,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2589,Z7026,Z2589,Z2589⟩,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3525,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,Z4548,Z930,Z930⟩,⟨(R u101 Z1895 101),(R (R Z5743 u56 56) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2594,Z7036,Z2594,Z2594⟩⟩,⟨⟨(R u8 Z356 8),Z3757,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4917 u56 56) u120 120),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2139 u44 44),(R (R Z6733 u4 4) u68 68),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2784,Z7268,Z2784,Z2784⟩⟩,⟨⟨(R u108 Z607 108),Z4110,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5151,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2310 101),(R (R Z6819 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3093,Z7553,Z3093,Z3093⟩⟩,⟨⟨Z772,Z4304,Z772,Z772⟩,⟨Z1651,Z5366,Z1651,Z1651⟩,⟨Z2450,Z6905,Z2450,Z2450⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4598,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1913 37),Z5799,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2647,Z7113,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,Z5065,Z1194,Z1194⟩,⟨Z2168,(R (R Z6752 u4 4) u68 68),Z2168,Z2168⟩,⟨Z2850,(R (R Z7309 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5175,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,(R (R (R (R Z6837 u4 4) u30 30) u68 68) u94 94),Z2345,Z2345⟩,⟨(R u121 Z3142 121),(R (R Z7696 u30 30) u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4386,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1712,(R (R Z5460 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u108 Z2473 108),Z6928,(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1026,Z4654,Z1026,Z1026⟩,⟨(R u101 Z1987 101),(R (R Z5849 u56 56) u120 120),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2681,Z7148,Z2681,Z2681⟩⟩,⟨⟨Z501,Z3862,Z501,Z501⟩,⟨Z1228,(R (R Z5084 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2252 108),(R (R Z6770 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2940 121),Z7432,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z706,Z4202,Z706,Z706⟩,⟨Z1553,Z5197,Z1553,Z1553⟩,⟨(R Z2380 u102 102),(R (R Z6855 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3196,Z7762,Z3196,Z3196⟩⟩,⟨⟨(R Z824 u72 72),Z4448,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1797,(R (R Z5547 u56 56) u120 120),Z1797,Z1797⟩,⟨(R u121 Z2532 121),Z6980,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3716,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 Z1096 21),Z4700,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z6715 u4 4) u68 68),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u101 Z2729 101),Z7211,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z550 91),Z4056,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1354 u89 89) u94 94),Z5108,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u108 Z2268 108),(R (R Z6789 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2975 121),Z7481,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z739,Z4252,Z739,Z739⟩,⟨(R u91 Z1591 91),(R (R Z5273 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2424,(R (R Z6878 u4 4) u68 68),Z2424,Z2424⟩,⟨Z3245,Z7836,Z3245,Z3245⟩⟩,⟨⟨Z908,Z4510,Z908,Z908⟩,⟨Z1847,Z5673,Z1847,Z1847⟩,⟨Z2577,Z7004,Z2577,Z2577⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3566,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4558,Z934,Z934⟩,⟨(R u101 Z1899 101),(R (R Z5749 u56 56) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2621,(R (R Z7071 u30 30) u94 94),Z2621,Z2621⟩⟩,⟨⟨(R u8 Z363 8),Z3765,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u21 Z1151 21),Z5010,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2144 108),(R (R Z6738 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7279,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R Z640 u5 5),Z4122,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),Z5156,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),(R (R Z6824 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3098 108),(R (R Z7639 u30 30) u94 94),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z776,Z4318,Z776,Z776⟩,⟨(R Z1655 u94 94),Z5372,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2460 u44 44),Z6911,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z4614,Z989,Z989⟩,⟨(R u37 Z1959 37),(R (R Z5812 u56 56) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2655,(R (R Z7119 u30 30) u94 94),Z2655,Z2655⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R Z1198 u85 85),Z5070,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6756 u4 4) u68 68),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R Z2855 u120 120),(R (R Z7344 u30 30) u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z676,Z4164,Z676,Z676⟩,⟨(R u91 Z1429 91),(R (R Z5179 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2353,(R (R Z6842 u4 4) u68 68),Z2353,Z2353⟩,⟨(R u121 Z3150 121),(R (R Z7703 u30 30) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,(R (R Z4408 u56 56) u120 120),Z796,Z796⟩,⟨Z1735,Z5487,Z1735,Z1735⟩,⟨Z2477,Z6937,Z2477,Z2477⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u68 68),Z4662,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1997 101),(R (R Z5857 u56 56) u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2688,Z7173,Z2688,Z2688⟩⟩,⟨⟨Z508,Z3868,Z508,Z508⟩,⟨(R Z1249 u120 120),Z5090,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2256 108),(R (R Z6775 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2947 57),(R (R Z7439 u30 30) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z715,Z4214,Z715,Z715⟩,⟨(R u27 Z1560 27),Z5221,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,(R (R Z6860 u4 4) u68 68),Z2388,Z2388⟩,⟨(R Z3206 u94 94),Z7773,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z829 u72 72),Z4462,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1812,(R (R Z5581 u56 56) u120 120),Z1812,Z1812⟩,⟨Z2551,(R (R Z6987 u30 30) u94 94),Z2551,Z2551⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z3739,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1102 21),(R (R Z4714 u56 56) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u57 Z2076 57),(R (R (R (R Z6720 u4 4) u30 30) u68 68) u94 94),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u101 Z2740 101),(R (R Z7240 u30 30) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z560,Z4070,Z560,Z560⟩,⟨(R (R Z1358 u89 89) u94 94),Z5113,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u108 Z2272 108),(R (R Z6794 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2979 121),Z7509,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,Z4272,Z753,Z753⟩,⟨(R u91 Z1598 91),(R (R Z5294 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2431,(R (R Z6882 u4 4) u68 68),Z2431,Z2431⟩,Z3257⟩,⟨⟨Z914,Z4520,Z914,Z914⟩,⟨(R u108 Z1855 108),Z5677,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2581,Z7012,Z2581,Z2581⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R (R Z4576 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z5775 u56 56) u120 120),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2630,Z7083,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z373 8),Z3795,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u21 Z1164 21),Z5045,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2150,(R (R Z6743 u4 4) u68 68),Z2150,Z2150⟩,⟨Z2824,Z7288,Z2824,Z2824⟩⟩,⟨⟨Z648,Z4132,Z648,Z648⟩,⟨(R u27 Z1401 27),Z5162,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R (R Z6828 u4 4) u68 68),Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7663,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z780,Z4346,Z780,Z780⟩,⟨Z1659,(R (R Z5399 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2465,Z6917,Z2465,Z2465⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1011,Z4622,Z1011,Z1011⟩,⟨(R u37 Z1969 37),Z5826,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2662,(R (R Z7127 u30 30) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z480,Z3833,Z480,Z480⟩,⟨Z1202,Z5074,Z1202,Z1202⟩,⟨(R u108 Z2203 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2917 57),Z7375,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z684,(R (R Z4176 u56 56) u120 120),Z684,Z684⟩,⟨(R u21 Z1461 21),(R (R Z5183 u56 56) u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2359,(R (R Z6846 u4 4) u68 68),Z2359,Z2359⟩,⟨Z3172,(R (R Z7728 u30 30) u94 94),Z3172,Z3172⟩⟩,⟨⟨Z806,Z4430,Z806,Z806⟩,⟨(R Z1761 u102 102),(R (R Z5503 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2481,Z6942,Z2481,Z2481⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u68 68),Z4670,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2011,(R (R Z5863 u56 56) u120 120),Z2011,Z2011⟩,⟨(R Z2695 u120 120),(R (R Z7191 u30 30) u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5098 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2260 108),(R (R Z6779 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2951 57),Z7449,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4226,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1570 27),(R (R Z5243 u56 56) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,(R (R Z6870 u4 4) u68 68),Z2401,Z2401⟩,⟨(R Z3210 u94 94),Z7791,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u65 Z866 65),Z4478,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨Z2560,Z6992,Z2560,Z2560⟩,Z3432⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3745,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1111,(R (R Z4720 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2762,(R (R Z7245 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4082,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1374 27),Z5131,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2276,(R (R Z6798 u4 4) u68 68),Z2276,Z2276⟩,⟨Z3052,(R (R Z7519 u30 30) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4280,Z758,Z758⟩,⟨(R Z1628 u30 30),(R (R Z5299 u56 56) u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2435,(R (R Z6890 u30 30) u94 94),Z2435,Z2435⟩,(R Z3262 u123 123)⟩,⟨⟨Z921,Z4528,Z921,Z921⟩,⟨(R Z1867 u68 68),(R (R Z5704 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2586,Z7022,Z2586,Z2586⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4586,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1909 37),(R (R Z5783 u56 56) u120 120),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2642 u123 123),Z7108,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z5059,Z1182,Z1182⟩,⟨(R u108 Z2157 108),(R (R Z6747 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2831 u56 56),Z7297,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z666,Z4140,Z666,Z666⟩,⟨(R u91 Z1421 91),Z5169,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2336,(R (R (R (R Z6833 u4 4) u30 30) u68 68) u94 94),Z2336,Z2336⟩,⟨(R u121 Z3132 121),(R (R Z7688 u30 30) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4366,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5412 u56 56) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2469,Z6923,Z2469,Z2469⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1015 u4 4),Z4646,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1973 37),Z5841,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2670 u56 56),Z7140,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z492,Z3858,Z492,Z492⟩,⟨Z1212,Z5080,Z1212,Z1212⟩,⟨Z2214,(R (R Z6765 u4 4) u68 68),Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z7407,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z699,Z4186,Z699,Z699⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R Z5189 u56 56) u120 120),(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2374,(R (R Z6851 u4 4) u68 68),Z2374,Z2374⟩,⟨Z3186,Z7745,Z3186,Z3186⟩⟩,⟨⟨Z815,Z4438,Z815,Z815⟩,⟨Z1773,Z5537,Z1773,Z1773⟩,⟨(R u121 Z2516 121),(R (R Z6971 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3337⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3707,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4684,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z5870 u56 56) u120 120),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2700,(R (R Z7204 u30 30) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5103,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u108 Z2264 108),(R (R Z6784 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2955 57),Z7465,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z728,Z4242,Z728,Z728⟩,⟨(R u91 Z1584 91),Z5263,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2407,(R (R Z6874 u4 4) u68 68),Z2407,Z2407⟩,⟨(R Z3234 u59 59),Z7808,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z896,Z4488,Z896,Z896⟩,⟨Z1824,(R (R Z5643 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2570,Z6997,Z2570,Z2570⟩,Z3437⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3750,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨Z2117,(R (R Z6729 u4 4) u68 68),Z2117,Z2117⟩,⟨(R Z2776 u56 56),Z7255,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u108 Z595 108),Z4096,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),Z5137,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R (R Z6803 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7527,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨Z1641,(R (R Z5323 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2443,Z6898,Z2443,Z2443⟩,Z3267⟩,⟨⟨Z925,(R (R Z4540 u56 56) u120 120),Z925,Z925⟩,⟨(R u37 Z1879 37),(R (R Z5734 u56 56) u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2590,Z7027,Z2590,Z2590⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33632 ok33632)
