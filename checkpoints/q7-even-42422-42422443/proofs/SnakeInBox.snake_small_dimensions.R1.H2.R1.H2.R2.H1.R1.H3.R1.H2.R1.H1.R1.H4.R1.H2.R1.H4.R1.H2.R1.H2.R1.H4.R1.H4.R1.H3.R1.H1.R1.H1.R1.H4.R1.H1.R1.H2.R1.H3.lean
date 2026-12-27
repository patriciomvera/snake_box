import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 122053039210588) (lf 57349)) (node (lf 53330676293661) (lf 8264898035527627112476) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 7986446348) (lf 68723839311917) (lf 68723839311917)) (node (lf 68727060930605) (lf 6174572556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 11745435815) (lf 9298185919634883772444) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 1071953476324278320) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224480056518695862450) (lf 792714905525813268) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190661) (lf 864776900026302492) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015240155279) (lf 7379481350381815316524) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641470535) (lf 74774038544392) (lf 52232641470535) (lf 52232641470535)) (node (lf 17181942010) (lf 9445804907121590779930) (lf 17181942010) (lf 17181942010))) (node (node (lf 33537319477275) (lf 1144052853481914492) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337364) (lf 9371954901322555981888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202833862815) (lf 1152996279988027400) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 96764271558704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 89070240841860) (lf 3293509) (lf 89070240841860) (lf 89070240841860)) (node (lf 123708011454609) (lf 6641611578635998052380) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228243487) (lf 9530433550) (lf 4228243487) (lf 4228243487)) (node (lf 69826438291503) (lf 17180917772) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938927759) (lf 3539313) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920724715757726105608) (lf 8264952079822667284510) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 122053777408068) (lf 13490512009) (lf 13490512009)) (node (lf 16980549845) (lf 8781541973183208931348) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429659287) (lf 783718703803252776) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 8855446056262632734764) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868569) (lf 7305577260705321746440) (lf 16711868569) (lf 16711868569)) (node (lf 140203773386943) (lf 87967104794656) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51131384569869) (lf 6420241640352802766872) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 9371981927318366765128) (lf 1515671) (lf 1515671)) (node (lf 17248821471) (lf 140746616209416) (lf 17248821471) (lf 17248821471)) (node (lf 3260687) (lf 6174572604) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 55528894275619) (lf 8412553052910864777244) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738222010401) (lf 1071955127940530202) (lf 35738222010401) (lf 35738222010401)) (node (lf 70926084186161) (lf 1152999578522910734) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 792721505079378056) (lf 3375485) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 102266259734690) (lf 9150359772062875484200) (lf 102266259734690) (lf 102266259734690)) (node (lf 1974473) (lf 1466460) (lf 1974473) (lf 1974473)) (node (lf 1693419988264583224) (lf 87971265249306) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330428900450345598984) (lf 963865987433283630) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607919) (lf 9298059828740921819182) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255152219) (lf 720650711733633032) (lf 8255152219) (lf 8255152219)) (node (lf 70927023611969) (lf 999887085454999584) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 34636696870927) (lf 8265042148516679974936) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543129) (lf 9298276037806919712880) (lf 4362543129) (lf 4362543129)) (node (lf 1876069) (lf 84668569567244) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 13288128580) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 9298059818845317169180) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194036617376) (lf 1153019921635999776) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 111830139851395718072385586) (lf 720657308266528788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190542357) (lf 756688309945958424) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 8265096200508301541416) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 17180917811) (lf 1744981) (lf 1744981)) (node (lf 70926889607261) (lf 999883785980379162) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1269787) (lf 1135023663994601556) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 9371846811632964010042) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12839492374438441861204) (lf 792708307382304776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224751857) (lf 11006410788) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 122608365592731) (lf 7084261378811794538524) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638710399003) (lf 12013600776) (lf 34638710399003) (lf 34638710399003)) (node (lf 13208400238163494748198) (lf 90167201529868) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244337) (lf 130849266565188) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 130849266565212) (lf 286727)) (node (lf 10625756967207516225564) (lf 9297915703657241051164) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570745373) (lf 12013240332) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314407980) (lf 108857825738764) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988890263601156) (lf 3244397) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15503515811) (lf 9372026939125384740892) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 491571) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121131061) (lf 81370034962452) (lf 8121131061) (lf 8121131061))) (node (node (lf 6641530511650192507012) (lf 1026906486611935260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 8264952087519248678956) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 6051171642093026263048) (lf 14430134471) (lf 14430134471)) (node (lf 70927023726687) (lf 792721501521838112) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51129237069845) (lf 7084252369413516525592) (lf 51129237069845) (lf 51129237069845)) (node (lf 828761849185206420) (lf 9372026958916594040896) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139653010940062) (lf 891787500258377736) (lf 139653010940062) (lf 139653010940062)) (node (lf 3211529) (lf 891809490490933296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 7822203199355556839452) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 1153019920428040206) (lf 12953575599) (lf 12953575599)) (node (lf 110621361578709332299202606) (lf 81373390077966) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95668115996815) (lf 3473779) (lf 95668115996815) (lf 95668115996815)) (node (lf 97318121824393) (lf 8265042151815214858270) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 12013371460) (lf 876623) (lf 876623)) (node (lf 16443416757) (lf 1071938082557362196) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429708439) (lf 1080956279210246184) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446957) (lf 9150611975841031946284) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711852185) (lf 666607518889443336) (lf 16711852185) (lf 16711852185)) (node (lf 9445881518900173848766) (lf 1071944679626932256) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10738704538) (lf 6641611576436974796824) (lf 10738704538) (lf 10738704538)) (node (lf 1466519) (lf 9372081006510169096264) (lf 1466519) (lf 1466519)) (node (lf 141302345490593) (lf 693635708220506124) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391763) (lf 13288128572) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 55528894341157) (lf 9371783744745506291740) (lf 55528894341157) (lf 55528894341157)) (node (lf 35737953509409) (lf 98417028661280) (lf 35737953509409) (lf 35737953509409)) (node (lf 1657395039200706608) (lf 122055320911886) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 12483674274) (lf 8855220874082240544808) (lf 12483674274) (lf 12483674274)) (node (lf 1974417) (lf 14899634270) (lf 1974417) (lf 1974417)) (node (lf 17249018041) (lf 792718202986954778) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 1008905282241953844) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766673) (lf 9150593962542034059310) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 87970057289736) (lf 6376087579) (lf 6376087579)) (node (lf 70926889525345) (lf 1071944679627259936) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88521357615247) (lf 9150593950447406153752) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 666607515064238088) (lf 8120639513) (lf 8120639513)) (node (lf 59930162274341) (lf 87964957016076) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326241) (lf 122052099670084) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6641602578041397330052) (lf 9150539909450900865052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933327044768) (lf 90166127910948) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2007251) (lf 87970862596116) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 900803498022076440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34637904994319) (lf 8412724196293774934056) (lf 34637904994319) (lf 34637904994319)) (node (lf 64327672045637) (lf 130849870561388) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926889492541) (lf 1153006175592677402) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85232590957989897477251082) (lf 1080987065535823968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 8412616123096857378880) (lf 417811) (lf 417811)) (node (lf 12839492374438441811996) (lf 8781442887394336833544) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956250817) (lf 90167201988644) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8191210140627843104918) (lf 8264852999531353325596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104751532957909018) (lf 98415418376200) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108016365720846502) (lf 96763197653004) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391797) (lf 13288308806) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 130856782774366) (lf 548883)) (node (lf 106113677910173) (lf 7379472334386467536924) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 1466380) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 62129856929895) (lf 753676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 43433863667727) (lf 3211631) (lf 43433863667727) (lf 43433863667727)) (node (lf 8486285992611741450374) (lf 6420223629252828135454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457260597382) (lf 108856349327411) (lf 126457260597382) (lf 126457260597382)) (node (lf 7852564565) (lf 81370035027988) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957885309060) (lf 1144000076923781148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 7379562415175108132908) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 78074452492296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 8781442900588476366880) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18143888187405) (lf 6641539518842936737816) (lf 18143888187405) (lf 18143888187405)) (node (lf 466983) (lf 9371900862525073948744) (lf 466983) (lf 466983)) (node (lf 53332690051105) (lf 1071931485487595528) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195149) (lf 96764271755312) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 10699552943005363372067) (lf 8855220867485170778140) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325087) (lf 9932529684) (lf 12819325087) (lf 12819325087)) (node (lf 139654084813030) (lf 90169483231246) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 9731956873) (lf 3375481) (lf 9731956873) (lf 9731956873)) (node (lf 101716705222793) (lf 9150593953745941037086) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 13288529990) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 974935) (lf 9932996628) (lf 974935) (lf 974935))) (node (node (lf 18143619768329) (lf 1008900884195442732) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333678124) (lf 8264952088618760306734) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711753881) (lf 693629113969360904) (lf 16711753881) (lf 16711753881)) (node (lf 70927023841393) (lf 8781541979780278698016) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 18144022454295) (lf 9371729699350954491928) (lf 18144022454295) (lf 18144022454295)) (node (lf 1368215) (lf 9372081013107238862932) (lf 1368215) (lf 1368215)) (node (lf 17248821409) (lf 81370034634764) (lf 17248821409) (lf 17248821409)) (node (lf 3375385) (lf 7248511036) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 8412580074508629049372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 135800424202272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17248952497) (lf 1152999578523238414) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416805) (lf 8265006128515753967656) (lf 59926672416805) (lf 59926672416805)) (node (lf 16175079569) (lf 884787) (lf 16175079569) (lf 16175079569)) (node (lf 8389615707) (lf 84666959233050) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094446217) (lf 1080969473349779520) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 7379562419573154644020) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332555817045) (lf 738665109706276872) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926621089857) (lf 96768029491236) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606352326807) (lf 9298239960631389061144) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622837) (lf 74774777200648) (lf 16711622837) (lf 16711622837)) (node (lf 134155788370084) (lf 10737680396) (lf 134155788370084) (lf 134155788370084)) (node (lf 3309861) (lf 140746079043652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 9371909845535072895004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 11006828580) (lf 680003) (lf 680003)) (node (lf 2023635) (lf 738671707312914452) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371656237060) (lf 1116976280136253464) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 91277957943850287122137102) (lf 9371954888128416448552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308438262509879364) (lf 693629111150673928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 114852675792889672658419804) (lf 84669643849754) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 837756402579759250) (lf 1117018061578109028) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 9298059838636526469184) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 999873890375663624) (lf 53332690001951) (lf 53332690001951)) (node (lf 9482770506747171569856) (lf 140748495257636) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 18144022470681) (lf 9297870667660967264284) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026805) (lf 1071931486091722760) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742819) (lf 1153018270220419084) (lf 7315742819) (lf 7315742819)) (node (lf 3522869) (lf 999907976175927366) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 17180917868) (lf 1335429)) (node (lf 106113677893785) (lf 8855211860285916020764) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 98415820636174) (lf 8523358271) (lf 8523358271)) (node (lf 62129856897071) (lf 122053039210508) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961593105864873598986) (lf 3375473) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339370061861) (lf 8855193846986918133790) (lf 31339370061861) (lf 31339370061861)) (node (lf 180324806475844) (lf 6174572595) (lf 180324806475844) (lf 180324806475844)) (node (lf 16712114405) (lf 891794096254402580) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910023) (lf 1008893187614048286) (lf 1677910023) (lf 1677910023)) (node (lf 26941189365801) (lf 8265042159511796252716) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150809) (lf 6051198663690790535176) (lf 14430150809) (lf 14430150809)) (node (lf 141304358887647) (lf 10737909792) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51131384602653) (lf 8855148807692109463576) (lf 51131384602653) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 9298167929425630068808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12987084341976450695200) (lf 8781650052977196253192) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 11812044848) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 8855247889082935050268) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 1071955127537877012) (lf 17114325151) (lf 17114325151)) (node (lf 1974385) (lf 891790796243107854) (lf 1974385) (lf 1974385))) (node (node (lf 97317584773257) (lf 3473785) (lf 97317584773257) (lf 97317584773257)) (node (lf 828755251310133384) (lf 7379472340983537303592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862223) (lf 1071965570952183878) (lf 7449862223) (lf 7449862223)) (node (lf 2023639) (lf 9445804903823055896596) (lf 2023639) (lf 2023639))) (node (node (lf 31338296188937) (lf 1135001673762045996) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030849709) (lf 8412616113201252728878) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867253129368) (lf 693629116653715464) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023808609) (lf 87968178733088) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52229017165847) (lf 8265006119719660945432) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639465) (lf 9372026976508780085344) (lf 3825639465) (lf 3825639465)) (node (lf 6778806307) (lf 792718200033984524) (lf 6778806307) (lf 6778806307)) (node (lf 3162395) (lf 15972810812) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499043) (lf 7822320292945868685340) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 16577200160) (lf 106115288670369) (lf 106115288670369)) (node (lf 1007715) (lf 693635712649740308) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538124849165) (lf 8265042157312772997160) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933395) (lf 15972810803) (lf 5704933395) (lf 5704933395)) (node (lf 17114833147) (lf 84669643587610) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805780617) (lf 1008916277358231624) (lf 10805780617) (lf 10805780617)) (node (lf 8855301943827497320616) (lf 8855446060660679245876) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057749) (lf 90169080578056) (lf 68725987057749) (lf 68725987057749)) (node (lf 116061638501487749844697152) (lf 11006345252) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 87421577519247) (lf 6346391615862070296604) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 74774777397256) (lf 12416524441) (lf 12416524441)) (node (lf 1892455) (lf 792723697592205324) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1153043558988234820) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7379454313395251101828) (lf 3457381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154452519) (lf 9298167905236374257692) (lf 3154452519) (lf 3154452519)) (node (lf 11953940559313576148996) (lf 12013928496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056371) (lf 7305703368091958116372) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 774704907478728732) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702671) (lf 9298239969427482083368) (lf 11879702671) (lf 11879702671)) (node (lf 14295916693) (lf 891787497707765768) (lf 14295916693) (lf 14295916693)) (node (lf 114852675792886373586534460) (lf 10335649818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102265185853586) (lf 1135039057157390448) (lf 102265185853586) (lf 102265185853586)) (node (lf 64325255864341) (lf 9371900858127027437632) (lf 64325255864341) (lf 64325255864341)) (node (lf 69825364418591) (lf 999873890375729160) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 891809487940780080) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793625) (lf 6862945485923151052828) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 135800423710732) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930667) (lf 491532) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 1071965570348187718) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 884828) (lf 155653)) (node (lf 53330676293657) (lf 8412471988117571960860) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 16576380940) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792429613) (lf 122052099473420) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 122891) (lf 3539303) (lf 122891) (lf 122891)) (node (lf 11342766215) (lf 9371972895929856196636) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 108863664209980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007157) (lf 8781442893991406600212) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 900805697045331996) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458762415) (lf 8264925065921484406828) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104422856248672278) (lf 1071931485486940168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980590836) (lf 90170691190816) (lf 16980590836) (lf 16980590836))) (node (node (lf 51129505521691) (lf 5829873772398985314328) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568007182266614972436) (lf 9298185939426093072448) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202699579551) (lf 891787499184635912) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 1071953475719954480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 8264866511433774596240) (lf 6862972507520915324956) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341871) (lf 16577052686) (lf 8523341871) (lf 8523341871)) (node (lf 110621361578709332567834702) (lf 130849266565132) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 96217938911367) (lf 3359091) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920724719606218145800) (lf 7379562407478526738462) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 1466436) (lf 13490512009) (lf 13490512009)) (node (lf 16980549813) (lf 9445624759837960749076) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546515) (lf 864783497096069160) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 9150593961442522431532) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101239497) (lf 666607517815701512) (lf 15101239497) (lf 15101239497)) (node (lf 9445881521099734106334) (lf 999887084515262496) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521223397525) (lf 7084324427007554584600) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023609) (lf 9150666034429723279432) (lf 2023609) (lf 2023609)) (node (lf 15101321377) (lf 1071931485487726600) (lf 15101321377) (lf 15101321377)) (node (lf 3293455) (lf 557116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 8855274910680699322396) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221944865) (lf 98417028595744) (lf 35738221944865) (lf 35738221944865)) (node (lf 1657395039200723052) (lf 108861181181966) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 11678351522) (lf 9371720700947792756776) (lf 11678351522) (lf 11678351522)) (node (lf 1646737) (lf 974940) (lf 1646737) (lf 1646737)) (node (lf 1693423836756623416) (lf 720660610022637594) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 84122774184073) (lf 1035923581471342638) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 9371846805035894243374) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 7305631303900850290696) (lf 6241869851) (lf 6241869851)) (node (lf 70926889590897) (lf 10738303008) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52228882915343) (lf 8855337958876459368472) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 9372063014101892137072) (lf 8120705081) (lf 8120705081)) (node (lf 59930162520133) (lf 10334978060) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178785) (lf 108858899480644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130181) (lf 9371846795140289593372) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 1153057305031344160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2023669) (lf 720657308803399700) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 774702708455473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 11812577444) (lf 9298113868637915480104) (lf 11812577444) (lf 11812577444)) (node (lf 51132995625029) (lf 17181335680) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727732019293) (lf 10335322138) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 1008923973939626070) (lf 32437673631771) (lf 32437673631771)) (node (lf 434227) (lf 8855446063959214129210) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 8191147077034557440008) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224751809) (lf 1071946878650187812) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 122606218043535) (lf 7379409283991684235292) (lf 122606218043535) (lf 122606218043535)) (node (lf 67624059232283) (lf 9127780360) (lf 67624059232283) (lf 67624059232283)) (node (lf 131407143526599) (lf 96761050169356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309873) (lf 140746079174724) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3326269) (lf 140746079174748) (lf 548871)) (node (lf 10625756967207516209176) (lf 9371702679952213475356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 16576643084) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13429788191944845590572) (lf 13288128524) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988891270258698) (lf 3260781) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745419399) (lf 9298275991627431346204) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 1466428) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389566565) (lf 9932603412) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822122132367603810436) (lf 1080949682140479516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226767) (lf 8412526040109193527340) (lf 12819226767) (lf 12819226767)) (node (lf 14967038151) (lf 6493893499862860808200) (lf 14967038151) (lf 14967038151)) (node (lf 69826438225983) (lf 8191147090228696973344) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 33537051025421) (lf 8264843990133075312664) (lf 33537051025421) (lf 33537051025421)) (node (lf 1098979476296319140) (lf 9298276011418640646208) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144037465621446814) (lf 999873890375925768) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227913) (lf 8781541988576371720240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 7895990175650529263644) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575583) (lf 98416223354900) (lf 12953575583) (lf 12953575583)) (node (lf 140203907735783) (lf 666610817424326670) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95668115988614) (lf 3506547) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716705222821) (lf 8855337962174994251806) (lf 101716705222821) (lf 101716705222821)) (node (lf 647179) (lf 130853897093188) (lf 647179) (lf 647179)) (node (lf 991351) (lf 122055723565076) (lf 991351) (lf 991351))) (node (node (lf 14429642887) (lf 1134999474738790440) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446953) (lf 9298185928430976794668) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711950537) (lf 8781316786604770230280) (lf 16711950537) (lf 16711950537)) (node (lf 9408965512754617893054) (lf 1153009474127560736) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537353364) (lf 7379481339386699038744) (lf 10537353364) (lf 10537353364)) (node (lf 1564839) (lf 8855446078252865290324) (lf 1564839) (lf 1564839)) (node (lf 2105569) (lf 720657306387382284) (lf 2105569) (lf 2105569)) (node (lf 3490067) (lf 1071965570347876412) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 2617368583) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 7379562406379015110684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 87968916733984) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248952559) (lf 9530343438) (lf 17248952559) (lf 17248952559))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 9297942731852075089960) (lf 1417261) (lf 1417261)) (node (lf 16175079625) (lf 14899142750) (lf 16175079625) (lf 16175079625)) (node (lf 1153058410315284664) (lf 96767358402586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954912905) (lf 864793392700719162) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 9371954891426951331886) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586587) (lf 720650714417987592) (lf 6107586587) (lf 6107586587)) (node (lf 70926889525313) (lf 1153009474127888416) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 105014166282395) (lf 9298167903037351002136) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 666607519627640840) (lf 12953526453) (lf 12953526453)) (node (lf 13134604257418382426148) (lf 87965493886988) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391779) (lf 753732) (lf 3391779) (lf 3391779)))) (node (node (node (lf 9740205152083657170950) (lf 3440993) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412526040113757855906) (lf 9298113862040845713436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027619828400288) (lf 90167940186148) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2007219) (lf 720657311487754260) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237074) (lf 1008889889079164952) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 8486511172588747358248) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 1153052358504087662) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889361469) (lf 108861986488346) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 85232590957988797898440714) (lf 1117015862554853472) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 8486403099391829803072) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 74771354583048) (lf 1826911) (lf 1826911)) (node (lf 141303956119745) (lf 122056797306916) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8191210140627843072142) (lf 8412426952121298173980) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325083) (lf 74774777528328) (lf 12819325083) (lf 12819325083)) (node (lf 1108012517094375590) (lf 11811553292) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424565) (lf 108858899660870) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 140752387571806) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 7822194192156302082076) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 2023436) (lf 1564735) (lf 1564735)) (node (lf 69826572574827) (lf 7248510988) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 126458200121478) (lf 108863664209988) (lf 126458200121478) (lf 126458200121478)) (node (lf 7852564533) (lf 9932668948) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 756691608480841758) (lf 1237015) (lf 1237015)) (node (lf 131404458745999) (lf 8412580083304722071596) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101255893) (lf 639585921125171208) (lf 15101255893) (lf 15101255893)) (node (lf 115457138711701987074490430) (lf 87965494116384) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129505521685) (lf 7084261376612771282968) (lf 51129505521685) (lf 51129505521685)) (node (lf 466967) (lf 9371909869724328706120) (lf 466967) (lf 466967)) (node (lf 70925010329633) (lf 1152996279988224008) (lf 70925010329633) (lf 70925010329633)) (node (lf 3244301) (lf 1071953475720151088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3539273) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 9150368772665060474908) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 12013699092) (lf 17114325179) (lf 17114325179)) (node (lf 131957436235950) (lf 792711604306575374) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 97317584773263) (lf 3408249) (lf 97317584773263) (lf 97317584773263)) (node (lf 6789194545579406164104) (lf 8855473070163815612446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6375989319) (lf 16577511494) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 130851816718356) (lf 2040055) (lf 2040055))) (node (node (lf 18143619751945) (lf 1026915282704957484) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124835161333678120) (lf 7379535394676855488558) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1117015867253227720) (lf 693629115579973640) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023841377) (lf 9445624766435030515744) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 18144022454287) (lf 8264952076524132401176) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 8855464099248444571744) (lf 2023591) (lf 2023591)) (node (lf 1859683) (lf 9932275724) (lf 1859683) (lf 1859683)) (node (lf 3408153) (lf 130849266434108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608580) (lf 8855301932278463594524) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691323553) (lf 10737836064) (lf 106115691323553) (lf 106115691323553)) (node (lf 140753663541424) (lf 5903651739295679725588) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161191059) (lf 3309953) (lf 14161191059) (lf 14161191059)) (node (lf 33538393350157) (lf 8855301938875533361192) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429357200) (lf 1466476) (lf 131956429357200) (lf 131956429357200)) (node (lf 8389615675) (lf 891797393312808986) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876937) (lf 1116998270368809024) (lf 10268876937) (lf 10268876937)) (node (lf 132503030800529) (lf 8412580087702768582708) (lf 132503030800529) (lf 132503030800529)) (node (lf 68725987057755) (lf 738665110243147784) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926620958785) (lf 792723701618835492) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 105014166282383) (lf 9372026936926361485336) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 891787497708085256) (lf 12953526441) (lf 12953526441)) (node (lf 15369781412) (lf 87968178241548) (lf 15369781412) (lf 15369781412)) (node (lf 3375401) (lf 14898937924) (lf 3375401) (lf 3375401)))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855876) (lf 8412724189696705167388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 811075) (lf 16577232932) (lf 811075) (lf 811075)) (node (lf 2023603) (lf 90169885884436) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657363) (lf 1134990678645768216) (lf 86321931657363) (lf 86321931657363)) (node (lf 11142328850567594819598) (lf 9298185926231953539112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879316) (lf 720650709317550088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672658419772) (lf 1071941381092245530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86871888846994) (lf 1135032460087623780) (lf 86871888846994) (lf 86871888846994)) (node (lf 1482805) (lf 9371846814931498893376) (lf 1482805) (lf 1482805)) (node (lf 53332689936415) (lf 9127297032) (lf 53332689936415) (lf 53332689936415)) (node (lf 9482770506746634698944) (lf 96761587138608) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 35736342749213) (lf 9371657643955939688476) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311931) (lf 98415820259340) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255283307) (lf 4563894284) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 13288439878) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 140753461313646) (lf 1204359)) (node (lf 106113677893777) (lf 9150359765465805717532) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 78069889392654) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 1153043558988234764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044522893318) (lf 3441009) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26940786647049) (lf 8412490003615593103390) (lf 26940786647049) (lf 26940786647049)) (node (lf 180324806475784) (lf 12013240388) (lf 180324806475784) (lf 180324806475784)) (node (lf 16712114389) (lf 8191246162823429537812) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 1080950781652107294) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622125) (lf 8855337969871575646252) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950551) (lf 6493920521460625080328) (lf 16711950551) (lf 16711950551)) (node (lf 141304358887615) (lf 87968178470944) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33537050976269) (lf 9150296712871999160344) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515699) (lf 9371954905720602493000) (lf 1515699) (lf 1515699)) (node (lf 1585337444088922144) (lf 9445732839631948070920) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162383) (lf 130853695766576) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 1859747) (lf 7379535384781250838556) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 1153057304226037780) (lf 1581121) (lf 1581121)) (node (lf 70926084202605) (lf 999877188910612494) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10805715081) (lf 3506553) (lf 10805715081) (lf 10805715081)) (node (lf 828759099802173576) (lf 8264916056523206393896) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6375989263) (lf 1112519963132674118) (lf 6375989263) (lf 6375989263)) (node (lf 2039929) (lf 720660606801412122) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 1144008873016803372) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751783081) (lf 8486403089496225153070) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867118911640) (lf 6051252706886319079432) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023808577) (lf 1071944679627128864) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 34636831121423) (lf 8855301930079440338968) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825639449) (lf 9298276029010826690656) (lf 3825639449) (lf 3825639449)) (node (lf 106993846205060452603936802) (lf 84666422083596) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195163) (lf 17180917820) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 8265042150715703230492) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695665) (lf 135800424333344) (lf 141300197695665) (lf 141300197695665)) (node (lf 1007699) (lf 84672327663636) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 1144024264971190283) (lf 1220629) (lf 1220629)) (node (lf 59927477723173) (lf 8855337967672552390696) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 15973376110) (lf 14430150867) (lf 14430150867)) (node (lf 16980598971) (lf 1071941381091983386) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458905) (lf 1135017066924834888) (lf 12416458905) (lf 12416458905)) (node (lf 8855234388183685070992) (lf 9298185932829023305780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555767837) (lf 738665112927502344) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304359002361) (lf 90167201726500) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122606218076311) (lf 6420178592157042720796) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622825) (lf 999873890375589896) (lf 16711622825) (lf 16711622825)) (node (lf 61029808365639) (lf 90163980304396) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522863) (lf 884804) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7379454317793297612932) (lf 3359079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6912548903) (lf 9371954881531346681884) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 11812134960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859795) (lf 792714904452071444) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 783712106733486108) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 9372026945722454507560) (lf 16040468655) (lf 16040468655)) (node (lf 16443416725) (lf 74772964802568) (lf 16443416725) (lf 16443416725)) (node (lf 140754468946164) (lf 130852219371546) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1286173) (lf 1144046256412147824) (lf 1286173) (lf 1286173)) (node (lf 33538661720085) (lf 8855446067257749012544) (lf 33538661720085) (lf 33538661720085)) (node (lf 105785658228184424664186958) (lf 9127362568) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227907) (lf 96763197816880) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 7084306414808068325404) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 98417296834572) (lf 35738221977645) (lf 35738221977645)) (node (lf 68726792478821) (lf 7248248844) (lf 68726792478821) (lf 68726792478821)) (node (lf 3506487) (lf 1153030364848816198) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3244349) (lf 15972810844) (lf 286725)) (node (lf 10625612834976808796184) (lf 8855193845887406506012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810925) (lf 12013043724) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429788193594314408036) (lf 557068) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 221195) (lf 3178861) (lf 221195) (lf 221195)) (node (lf 15503532199) (lf 9150666010240467468316) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 12013240380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121131109) (lf 81368424349716) (lf 8121131109) (lf 8121131109))) (node (node (lf 117108525670533) (lf 954848892573876252) (lf 117108525670533) (lf 117108525670533)) (node (lf 131403519221903) (lf 8412499018511429255212) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419007622332438) (lf 1152996279987568648) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17181942004) (lf 9445471644047699640352) (lf 17181942004) (lf 17181942004))) (node (node (lf 15944730714125) (lf 6198808653873847435288) (lf 15944730714125) (lf 15944730714125)) (node (lf 101716973625493) (lf 9150666030031676768320) (lf 101716973625493) (lf 101716973625493)) (node (lf 139653010940118) (lf 8191246156226359771144) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 891809489417191472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624773784) (lf 7084333436405832597532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 98415821029390) (lf 8523341855) (lf 8523341855)) (node (lf 110620845065368920025317422) (lf 140746079174668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86871083442310) (lf 3391859) (lf 86871083442310) (lf 86871083442310)) (node (lf 97318121824421) (lf 8265006123018195828766) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646729) (lf 974916) (lf 1646729) (lf 1646729)) (node (lf 16443547861) (lf 9932865556) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642899) (lf 1008898685172187176) (lf 14429642899) (lf 14429642899)) (node (lf 35737416605737) (lf 9298167914032467279916) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950549) (lf 8191020976244990836744) (lf 16711950549) (lf 16711950549)) (node (lf 9445881521099734106302) (lf 10737975328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87971467575444) (lf 8412490000317058220056) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564851) (lf 9298239987019668127816) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 1152996279988355080) (lf 17248821471) (lf 17248821471)) (node (lf 3326223) (lf 130849266237500) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 55528357437477) (lf 9150422815860589019164) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567473) (lf 135800423940128) (lf 70922862567473) (lf 70922862567473)) (node (lf 13577380161132323242032) (lf 891790798793261070) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 12483674284) (lf 7379481348182792060968) (lf 12483674284) (lf 12483674284)) (node (lf 1974497) (lf 2023516) (lf 1974497) (lf 1974497)) (node (lf 17249018101) (lf 90170288537626) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 1080959577745129518) (lf 10268893333) (lf 10268893333)) (node (lf 97318390276241) (lf 8486511175887282241582) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376087635) (lf 720650713344245768) (lf 6376087635) (lf 6376087635)) (node (lf 70926889590881) (lf 130852622024736) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 86441664369572614550765582) (lf 9371846792941266337816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3825541145) (lf 9372081028500401651824) (lf 3825541145) (lf 3825541145)) (node (lf 55531981545509) (lf 738678302235164684) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211553) (lf 1071965570347876420) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229502117) (lf 8265096193911231774748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119008) (lf 98417297031204) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2056437) (lf 7305631310497920057364) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 810731505474502680) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 9371900844932887904296) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 17180917879) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732019261) (lf 84669643653146) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50029859676187) (lf 1144031962760986710) (lf 50029859676187) (lf 50029859676187)) (node (lf 483379) (lf 9298185936127558189114) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 96766150443016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224686273) (lf 108862657576996) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 122608365592719) (lf 7822131141761518780444) (lf 122608365592719) (lf 122608365592719)) (node (lf 67624193450011) (lf 16577003528) (lf 67624193450011) (lf 67624193450011)) (node (lf 131407143297191) (lf 96761587040268) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326257) (lf 1153052355081388100) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1153052355081388124) (lf 155659)) (node (lf 88521357631641) (lf 6420241642551826022428) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714830349899919622172) (lf 122057803939852) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314358828) (lf 108858899480588) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503581351) (lf 9372062967922403770396) (lf 15503581351) (lf 15503581351)) (node (lf 126458200129735) (lf 974908) (lf 126458200129735) (lf 126458200129735)) (node (lf 8389566549) (lf 81371108704276) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957885309074) (lf 1116978479159509020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040583343) (lf 9150395803058917769260) (lf 16040583343) (lf 16040583343)) (node (lf 14967038103) (lf 639585920051429384) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711704186634747998) (lf 96767761055776) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 51129237069837) (lf 8855139800492854706200) (lf 51129237069837) (lf 51129237069837)) (node (lf 1098979476296319124) (lf 9372062987713613070400) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 9127559176) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 999895880608481328) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 8264925057125391384604) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 891794094777851924) (lf 17114341567) (lf 17114341567)) (node (lf 132507192058031) (lf 84671925010446) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520417992841) (lf 3539315) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318121808009) (lf 9371846796239801221150) (lf 97318121808009) (lf 97318121808009)) (node (lf 745539) (lf 13288128563) (lf 745539) (lf 745539)) (node (lf 1040503) (lf 999880488385232916) (lf 1040503) (lf 1040503))) (node (node (lf 7895918115861830975622) (lf 864785696119324716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 9371972904725949218860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101141145) (lf 6493947543058389352456) (lf 15101141145) (lf 15101141145)) (node (lf 2105473) (lf 108862389141536) (lf 2105473) (lf 2105473))) (node (node (lf 10738704532) (lf 8264925054926368129048) (lf 10738704532) (lf 10738704532)) (node (lf 1564823) (lf 9298239993616737894484) (lf 1564823) (lf 1564823)) (node (lf 1843361) (lf 81367887151116) (lf 1843361) (lf 1843361)) (node (lf 3227925) (lf 122052099670076) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044227608610) (lf 7822284264148849655836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 135800424005664) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141303419363505) (lf 130851414065166) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538393350181) (lf 7379535391378320605224) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101141137) (lf 16577708126) (lf 15101141137) (lf 15101141137)) (node (lf 8523849851) (lf 792718204060696602) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715631349909) (lf 900825488254632000) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833297) (lf 8486529190285791756334) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255135771) (lf 9445453616455050592264) (lf 8255135771) (lf 8255135771)) (node (lf 70926889394241) (lf 792723698397610020) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326811) (lf 9371954879332323426328) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622761) (lf 74771354509320) (lf 12416622761) (lf 12416622761)) (node (lf 13134604253569890156580) (lf 87967104499724) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457315) (lf 7248511044) (lf 3457315) (lf 3457315)))) (node (node (node (lf 9740205152083657170948) (lf 3490145) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412490009117514285188) (lf 9371900838335818137628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 11006271524) (lf 565315) (lf 565315)) (node (lf 2056439) (lf 8781370836397368541204) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 1026904287588679704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 61026049777679) (lf 8855446054063609479208) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 1153057310265835630) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 891797395863027738) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421711769747) (lf 1135030261064368224) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532083) (lf 8855337980866691924032) (lf 1532083) (lf 1532083)) (node (lf 69825498701915) (lf 891787497708158984) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303419248833) (lf 11006738468) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8191210140077751713934) (lf 8855148809891132719132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845856923) (lf 135798813720584) (lf 16845856923) (lf 16845856923)) (node (lf 1108016365720617126) (lf 96764271394828) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473717) (lf 1071965570348056646) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1071978764487721054) (lf 1106053)) (node (lf 106113677910161) (lf 8264916049926136627228) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592303) (lf 130853897093132) (lf 4362592303) (lf 4362592303)) (node (lf 62129856929839) (lf 130849266434060) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 108859637678148) (lf 1646665) (lf 1646665)) (node (lf 7852433461) (lf 81371108769812) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910035) (lf 864777999537930270) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715618958) (lf 8855301941074556616748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150857) (lf 8781289765007005958152) (lf 14430150857) (lf 14430150857)) (node (lf 141304358985967) (lf 891800691847692320) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537319477261) (lf 7379409281792660979736) (lf 33537319477261) (lf 33537319477261)) (node (lf 516135) (lf 8855446071655795523656) (lf 516135) (lf 516135)) (node (lf 70925010313249) (lf 122054918258696) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260685) (lf 122057602613296) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 9297942725255005323292) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9933086740) (lf 12819226783) (lf 12819226783)) (node (lf 139654084812974) (lf 96766553096206) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 10805715087) (lf 3424633) (lf 10805715087) (lf 10805715087)) (node (lf 828759099802173604) (lf 6420241649148895789096) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731143) (lf 108863664521286) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 140747421515796) (lf 2089207) (lf 2089207))) (node (node (lf 31338296188949) (lf 1080958478233501740) (lf 31338296188949) (lf 31338296188949)) (node (lf 11216124835161333661736) (lf 7379562416274619760686) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008923978503880856) (lf 8191047997842755108872) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023841345) (lf 999887084515459104) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165851) (lf 8855247886883911794712) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076653869361316282518) (lf 9150666047623862812768) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6913040483) (lf 81371108376588) (lf 6913040483) (lf 6913040483)) (node (lf 3490073) (lf 14898937916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552483) (lf 9150449837458353291292) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744817) (lf 12013797408) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007733) (lf 693635710502256660) (lf 1007733) (lf 1007733))) (node (node (lf 10403111059) (lf 85771571191836) (lf 10403111059) (lf 10403111059)) (node (lf 59927477755949) (lf 9298023796645367906344) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839167571) (lf 974956) (lf 5839167571) (lf 5839167571)) (node (lf 8523833403) (lf 84668569845786) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416393365) (lf 1135012668878323776) (lf 12416393365) (lf 12416393365)) (node (lf 132504104607889) (lf 8855337974269622157364) (lf 132504104607889) (lf 132504104607889)) (node (lf 68725718605909) (lf 738665111853760520) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926084087873) (lf 90164517371940) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606352326799) (lf 9372080980121890029592) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526425) (lf 891787500996575240) (lf 12953526425) (lf 12953526425)) (node (lf 134155788370084) (lf 1071944679626637324) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408169) (lf 122053039210564) (lf 3408169) (lf 3408169)))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 98417297424420) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056419) (lf 9445471637450629873684) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 711654512695427100) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 9371972902526925963304) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 792708304429219848) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 114852675792889672658288700) (lf 122056126218266) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102265185861787) (lf 1144040758854008934) (lf 102265185861787) (lf 102265185861787)) (node (lf 33538930286629) (lf 8855392024062220468288) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825498701855) (lf 891787497708224520) (lf 69825498701855) (lf 69825498701855)) (node (lf 9482770504547611443392) (lf 11811651632) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 53328528793629) (lf 6346436651858344083484) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860085) (lf 98417028366348) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449960547) (lf 108856349261836) (lf 7449960547) (lf 7449960547)) (node (lf 3408183) (lf 130855172161606) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 106113677861009) (lf 9297933718055750565916) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 9529876494) (lf 4228341791) (lf 4228341791)) (node (lf 61030076833839) (lf 884748) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87420906365063) (lf 3457393) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339370061833) (lf 7084333437505344225310) (lf 31339370061833) (lf 31339370061833)) (node (lf 180324806459400) (lf 7986708548) (lf 180324806459400) (lf 180324806459400)) (node (lf 16712114357) (lf 108861583835156) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 1144001176435408926) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688749) (lf 9371846803936382615596) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101255833) (lf 666607515668217864) (lf 15101255833) (lf 15101255833)) (node (lf 141304358756543) (lf 1071944679626866720) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51129237020685) (lf 6346436649659320827928) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 9371972920119112007752) (lf 1564857) (lf 1564857)) (node (lf 1585337444088905760) (lf 9127690248) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3211535) (lf 140749300564016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 98416626008090) (lf 35738356260913) (lf 35738356260913)) (node (lf 62129856946225) (lf 9530015758) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (node (lf 828759099802157192) (lf 8412490009113151242280) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449731087) (lf 1153030368271532102) (lf 7449731087) (lf 7449731087)) (node (lf 1693423836756623476) (lf 720660607338283034) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10330428900450345598996) (lf 864786795630952494) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 8855337970971087274030) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376104027) (lf 6493974564656153624584) (lf 6376104027) (lf 6376104027)) (node (lf 70927023743073) (lf 1153009474127757344) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52229017165839) (lf 9298023787849274884120) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639541) (lf 9372063005305799114848) (lf 8120639541) (lf 8120639541)) (node (lf 15504023779) (lf 84666958954508) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 108857825738820) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 95119098552453) (lf 8412616103305648078876) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695649) (lf 1071955128343183392) (lf 141300197695649) (lf 141300197695649)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091))) (node (node (lf 46730922074131) (lf 1144024264971190339) (lf 46730922074131) (lf 46730922074131)) (node (lf 59926403915789) (lf 9298059825442386935848) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 15972884590) (lf 14430134419) (lf 14430134419)) (node (lf 17114816699) (lf 891797393312874522) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416393353) (lf 1144024266179592264) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497320592) (lf 7379562422871689527354) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057693) (lf 792708305771692040) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304359002305) (lf 90166128050212) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 105014032031887) (lf 6641539521041959993372) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622809) (lf 999873892053663752) (lf 16711622809) (lf 16711622809)) (node (lf 13208400242012121219142) (lf 891802890870751244) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178801) (lf 15972810820) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7379454317793767399558) (lf 3408231) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6912598055) (lf 8855464061865049227292) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 96764271419440) (lf 1630279) (lf 1630279)) (node (lf 1859763) (lf 8191147083631627206676) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 810733704497758236) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524477583) (lf 9372080988917983051816) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154714497172) (lf 999873890375270408) (lf 134154714497172) (lf 134154714497172)) (node (lf 140754468946164) (lf 140747824168986) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 18143888236565) (lf 1135043455203901560) (lf 18143888236565) (lf 18143888236565)) (node (lf 93089501971846011145191444) (lf 9150593972437638709312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 105784551419033653416149022) (lf 74774039003144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3252619) (lf 999895880608284720) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 7379454319987958022172) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 4026949644) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930661) (lf 130849266171916) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 9445804931310846591046) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 17180917852) (lf 155655)) (node (lf 10625756950164884652056) (lf 9150341751067296202780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810909) (lf 108863664209932) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429734148749317144620) (lf 130849266237452) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206980094170578948) (lf 3195245) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745419427) (lf 9298239962830412316700) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 16576643132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121131093) (lf 891794094777925652) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136348821) (lf 1008892088102420508) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745419407) (lf 8855220876281263800364) (lf 11745419407) (lf 11745419407)) (node (lf 14967038163) (lf 5460875831733246869512) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 792721499911225376) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 6641530511643681980440) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702322458773) (lf 9298239982621621616704) (lf 134702322458773) (lf 134702322458773)) (node (lf 123160269340830) (lf 108860778528776) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178761) (lf 108863462883376) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 7379481341585722294300) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 1071955127135223822) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332567638062) (lf 1153052355081388044) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95667176464518) (lf 3424627) (lf 95667176464518) (lf 95667176464518)) (node (lf 92919941079177) (lf 8855301933377975222302) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 2023492) (lf 745551) (lf 745551)) (node (lf 16443547829) (lf 81371108966420) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546503) (lf 1026913083681701928) (lf 10671546503) (lf 10671546503)) (node (lf 62125695672361) (lf 8486529189186280128556) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711852233) (lf 81372987424776) (lf 16711852233) (lf 16711852233)) (node (lf 9445881521099733975230) (lf 87968178536480) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87971467575444) (lf 8855211858086892765208) (lf 87971467575444) (lf 87971467575444)) (node (lf 1466535) (lf 9372026963314640552008) (lf 1466535) (lf 1466535)) (node (lf 15101321377) (lf 9529573388) (lf 15101321377) (lf 15101321377)) (node (lf 3358995) (lf 140746078847036) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 9297996768450533867548) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567457) (lf 87965494042656) (lf 70922862567457) (lf 70922862567457)) (node (lf 1657395039200722992) (lf 9530212366) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 12483657890) (lf 8264925063722461151272) (lf 12483657890) (lf 12483657890)) (node (lf 1843345) (lf 130853897093212) (lf 1843345) (lf 1843345)) (node (lf 16712114361) (lf 9445471640749164757018) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780631) (lf 864790094165835828) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833321) (lf 8855446057362144362542) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255168603) (lf 8191075019440519381000) (lf 8255168603) (lf 8255168603)) (node (lf 70926889590849) (lf 140748226822176) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357615255) (lf 8855446045267516456984) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 9372081032898448162936) (lf 8120639529) (lf 8120639529)) (node (lf 64328745918533) (lf 792721498568917004) (lf 64328745918533) (lf 64328745918533)) (node (lf 3277089) (lf 1153030364848504900) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 8412670146501176623132) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231053472) (lf 98417297096740) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2007267) (lf 720657310414012436) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 864774701003046936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189316623) (lf 8855401018067335692328) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 17181892736) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889492573) (lf 1071941381092048922) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85232590831888008332066826) (lf 1026943870007279712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 8265042170506912530496) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 792708308456046600) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224555201) (lf 11006607396) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7010483411371519295630) (lf 7895918118056491204636) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751533025091634) (lf 74774038863880) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1108016365720846534) (lf 891809487940616204) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375413) (lf 999907975236386886) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 14899052638) (lf 286739)) (node (lf 88521357631633) (lf 6862963500321660567580) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714816837451367415836) (lf 417804) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1957999) (lf 1153030364848504844) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 15503515783) (lf 9372080982320913285148) (lf 15503515783) (lf 15503515783)) (node (lf 117661167575174) (lf 130853897093180) (lf 117661167575174) (lf 117661167575174)) (node (lf 8389566517) (lf 891794094777991188) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 1134992877669023772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452239) (lf 9371756731943835041836) (lf 16040452239) (lf 16040452239)) (node (lf 14430036119) (lf 8190993954647226564616) (lf 14430036119) (lf 14430036119)) (node (lf 115457138711704186634747966) (lf 792721502595579936) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51131384569883) (lf 6198817661073102192664) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002839869819446395028) (lf 9372081002112122585152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010329693) (lf 74774039199752) (lf 70925010329693) (lf 70925010329693)) (node (lf 3178765) (lf 11811913776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 6644080675) (lf 8412499009715336232988) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 891794098066341908) (lf 12819325103) (lf 12819325103)) (node (lf 140203773452463) (lf 87970459942926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716168319113) (lf 8855446048566051340318) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 13289021510) (lf 876635) (lf 876635)) (node (lf 974951) (lf 8781650059574266019860) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 900814493138354220) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 7379508373079091216430) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711950489) (lf 693629113432489992) (lf 16711950489) (lf 16711950489)) (node (lf 70927023841401) (lf 891800694397911072) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1302559) (lf 9150368770466037219352) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 9372026969911710318676) (lf 2023615) (lf 2023615)) (node (lf 17248821409) (lf 81368424022028) (lf 17248821409) (lf 17248821409)) (node (lf 3277077) (lf 753724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 8265006121918684200988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241696) (lf 98417028857888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194289) (lf 140747018862606) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 7379562412976084877352) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174882961) (lf 1071978769118249054) (lf 16174882961) (lf 16174882961)) (node (lf 8389615723) (lf 8781442897289941483546) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780629) (lf 1008911879311720512) (lf 10805780629) (lf 10805780629)) (node (lf 106114751733905) (lf 8855274923874838855732) (lf 106114751733905) (lf 106114751733905)) (node (lf 104576584825608357357961242) (lf 6493992579054663139336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621089889) (lf 792723700545093668) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 88521357582479) (lf 9150666008041444212760) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 98415418048520) (lf 12416622745) (lf 12416622745)) (node (lf 16376439010) (lf 999887084514967564) (lf 16376439010) (lf 16376439010)) (node (lf 3227941) (lf 130849266434116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526037914533249156) (lf 8265105201110486532124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 12013830180) (lf 581699) (lf 581699)) (node (lf 2023651) (lf 9445453623052120358932) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371454885892) (lf 1080947483117223960) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61027123585039) (lf 9298167911833444024360) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 666607512983797768) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 10335518746) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 102815008792731) (lf 1144037460319125600) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 9150485886046581620800) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 74772965195784) (lf 69825498701911) (lf 69825498701911)) (node (lf 9482770506747171700960) (lf 130852890460196) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1318945) (lf 9150296715071022415900) (lf 1318945) (lf 1318945)) (node (lf 1126004372998078618) (lf 1071955126732570632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449976939) (lf 1071953475719790604) (lf 7449976939) (lf 7449976939)) (node (lf 3506485) (lf 122059079008326) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 15972810860) (lf 1204357)) (node (lf 123708011454623) (lf 8412490002516081475612) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 140749501890572) (lf 4362592287) (lf 4362592287)) (node (lf 69826572574823) (lf 14898937868) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26940786663433) (lf 8264898036627138740254) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 135802974158916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980582645) (lf 1071938082557165588) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080579607) (lf 963857191340261406) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 9298023798844391161900) (lf 1450033) (lf 1450033)) (node (lf 16711868629) (lf 5903624711100845686792) (lf 16711868629) (lf 16711868629)) (node (lf 141304358985951) (lf 87967104729120) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51129505521677) (lf 8264852997332330070040) (lf 51129505521677) (lf 51129505521677)) (node (lf 516119) (lf 9150593976835685220424) (lf 516119) (lf 516119)) (node (lf 1585337444088922204) (lf 999873891315466248) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293453) (lf 999895881548021808) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 9371729701549977747484) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 16577101844) (lf 17114325167) (lf 17114325167)) (node (lf 139654017630382) (lf 9529950222) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 792726454291169416) (lf 7084324435803647606824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302181903) (lf 135802974470214) (lf 5302181903) (lf 5302181903)) (node (lf 2023655) (lf 1071938082557493268) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 1116987275252531244) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751783085) (lf 8265042160611307880494) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867253227672) (lf 84671522357256) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023808625) (lf 10738171936) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 18144022421519) (lf 7379562404179991855128) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543157) (lf 9298240000213807661152) (lf 4362543157) (lf 4362543157)) (node (lf 7181475939) (lf 720660604922314764) (lf 7181475939) (lf 7181475939)) (node (lf 3522841) (lf 884796) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3244381) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063587) (lf 9298023790048298139676) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744801) (lf 10738393120) (lf 141300197744801) (lf 141300197744801)) (node (lf 974947) (lf 693635711039127572) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 123154966773827) (lf 14161240211) (lf 14161240211)) (node (lf 59926672416781) (lf 9371810772940340330536) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107603027) (lf 2023532) (lf 6107603027) (lf 6107603027)) (node (lf 8255135803) (lf 10335256602) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715631349897) (lf 1144019868133081152) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 9371846808334429126708) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 68725718605853) (lf 8191093033839028895752) (lf 68725718605853) (lf 68725718605853)) (node (lf 116061638510497148122693696) (lf 891802890870947876) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 122608365609119) (lf 6198817663272125448220) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711688377) (lf 74772965122056) (lf 16711688377) (lf 16711688377)) (node (lf 16376438948) (lf 1153009474127265804) (lf 16376438948) (lf 16376438948)) (node (lf 3457321) (lf 1071978764487606340) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782947) (lf 9150593952646429409308) (lf 2751782947) (lf 2751782947)) (node (lf 11953868501719538221060) (lf 11811577904) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056403) (lf 792714902841458708) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 756690508969213980) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 9298194933431208296488) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 74770817318920) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672121417788) (lf 999883786920116250) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102265051635858) (lf 1117024658647875696) (lf 102265051635858) (lf 102265051635858)) (node (lf 33538930286613) (lf 9298113881832055013440) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825364451359) (lf 74772965261320) (lf 69825364451359) (lf 69825364451359)) (node (lf 9482761497348356702400) (lf 96764271493168) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 35736342749209) (lf 6420223628153316507676) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 87968916439052) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255299691) (lf 6174507020) (lf 8255299691) (lf 8255299691)) (node (lf 3424567) (lf 140750776959046) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 9371720694350722990108) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 12013649934) (lf 8523341883) (lf 8523341883)) (node (lf 69826438324271) (lf 15972810764) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920724719606218145828) (lf 8855220868584682405918) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646791) (lf 122052099473459) (lf 1646791) (lf 1646791)) (node (lf 16980549861) (lf 891794097328144404) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671562903) (lf 774711504548495400) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 8412724198492798189612) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430052505) (lf 666607516205088776) (lf 14430052505) (lf 14430052505)) (node (lf 140204578824415) (lf 891800691847757856) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51131384569877) (lf 8264898033328603856920) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515687) (lf 8855473093253559795784) (lf 1515687) (lf 1515687)) (node (lf 1843423) (lf 130851011411976) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 108856349327420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 55528088969251) (lf 8264979100320919928860) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356162593) (lf 135800021549082) (lf 35738356162593) (lf 35738356162593)) (node (lf 70926084202545) (lf 78072573886478) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (node (lf 12550791341) (lf 8855211866882985787432) (lf 12550791341) (lf 12550791341)) (node (lf 1843401) (lf 753715) (lf 1843401) (lf 1843401)) (node (lf 13872528070710259515448) (lf 720660608948895770) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 900815592649981998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783057) (lf 9150485876150976970798) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869907) (lf 720650711196762120) (lf 6241869907) (lf 6241869907)) (node (lf 70927023743041) (lf 122056528871456) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915351) (lf 9371810764144247308312) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362543145) (lf 9372081019704308629600) (lf 4362543145) (lf 4362543145)) (node (lf 15504007331) (lf 891797393312530444) (lf 15504007331) (lf 15504007331)) (node (lf 3326235) (lf 999907975236206660) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 8855337961075482624028) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197630113) (lf 1112519960582537248) (lf 141300197630113) (lf 141300197630113)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 702645114417414168) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477723149) (lf 9371846801737359360040) (lf 59927477723149) (lf 59927477723149)) (node (lf 117661972979858) (lf 16577839214) (lf 117661972979858) (lf 117661972979858)) (node (lf 2072701) (lf 84668569911322) (lf 2072701) (lf 2072701))) (node (node (lf 6789122479188201341064) (lf 1008922874427998292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 8855337977568157040698) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725718556701) (lf 7305703361494888349704) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358969537) (lf 999889283538518052) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606218076303) (lf 6862900449926877265948) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 9127223304) (lf 1531963) (lf 1531963)) (node (lf 13208400242012121219110) (lf 11006148620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211569) (lf 17180917828) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793767399556) (lf 3424615) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766243) (lf 9150611967044938924060) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 96765010083888) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 96766955749396) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 837755302262030364) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221927) (lf 7084333445201925619756) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 9126903816) (lf 1761367) (lf 1761367)) (node (lf 140754468946164) (lf 1071941381092376602) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 18143888236557) (lf 1144050654458658936) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337380) (lf 9298167925027583557696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105785658228184424664121374) (lf 1071931485487398920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260675) (lf 11811717168) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777241) (lf 7822176177757792567324) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 12012978188) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129722662957) (lf 108856349327372) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359035) (lf 14898937948) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p31964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eea7d3cfa10dce3e9a8cbc4b3096e3922812c36d2049216642c8893103d46561e9822aa327006c05251918dde18223dcc0250f71463e8308330a31b0c2c1da518b809e00e403a51898e360c4c31a516987aa45a40af4db788ce24021f7c36d08620fba0c0cdb7032a06040cc8dc0a30f0c3c0554db7a30e06840c78db6a30f37340c58ebea30b19d42f58636a3071b7c20651818b2a15928bfc36d07dd45f618782c2a2f716545bf4f3d8dd21bbc79e517986e6043a8bbc443066145d60ac8228a2e71114206487f916e21fa3f2c80d0fc945c6157815100e922964528660a2df0074136515b861e456a89dc76d1431221e44388bf227545b638f8680a2d745ac26884cb129945ae4a884cd16d901b60ef906c80d701b4000806aa2d30eb423051678f2a1f1c10547ad915e1eb2424c8b71091459628a8586a2c708d41375161809e02c4052515f861e18d289bc719226d1f2640687c8a2bb110c104515b85920074055515987961182848c26f070a0ed241fd091107d44562d49114a2af1c842c451558c6a18c418486b70bd6454e33386750e054546325914f8e3218d28a6c6970e05452e11a82c0a29308d4134514787aa11828a2c58f0ac9450e1c2810ea1bb441c11444ab8956129c86e5141829601da89fc04f0162029a403c893100d44f616a82d31c191e6640687988f8f224c3e3513b8fbe0cc288cc2c922320b1289cc8bf10a944de2d08588a26b0c3c83b513383321592898c04f015a0292896c025225944be0128088a25b12a4887512b8d721ad42c25129846a0082893c3a70cfa17a2892c6b50d92422a3dcc0870f1e1e4445e88bf0f721e240b3800700d1448e0598305014d44861b9826ea23f1164114511d804a01a288dc17f21fa031486b47bd91261ef288cc23505c5445e11a82c8a22b1c642c451138d9214e2888c2d7221f440c044510d8dde0b7c0d086092056022a885c6092213223442d510788ae11741da510586e20dbc0105103a0561822125c29b0495440618780a68fc721943f150ff81a207240b950d38062434a87ec081005a064404350fb839e074c1da501d84f6407287cc02d011a43de8158606911b219444650878d6a10cc84347278d6a1c9a87ac6db0df943ce1ed82baa1e31b3435687310c361c3a877c36b01fe0f3c1c650ed80ce1e6e3cd88bd0f0d43ae0a7822a907720ec25850b1808202243c980690f1722bc3c548c9a1622322874c8bf110d439e2de906aa1cb1a6c36550e3901e438646588c88d971acc1ed86caa1bf15240e18166a1bb03140b350dba1a2022286cc79d103722fc40d50d782ce4356816878ea1a7021c23b90d18f32203441150cf905222bc3cf50cd8d5e4072865c15300ed1fae45b87eaa193038c1c047ff91961ffa72bc18d1cad431e08e84d50a0943168528380a127424c1c050c38d661b2a860c15900ed4206359908090d31fa443450bf8a16161a85ec6b307b6420285dc6770dfd2116355868701fa1b048588844a0730a7c1cc90390fa542e60d08e8a8fe3067c6e047838f061fc21c0c363070142de462883ea16b42ac09f50b386d60f2c351838ca1131adc84450b1919622c2854c3c70d5642a23ebc89f0fad42be1e58462a15b204c45ac8b7116942ae3c088baa1530a8c36087d7113e22e2853c36b07960e32852c7e91165428e21c81e6a14306246db509f8f22427645f87c49cab39540c68e88a1371a8c37f48158f06205284cc5bd0b9d212e4258881913e220284bc6b30d3242241cf86caa12b1acc34e83d10d95424e846813ca12323143d948a38f6204f23c2c78511461982847d0790f6142363f487b2a1170e7c1ce87250cea17a2844c5bd0bd51fa646287e8a10f1b7439347f38f0a1fcc1cc487b919621ea842c13d073240e43d85083851a18b42f650818d2e1b2a44ec89f1139394e0cb8e52a0ff19e41da4e678d6a10dc39387290cf20bfc1da47b5831a05fc73347818f021ed21c5c36b07150e3e1b5838ea0fb054c03d43e786ca0f9a83dc87b11961f4a83cc8cb108941de11a82c28f5f207c382c8930f5d0e261b583888e031c143328700a0eb19d42e845d78d421c0a228c41508a20e6481c880e8ba71adc14485bf0bd111ae2e986670bad119e235839d08cd41ce5c08bb90ea22ef2838cb8517821cd45e1506f839a41b60688172a0d71a942e7506987b20aea22ac45b08aa0ed2833c50b091d2226444881d915e2072832c3ab08c50af61e983d904510ade15b839f0579418e19790618f2222fc3ef505f8c9e417617d86328efb02243c9877d103a11e282dc79520b3224c42c505788da172423c505588da172401b8478a0a70a241438632a0a320843e8c8650fa1413e17590488f9f00bc3e78088a09b1bbc305408981020222825c0370536125c0238068a093020c04b504785f2029a822c5550c15410e1ec82b4a083140c81fc661108e40f646288a4904b22f4412503b8c7a181a81cc8cb0fe540de1568078a06b04cc1035033809a025a818c78f205f22f43cd502d917a1ee23ddc7bb117e1e72815c88d10ca1e5a3e7c24f072f1e4c45787ce87270e4c1cb844ea053156434686f490db21bc43640fd89aa140a079c0f301fa0082813c6b7050a0ed2812c4330dba0fba811c2850bd140862da85caa03f0d14171501d8b6a177a12ec25504ba008235ec6ab0d79) (ReplayFast.packedGroup 6 0x4a5e0a891b4a52b007413742a38fe61f4c151529382aa05141da5291807a0e2a947d287040e4a363e387a0a0fb00e483e528b80be0ed2943c4bb250d12ae2558094a51303140745287837a025226fc50709bd4a1602684b7036605fc941c0952062021a940c2e3126549fe2f786190c0d470e11a91c2a4fb0104033527ba4ce021a93cc13300cd49de2c78560a4eb43448dd52738e0a1e52938c2cf0111090612080eea4df4994819526d8976070c04c526b8db60fba934c1d52261499e8688478a4cb1e743c88088a4c703140c2886ea4c3121492fc2e50bb218ca92ec30f059121863fb8860a4b70fb40bb52598976437a92bc29300d1490625d9240a19f007c1364111890a433c819410d8222005c0865255859e0a6c89791a32239494e0ad822aa4a311641af524f90fa21442e5524d8392479a925c03d04da007c0855249831a05a2903c185240d491e8d18086a48b0b3c82591a3225d490e0ce84eb115549060e18094a47f13ac074523da06240ca91dc4eb08ed48e63ce8791011548de0d7843b045148d63bb877524671b64395523188661b74395522f8b7a17a2916c5cb10e61fe2915c75b0dfd48a644087cca44f029402b83b4a3db12f48f652258a8605aa911c53d0ac54886411921f8f32021a90ec78f010d486e2418477104a2062217c42f22fd48664138791010d485e35086fea42b015403b52138e321612908c3ef204a22b2907c0c50312059a091c123024e0082906d02f0129482e15b88f6a4131ef43d08094a40f03140b3520581c60192901c6e70c821832845c5c3211548062fd8566a3ff006c03b51fd8ae212228fdc055004147e637386410c1147de285848ca3eb471423c51f3892e11da8f8c15900f947be4298562a3db010482751eb85f618d28f4c86510f9479e0d1906ca3cb168c2c351e38c6e162c2ec91e189fe12228efc2f90151477629e883aa3b7016c17280aa846708cc01051d985ca472a8ebc54302d147563738566a3a7117c326835ea3a30674016808ca39f12bc2b250c78346431a8ddc4eb08f5053601e814ca37340b42a1816700221fd28c2c03b055a01d2896c453237544a60128086a24f1524452511b8082025287cc2d7225d43c60598305015109061208778a1bf010482450d780b64402869c05b0155431e068810aa11708c43e6503985d640ca80ec1c310de234e0038094919717bc1758626918b0aa415883b49187016c05248bf80821e3c8179048917b015489448b790be1bd2457c025207122b633691849157020486948a9810a446a453c08121f11df6018877c914b00b486b489f85ae44b243cc46d237121de35890c690df021486f48178d5e40723dac1850f69203635a908a8bc31abc2f045dd8d5e17722efc6af0bbd11de236847688f711b423d447988da11e21f4c36507d1140e358850281fb1ac407e46c38d561b0a35fc6ab0d7d1b0635586c08a0b1ac428247118d5a1c42389c6ad0e251c36356870c8e1f1ab4387448988de12220b5c08502d505a60428168890311bc240448788de121a242c46f0909059e04281668133020c04c437d86c60df21bfc36306fd0e0e1b183828127020c049409b8106026a04ac0830129120e2378482810f0204043408b8102022a046c08101191f6e40b87da8f83205c3e047b7902e1eda3fdc8b70ff51f2e45b87ca9017203440547bf901a1efa3d2c80d0f491fde45f87f68f5321bc3d4484d90de2132420c86f108108c644f823090e7227c43c4831913e20c2432c8c511491e9e46287a68eff23143bf485f918a230a428c8c510ed033646580cc8fb3232c3ec483990ca234a404c86510111dee457877a905322bc41447f5917a1fd23bcc8bd0ef120de45e885e8cc322b43304835915619823fdc8a70cc11fe645486608b7721cc2dd454f90a2153a258c83909611fde41b84b08feb20d425843998ff60e623e6c7f907311f2e3fb83988f571fd41cc42318f9a08c23d3c7cb046103363d380cc8f531eac066477f8f520332009c77f00251dee3bd80128ef31de40095033896e020c81950bd884643c2841c6b721051c8e35a87228e571ad439547258d6a1c92394c6b50e5103661b880d8871b0dac1c645eb8d6e17aa2f3c6b70bcd408e35b90228bd31adc2f445ed8d6e17b2288c6b90a2119ce33991268ec31d8485e51cd839202a2449c05b208d218e4498862a1af02040c280c521ae02328e5c2e120ed472602a814b0072471e2518076829b0ed40a683850211471640d8788a3870b8413651c184d21a9c8535129807644a217ec2fd076922564328894a37f0b8413551bd85c20be483b51bb88b246d204bc04d010611bc3c4879d104e019c0348095012e120c08d842104f240e28dcc03105ba17243be51b78db60b1a8dac05100a60ed28d9c5ef0c4d40e688e8067078a40e283dd07b053d46c644486068f1b20343c6407f89fe04bc29a407d80fa005403f51af894e46b63778564a07b011c88e42738732198481e87f484d709cc00c826a8623016418880a6a35707641da51a990ca0f7c404840c8ffb0e6440b87fca29b1dcc8a68774a34f0ed402c8307015542761058855a13a21528d2cebb1b9236ec0c18df69d773aec0bf81971da93aee78b818d1d75468e3c48791917e1e428d0cc85190e0ed28cfc701233b112c3738954a337138429d51998896)) (q (ReplayFast.packedGroup 6 0xeec1bf88690b3524fe02984a711a61e5482c8f6d1ece31bc49f91e71ce613ac837d3550acd24fe0e4893e98df3d9c6ef819d1ce6479c87f893f839a38c425d8f6a91a7377c018934b1ed9014e6ef80311eda014c3c7934a80a73d9c6ef80811eda31bc7b5853d268239cc236902f205a1fd449f8e3100a6479c762818d0386234c0b34053835e025402680411eca356405d84a10072014a49fcf6d1bbe02d487f893f014e02a400e81af03920b2476283df02d131be6ef8f6708da169c63792431ce641bc3c78825246e38c405a81d5014a161c461803f09fe120c7b25237904a169c7b38ddf246e161c27f850b26ba3d92837cddf269a41ba91bd02d205e06bc0e680951d8a001c639c18d0a86059a637c4950b4e377c0188f6d1ece31bc6ac84971eca142c8338587007e016c0d781cd1c620254762879d0f224d12637c5a718e631bc05d92c502b249a49af84d31eca01f47188f510c720a4c02682d701121e5c3c787e3205e0cd491b8094a6d706749a48563a0b6158a821cf6f20863d929a6c17b2686377a99fd3551ed941be7b39343268a065c762906f1e05410e28592128133026471849438a2e123a4a0c04d090924fe2f7830f1edd05b619887df0fba1e4481780890002024a029c127035e4dac718805307560e740b6893f056a01e401f80551eca12dc04a879d0f22377c9a481531ce524fe0b6812f024e014c21c9043035e4dac718936d1282134c2c686351bbe3dbc25e893e928319443278f711ede165425e8ddf127f065c10387c50f861e44817934d010d05b609380530862410c03b801d0591049e093811f00ed014e821936b1c6231cc637805300ee01e499f829307b23d441da902704fe12447b29375127e250c010847f128213740a981591ce60364781819302da23ea9bac04d035e12dc04a87a30fc60bac7b78633058618e432582cb066a3dc4225936d82b23c0a029d04318e631bc00e8053236a4db403e82b126e70b8c16153718db605ba821cc7318de10d4821933f00a2014c462936d00f9410e21a82e5035e4dac7188c7318de3d44821801b007e014c8da80930f3a1e447b6936d00fa0f346ef934905ae022c739817b02114dbe01892fea6db31cc6378148a08701dc8218078a6d731cc6379161009e029c21a84a500ee01e499f90438502410a9b4c07700f20a040a45367a0b215a29b2c7090afd4d8e3cc8896a6c30f6415c5103a20602329afc5a702b2129403e84d306a208a40eb81d111894d760268482a6b707342c353598dde159a907c543241d4d5e42c8566a6ab1bbc7ac480b9016217287fc17b1ece063487f8ec4a6a707240525351804a010486f8095223a019c2108117063209e4457534f8f2e1e8c044934d800202529a5d33d01114d26016819d010d4d1e0238482a68b06349a1c031010d4d06236803109d60674043878f0f261e543fa881d20b24806900847aa67f01dc03c811f11894cf616f8f58a677425413453398d0a1af299bc62d266b0a342f4533385020ad2998c021220a0a1c1da532f802a0074138532d86264cae0e980a8a6531a243605327884e45fa992c05b014d4c8e34683c107fe4322990cf210dce3c9a98fc055091e147403b531d9e863d1c3738f36a1571a1c09e90ab0d7d4c6e39a93198832113a98bc417089d4c56071813c82df05bc1f752db8db21c9a8a2c53d228941ee04181c30a924b6c04a50578f261e4440e905720f611e2989c02f26230b74044530f8002021a986c4390e554c2e8f485dea613013404a53078fea2214304507b808e1e24413806700d212141e2907aa083011c29e9040a60b1f5c3f652b7a56e41b2981c29f0b96214642887d4a603009497fc197010d051e0ad814707694bf69068786a5f712c482c8560a5f3068c83752f78ef61e4a97ac1d501494bce22f822aa5e306cc04a477f8efe1eaa977c047248f009492352eda0560222975c5430fed4ba60ea8588a5cf00b404452e583e60cc2971d02f0fb94b8625d81bd01314b7e81792cea5bb006c03d51218b82448296dc7a51075436601584b7092e446c86c8478a5971a9c96552d9819e0ed296bc00900d1412e24b802b2095414636d917e849f414412752d5804203dc13852d38f1a01a28fac1e30149412e82585c923e94b4601b85c908f54b3e02684b701294b36287848ea083150429f802b092e120c033811b08ee11e4241848509d216d482052cb84ca0e2a964c57d09fe123a963c2eb01314b1602a84a320cd413e25e904ea5871b9c2ca8568a5830ef435f52bf8b92480a95ec15d23194aee40f88230e0a1e3495d80e8a38b00d4023849723894aee003806688671b742198724a57321b441a5279808200d48e2d279238a48ea95bc43102ed48ee01a923aa56b017c2f4848ca51f06f42c8928ea567416425852b1a4464a1c3d2885ca55f189444a87a2a55b06cc88d52ab8b9240ea954c799011940ee2f7903a815f013c057414982ba05241da52a789721fd217ec0a505fa029a952c3cf07194a8e0b782c8a543007c061826f06e6039a8c6c30723190bf621a82fca447164491140af815e411a94fc7890f2244a294ec39d03d1491e0c8924724f1450e0aa9142a357015c02c83b48a9b07748d5454b8a961534279929b908220d283dc27b20f6205a94cc4d50a0613cc85b8846a413150c0d9920902cd) (ReplayFast.packedGroup 6 0x1e9404a53bfa10e18da9dec04f014d4eee831808aa7731bac20641c781aa071c0b953b7833245729dac18d02cd4ece82d808aa7631bbc2f79102a75f0d9420e87fc8bc309ec2da85e0a75b06ec88d53a3896e4e8a03fc7930f161e3c4128047096a019c03f8482a2eb02ec2d69174a75717bc2fb922ca4c30134817882524c241229d4c5430306059a9d3c1990b2214f48d653a5832a02328f4c5b50be647a486652c98a7a20dc8178591250e06f401f92c8a7472094817804d26ba02549d0c4ff18dd4e7e0238484a73b0b5c044456188ee21642b0539b814a08a402b8059220d4e66410888d0c094e5e2d584d2a43f159490f885ca72b02fc26953938cf6199c27e539183aa230a9c7c56301154c561dd9314a71b047407e44f78ab21a3427b528b80ba4a2a948c10d01a21a741e8929102154e2e9c483b105754e2603983d902bd4e1e7b5878ea70b0f14842538383163daa9bdc49f26f54e06023849700cd011602287f2a6ff007c00c810ea6fb458c171537b8a1614ca9bbc3830fd24dda9bcc4d509e54dde4599328a6eb3edc2238f42a6db05fc9a14a5180b6123a526ca4b149a11d4528535f87aa11929aac4751fb54d3600a9294a69742941c1533f8692119a99ec03d021e4c2600f826ea5fb13fc96cc4b726b94b060e1911aa4f70b6404652379206241423a89088b031604906c4390e51481e7188e3d0b92392a3dec04125fa01a20b5c0c5005a1ef40b551af9bc237b288ac571253143fe8128634871f040c1c750ed9c86070c7755043a36a008280ec03101113dde02090ed20910c26184830d07693dae816902f097640727b2c16f264e08a27b0c6b90d6614da7adc03124f53d4e09280208f7b1ef43ca808c871f1aa41c7495992b2378a7a6c2df05ba3d326f0cde11eee0b647a94de185a60b3c7ad42cd859a37826efcddf0b9238727a8c04101253b1621a84310591026e02684b70135376e16b82d105aa376a739c689258137663c188c698e300c486d847698db1adc35a8630984b01040344bb38316022a4acc2db1bb124fe01e81088efb11b43be48d386624b8c819486fa05e40ca434d26d10031eec43747fb984a40cc65a470d807a0434085836b25b115ce8da807a8aa7005c00a812c89171e3c044441b8a22122c29d413ba58a419c02d80c080a7014c7b04099808248343c740539bbe3d9c469879520b2014c78181970e1a02642c6859f0aca14f47b540999ece014c78180990b2a16447b88f6b083604ec7b7871922a2192c9098589086a14348af81e682773d9c0298f030b223dac2a9855111a61e3c6ef80811eda11b42f787f5096a04ec24f8f6488373d9c0298f03013216447b585951ee215cc20d8e3103be16242c387190a163dbc25a8f648ae73d9c0298f03013216447b585951ee2154c2a888d30f1e40bc6ef80811eda11b43fa88690bde1c647b7441b896e12f482140998e1a3d9c2a984eb1ce6138c2748ddf00a63c0c0cb88d30f2a41643c7902f0f2e2024446846b1eda31c463685650ae6129c257853d0a8615047b58ec501a224fc2e185ff0ff6198440087831eb2256476283df083605e40d781df0131106e20d83e892b3103c20683b7070524fe99e860a8e1b4cfc7b345738e1a11d42b984c1098625a2386cbb30992259a2b9c95909922e522a9cc711eda377c01888d30f26207423d85c30b8e3d9c2b9854118da14fc432887d0a863b1425784a700a63c0c0cb879520b2488c7b5878b0f1e20948178797112a167c3868f6f10d21c1c49f86e70bfa154c7b886230c4e09f42f090411ab243fc7a888cb1c62077c8b050ff8ca202f44b4493f8e1a3dbc6ef8f6700a63c0c0cb88d30f2a41649118f6b0b3e15cc257846d115612543cb888d1eda15a42ca8f7120de3d4432884d3127e02dc718506f85ae18f4304493f8e1a3dbc6ef8f6700a63c0c0cb88d30f2a41649118f6b0b3e31c47b680310f26207423d85c30b8e15cc2a08c6d0a7e219441784a708da22ac3c5878f104a40bc49f8f650936142c88d8c6f835e161a49fc4a718e231b482090331ab20bac05e8f5090d316242c281af03be142c71893091ec91c366ef8f6700a63c0c0cb88d30f2a41649118f6b0b3e31c47b680310f26207423d85c718da15cc2a085c30a7e1fec466846d115612543c7902f0e1a15a42ca8f710e32484c8a8864b0b12142c17284d301423d948198e308e1b183c2a08f6b0dce17f42a98f710e1a1c643258bb88ae7377c7b380531e06065c469879520b241bc7b6413b897a12d47188f650197016c833405391a61e5482c8ddf1eda3d9c02984a7127e3b140c6906f127e3b147b38ddf031a014c25388d30f1e40b42b981670196032400381691eda1e4c3d6881d0f2a41640f788691ce612a43c58797111a00c46388c6d09d2053c63785591eb20b7c1f1860b0b8611d443287b321fe356409d80bb094a23a287fc08100ce1ee41e2813c98df3d9c6ef8f6d11a61e5482c8053127e3b140c690fe8ae7377c7b38f6d11a61e5482c8053127e3b140c68c6f0ae643fe8d78f588ae716b40d78f6d1ece377c2ac85731ed6161c2858f65096a12dc7b78e31222a49a48788f711ab23d44320889e98df377c7b38f6d11a61e5482c8053127e3b140c684a720dd21a60c684a7006213ac8dd80c5240e4dac2b385c701de03a42b986e70dde))) (q (q (ReplayFast.packedGroup 6 0x4ebe9d7884e86670ccc86954b989c24cf2283c507242552de14b924ea96b0f7c20654b389aa4a6c9bc54b18bde1822a57c0dd0ef1493e2da924f0bbd52b61c2933ca957219443e88168c6f1ad435b830f0c6d52960a894a49e07172478154a987fe429206ac0d5004145c61b5836f04dd0a9e1b5836f0cd619f42e7826e83c70abc15383b4828702840f191710285529e08f83b4a94b0e1449f517785aa45daa51c021019e4632a50c4431bf1527e16a8df8a93b17bc8d84143828607a20f1c03b009e078c050949ca2e300ec02780a122e21532a4ac03b055e52528edc331035e476aa4ed1710769526e38c915ea933060c0158133018a48fa8c8c2d52321464e0ef919302f1525e23a8566900b1eb440253078bde18f498351ef8a7a16440c984eb23dd52561c28268a92722343055491a9220cd2885d3a70dde442aa48d0e90fbd488e0c99222a91f1c245c4522389d6488aa39c08528e5523621881e8a91710ac2305489833216449d3885522b9521e0ca8208a20b111c1044e53809e00ec88247b58f6a394c0c8819d1d7d394e3da8e531cb1433e00b90cea90b00fc92b916ea90706b4a3381a8a903416c04651f580ae47d2a3fc543031a159217ec05905f93eb618080a889271adc35c805b09253b6e76d818b03423bca76dcedb031a3eca75dc17b032a064475d8fad00da3a2278ecf1d03423ceaa3ec08d21a211da8c5c14b23155106a20923a825b015c0f1850d019e0514096547b9e6e067473454798d6e124aa3bc197244551d625a9346a8e715243fa547184d64cbc1a9833d014d51be1b8836d02ed201e0468807081551b61578074a8d7167c2c4433385ca0cca217c0ad228105c6163842f0585007e00f8170a8d30754054546781a205e2a32c6a70715489e87d9226a89f1ae409483b48287050c8c5424f832e3d6a01bc037049d4f8e0fb93e2a7630b7c9d8507b897641ea904c183241146e604291b88027020400954178d2a505a86ac18d21a905ae0c2816aa1570f24855531f89464c7a465c63d11954436040910ca89b00d4a27424b8052092aa06c2df28994d7625b935ca14b0ef485242498d1609229f6c5a927d94dee2cf937aa74b00949d24bb385be2eca7a6c2d71e99490e2369242819b0da406645bb88e616ea3d4c3690f5108c61b382308f4f0d9c3d351bb806a46ea9dac42b2819106620c93b4928312dc4a053ff883e4ffa994c3bd265146c68d88478871f0f3c1c754638d4643baa30c97f12ae1d1c4c0545f80aa128481b545d88960cc2a2dc63d0c4915f629e857c8c3f187c2bf54598b5a053c05f8222a6cb163c9b248ab85ba22aa81bc03b206d072e0d181cb2846109c11254578176450297bc36906ce00c497b934280270da41b38363005a067400980eea80b00eca025455807203449e48020a8a70da41b1802d033a03baa28c4a320f949d60189275269122ae1b38363005e0942382c46d1155004e3828012a89f0da41b184eb01dd092e1b38363049551361b2836303421bbc20752ab85a24aaa9b4c0b126d1512e2c8853d26d5512642e8799269140de05e9036a28300e48a0518582964612a23c03b206d4ef632793bca88b17648f08586a88706b447c5441a1a24742a1fc14900f5430602780ad218150f681892c0a87703d4010543980824a1aa1bc53d0ac950d605b8892a8671e1446086f4a51305f4944543188de14f425987f4a85f14f42b3542d89764b22127c24f08f14d7624b935ca78306f425d85910a7a4f02a15c17502f203440d65429893e509e2858534a84b12ec04a52d3a5a6208a9dec5ad09a54a9e29e92a6a40b4814129517f915a45fa9b4c04f22c24da49de540d84264d7a852d40d214a39caa11c0d102e108ce02f8232a84306740cd8d6ea83f14342c3541d85f6472aa0dc6d30de91bce34586d30bfa1bca8d2c693070106060c091a4a83315c49c6541781ca156c9bc41038d52040c952541584fa18648665413878e1afa124c40504920dfa361c3c70d854ff620f93fca82340ac045540f84f20a7aa06c68906fd502e1e594098d460e2a0d2c0ff0349501e3a98e72a80b0ab41365403886e1ca29dac7350d9b1b343884099813244a2313c4bd0c4d4c46018931121a24b421cbc39704a143562a193b521aa022aa00c4e108f54ffe36a8710a53f0094020929f00d14ff636a85750e214fd69fa81668f97012402587caa7f710ac23253f787a20e3208cc11927ed4fe61e8869d0715498625b9260900f201c3ca53f7822e03249fac4a70129429e3548107214d4fce87087d2a7e3127c2695369886a4da2865c03921954fbe1468314a7db1c740eb8588a7d71a6436553c1a78215f2433c7a510cd4fa60cb808aa7cf0cbc1df8330a4e300bc93853e58926145424853e380c607e45b353e185360b3c19a50358b2a40d2064c0c9022e059a022c04300894f7e28785e507694f768f682eb27b54efe9df82c8a58312ec96053dba5c60cba81ac19320694ee622293b8a7b30f6415953d787620aca74acfcd1d2a483c7724389879e0e22313c62720914f5605c91f0a7a70fac1605385a1be09e40208095004a019c08b842127094f461829324a79f01240db8094a79b054c03e53cb8d3a43ba8b7c01522dd189e3d188950c4d4f2600e85d309214f1e25a939ea78b00ec8e153c38942015424853c190ce) (ReplayFast.packedGroup 6 0x37424a87a7017e16b4269864f0c7200c4672815927aa0d44115817b011a1e5c44690051ece17bc2e4860699cb037424a87a7017e16b4269864f0c7236348028ce51ecd4a4669392f91a6d492e373924b0bde3dbc92bd2ed0c19492e373951c9edf17247b74ce5a25e17bc67251f189761fd209bc4b9026d43de373951692e71c044b950b1a52214ea672c5c921ed338600e8ce08f4f0b743de87a699c3006403b47bda83a014a3d3c2df05ba0b2c06e8495017e3ee47ac82350f4e35cc01d82ad255201f4134814b0d4e4a923d3c2271f7618ec2f78e37017e037424a80410b5a134c3808faf23961b9c172834112da25543a08626896312c40b2d0590acd04de37385ef010211b42c7853d254e4bec44284752a6903768588165044e0c5c01880bf01ba183c327835d026e51047d7819b011a16b49f884d31fd2129482b8d8c826f193c30780bf062e00c475a8ea521721ef4046879520b2451475585a727e2134c74e84a520ae349a06ec0bf21620594a97823d044e0c5c018924b01ba406c6708ce52a26368415684a523e1037692b94410f4e170406e863b2009037611e83170062037409b92a9855a4f123d3c03108f252744119531255104de6b9951f1b3d0376018808108da0104897927d0efa31c43c780dd026e170c0708779253e09dc3d387d5053d495e0188eb31d1618ec9d88ea4a497393c7148e4d2a4638da858c16505be3a2c9218fae97cb540c043460597ca2f841da4165aa5e089c0b28605283a42c28c2c031008244bc93e8c710f2604bc270878b24ae492a858c77d047a0c5c01885c12162406c6708ce52a2636841569519230942c62e090b10f7b1ba43de518581724612858c03d046a0b84018826d280a0a4c9a890b11b3d4d4601885ef2a2e18ec44791030f3244bca964605aa5e089c7278e370c0a507472647f78b5a43aa302c0310c764ec47234165aa5e089c16f950b1f760b7c018846d046a50747dc85ef097a18ec0b285c108f2208444686050f7b1b9c7d7416599123234165803d047a0204a02826d1ae60a4c9a8929f0f7a1fdc0d7816523ce3b5aa9ac5ef0c761812a99c19b1f5d42e685c8ea4aa633acc0cd8fb8aa5f38c4a95877caa5b35cc0d08d8caa57172402953518f121e749a8552985c20d6a6b8c53d1ae10536068814caa4f18ec9d8552585c20b1a82bc03120ad548e31d951f8bde547aa90c5a709a5547e374819b22055476018910eaa370e14945551985c245baa8bc63b2961527631d949caa2b066c0465057896e415a93ed12f234649f2a89d503225d541605c82ad23e153fe35986b50ee9089e11384a52a1138c616f82dd1eb10d7671494411c8d089e71894ff2a26117c05f86510b62089c1ae836185ba35621aecd8d0062356482a88230f3202340d08d72844f5414165836106ba0a4c1728226a9ff1944a7f5503897a01043c78793205e1e2c04a90492a06019aa7fd4ff1c614bb601892eca7bf1ddc3b986c90e364a2c24793df092153fea8994feaa234a2c83354ffaa220b7c165845f017e16c41b0835d05260b946b9822780824a7c88e817b0f0e089c81794feaa23544ca88845f0062510405f85b12a0a349ca0e8d9f0bde12f40a7822b045205ec0d181af011a34dc8dc878eaa23544c22f80bf0b623634a82c031225e01043c78793205e1e2c0338069025e0a4ca824e31aa2600c4a88920708f2208c3cc8e471c620b7404681a11c6d5446a89950b2a21544e24a95098ca25422a88d41d08be393405f86510b62542472385ef010211b4a208e292a224a9c72492f91c5a150c168849f1c855446018878f011a05ec875550fa8e634daa86c7992039542e16f8e368aaf02044108819104622343fa87990c16155c0465509817e541e2d884d2a76306849d845558aaa1fd28ecd1d921bd5416114835f1ea306bc1728f50aa07045c21088af85da22baa80c2e529ff06bc04954fd82aa13ec29d54fb832e4602900c4af0f2a41643c9881d240146063739180a9f31ab435786229a5734ac2758d90a9ef125c6cf54f59fde535477554b98b8252e2a79c197286f1644a1b54f1888610422a5c5430a954d66275853d26b1137e06784dea9df005408754ed833a1b9c88154eb892e40f2a74c4ff0a6d52bea578066a28700f48a154e7896651caa72c2370041538e1b5810ea8bb1904a2e45f78bee151c3fa54e1851a17b22a9c50d0aa5537e0fb83308c27184c2bd45d58d3e1752a6ec4db0a21418e831939ca9b744d46a754d985be3dd2a6bc3cb0769430601d90c0a9ab12e4a3954d389f60e1c08750dd8b5e4372a68c38502194c1e16a80850a864c1aa67c55908ed45fe164902522fd533635c86b50b15532e16a86ef0c1953261879468a98f1bbc0c78564a98b441c11254c3823603f2a36d025223149ae93582c8a75717d49d541578076055ca3654c18852118aa4cd44f25af1acc29c509d88761032820c5ef254d21c62c893a7033242723e0c7c110e11e36236882520821fd2168c5ef096a1fd201bc02b20aa1724168829b104600dc3c692d6a57700ac099923b09d6064c95d47afa4761ebca4c476d8eda119aa5fc2d5260f1bbc98354bd885a1ca227cc12f05264cf2069c4f901a5202e4058410a6cf4d9c40f41b5836a15242bf54bb9e6e48ec73444df81a207a2069c0d309bd0cce0d781f70665)) (q (ReplayFast.packedGroup 6 0x9de1a3833d058507061a28e4a819b2f941a28031062e033411e8cd119aa392c6ce9513283a405a08ac2770b724c0a066cbe501b60d14018846d0102334466a8e4b1eda367493e912f008204bc3c7879318e240bc816878b103a13846128479078a0a5411f86910b8a1de426c8115019a04f4943877f201e12dc2cf94291fe5033626c87b10f661fcc0668785216e07042a583e5249213ca8d8c59f217d1dfe95693ad0efd421608b8421210943c65ca874b16cd2f9687882d9068a00c418b8cd119aa392c7b6941d04d2405c6ce8be50342400a8c2c6eb0ad145c60bf8ef0a1e30d147db4ec39e720634761504383664ea27acc0c318e533ae0c68d36868b3d641a28031208633ac8789171032a02343c9881d08f2170495451719d1651047d750f1868a09a4675d0431eb200c46758195011a1e4c40e9091aa5611e2821cf5901ba410c8488e6928823cda848c34504d30b8413450439e3200c4781847910461e6404681a11e6d09a6156803b19da4aa411a8269292a1a9c2e7866f0cea05c416180d105ee410a7acc0dd068a0b7416f8f191eb24aa42e090f11eb5415e01c8079252e01f2425c94125b24b3c819827d219a212ca0c4f6785c20bdc1ad4303885a18d217fc2ff060535661b894e299db0dac1b7826899cf077c0524c578ca24e5a1b0c4a527990c0e18183b4868b0d848de83449633068469f478d85f254a21a2c361068a0374018846d0f1a3524688808918e21e5482c8d8d1ae64e9c6ca859f01121e3c412902f010250741708d9f0bde12f49d887f518ae15446c3849f1631315e81986191281314e0cb81911a451e3616f83451ae51b7606e8d4886c31b741a2803106c21e3482a88230f320234457c1951ae51e361a28d588dbb0d1436e44d7807a45c400e805721210d762cf84d2868b0d148de952e868b00c467680890f261e2c3c7902f10f20c5c1a284d706ba22bc020927d248e04c461a8c311d3a1e3482b48af9c524bbc721435d806202243c7902f18e213841ae804124fa4a1c923812f1d56167ca14478d808212f49d688af2091135e3c9881d01ba52ea1a2d52f006233b4044831701b600f41a284d7283a1e3226bc03101121e4c40e878b0f1e1df42e185c70b8231c462b85ef104a00c460e8c2109ae390a3c6cff520ae39321a2c03119da02243c9878b2a5e1df42e0803d068a507417082351c9a521496a9184868b33b4a97878d093e339c01e803101121e4c3c5877d0b82183c9e48c530b564fc47b3819706720d14a4292d51421314e307803101121e4c3c5877d0b8200f43cb888d18a5339e676952f006202243c9878b0efa170401e8797111a193c3288c5398a6315e020911d0526470a629ce4d1c6e1e9c727478d806221e406e831718ae314c7179513283a3d1226bc04709ae51d408d806689af2094040846d096a0b44a3a8ce70f1a135c9bc85f72535448e25394fa9edf0daca6b4e3185f60b22676cced237a507416f83171c6238dc7b78fb89c6338c416f90f1832e3eba7b7c5ef008221e4018808108da4bdc0438f5b0bfe3dba718c2df1c613dbe3cb88952a0612f4a7c4f018b42484a75cc71923d538c606e8f1899db0b7c675c8791eb1339e41293c70d5e209404085ef096a51d43c692988dbb037443c8d3a87c70dcc8df427387c609ca2abc3d708c90ce601e91c281bb0374948913f01ba02cc94893250aae125419c95092495155e06e8557252244fa2abc0dd0aae43c489181c9003a193c18282c922be1b741f745578672037405980311c62155c9489469014e02a402c81c903a633ac23c8f6f19b6337c80d8ce7244e19448ec4ceb8166208c3cc808d02f633ac22f85b12a12194491a8531045533ae0bd80b319d633b47809227030a11643fb8eb88aaf4a9406e8339006238c405992910152029c02c8ce703a651a499285ef23620d7c15c83db0aae16c491a4557806217bc2368f711fee401c23c84b50aad339e22f845919c6339c87d51cd86da0dbc16451b18c7219447b891b08673037405991cd092a4ef406e80af254a38c48e680dd01664d44a7b8339264a3fd29a8ce3101ba02cc8e685ef0c760ce4992946901520724a958607110a11b4a7a8497096a543c6ca433988d6125405985ad09a60ce4a9589329c6303748de8e30a39b037439680b3239a0c14188932d0c9e4c94a3492fb8c6618d42f592ed8cea1c9a0a6c1a3029947368e692a5a37a0372948c2f901b9473606e80b3006238c4948863b1ede401423c88230f3202340c682f9239a3bea948ce3100624a447b784791042223430686e90dce3eca948c0312a5652728ecc2ab06bd1e9e3749516844f02cc17c946881bb037424a80bf277a037424a91d9017e16b426986390f4e089c018901b27623eea925cda12403125c7fb51d98f4e089c8034f718b923dc2868d1d121a246ea672c1cd217d1e9e8ec86e701ba12546729505017e16b4269864f0c721e9c01892011b3e17bc09b94ed220636540c69290a403476437380bf01ba12542d684d30c721e9c8978797111a183423a91d90dce339405f80dd092a16b4269864f0c721e9c01880812a2e182425484af225e4d048e592011d660d040bd87f6a3b3037424a8ce52a0a02fc2d684d30c9e1e9c7b3d0051c8e363489784bd0f1e40bc8ec4ce5817e037424a85ad09a6193c31c87a72496) (ReplayFast.packedGroup 6 0x539aa69c03d29a5522e108948a919712f4465551387ae545a95bc0d1256d313e0ca8c4e883f1a54a8943e7883e0f9a4c4c195131139c60188e70aa4b08d4a92518b815a462a04bc4b7012d09060198240a3d3171c8f447b9810a1ee296ac03d25a94a8600b92a0aaa305b489f45818b02500c05450f1a1e22e62aa7d3f10c5718ac2c253c189d2493a987d09f26854b2696493c10f1e4c3aaa6c1df226d552e0268719022318d431882e50bb20442aa4c4bb010640bc3fa800b250d551e188932d244d494e22e9252aa8b17bc25c945a85a311bc1685503893e032a8dcc18d097a06cc8dc878f25fe00040019208a58f07841f59466a3ff4be4768506f8a262942713c5ef20dd2ec616e863b0bde540a5d7c4bd258d2eb605b80a696f31b9c3778fba96ef005c8ff4b7596ea2ddc5bc874b17612dde398873f16ed2dd65d68b750e6a2eba6f8ce251be218f4713554389d606742b191d0aa8306747e5553f9fb63dfc3208fdea933068493d53a1805e0222910d3a30f1d43b604d93a125b13d368768fee9bc33d346f0486f90de221276acb2b20e237ee5958dfa96a73b548388b2b16a53b5639b873f0e622e2a6fdc74b178d2cae3a8873b16552d4e39b872f170d2cae3a38bc4885f1cbc39c8b7e87f70cec1e994c082db02ec0ac84a50b5a01f4269816d07420f6c29d853909b60fec934804f085e144424884fd0cce4cda1fdc5ad094a02ec0ac807d02da0f6c29d84e107a608ac15e81af079a0abc269833d05020a4ca9f82e5062a192c31693c305c60fea585c0311da90fee235817b0e0248847028ddf16160fec6f18ddb1bf50fee5958b8307f62d6a595c401080a2d4a585cb0b16262cac1ff8df8a44318e4910803129323d34a958ed59daa0232a4cc0311bc202343c78793205e207423d92072776026c7c452219efe3f6c16b93baa18300c4910847a82db056405d84a500fa16b4269833d050254fc0b6933321820c5432594c082db056405d84a500fa16b4269833d050205b403b894b80760ad20b6c0bb02b216b48ba81af094a01f4269833d0c720a04a9f82e5009e014418a864b02da52641da416d92960b2c6718c1f18f23044645844502d954fe214843522e94f6e9ed9048a6670cf4999528f83264a3aa9ec4a1219554ee2c98709123248344b75539a8ee065c958885d000254de3cc92fea6b3067c9ac54af804e52baa9ac03108da02042a187f50f1e5092a98c2bf015154be2f7863d232154b60ef8588aa53053c0e0551f85ae4fa43cb8795111a41648fc84af29f5547681593e8a72302d49c8522d8b6e17ec367922c80ff138403f45bf804a0232144c2890b7e17aaa8cc1b3259d473e04587970f2a223482c91cf0c15528e11a94a2aa2f1da486154a98e8e52a2982c37f260a0a82a89c3bb01c60e0aa87c39f0bd152ae35785b52955542e5448a850e7229d2a82d5052a162df439f8bbcaa171cf43aa8b8caa0b1d443a78737170136ee6fb8dad031236ea4a1c72f12a9149e2938942aa071b9c88754f7814e10d4052547ba9ee51ec6e854f7a9ee38440c88ea4a9ef064c0cb8db2a52b00ec94a807a87cf1b541f35425831a021a26ec18b05a60232092c4dd024a0362494c04128492486494892306462482a7ac05b0921203e022880ea9c70b948e654d786de0db492e47eb8fd62332642c72b0edd313e0cb8c8493130684627494b86de0db416341f1929607e40f88a4e929726e40fa8988928f0db41b5894712960fd44aa54bba5c645da5a7c3ff07e62d3aa4ec4af0acd52168189342a52300cc9484e3186de0db471852dfa5be1e3a61ec36d06e206bc0d981791879520617282c8a2e30ab48b85457874e0e941cd83a90c0947ee1b7837123f5356601c81531ab1506e347941aa8a34e9c6fc4d719ae235ba19cc293067134be0ca817f1a5d50a6953878e8f4f0b7c3d3435985960d62418c8310ff1153e3fe854ea84f1bac2238756a30710ec8c153d385be3eba22dc45b0eed4f360ef80a89dab3b543c953c583be161a43ac78510ea17329dec8b526714bbe24b92eea75b077ca3353a985b637e22ddc54303064602117c22f0b754da687b8fd8a6a31b9ca9a5331a1a23632952c3c7053d4a6e05b9046a52f12949b4527b805e49ea584cf551c092aee5848abb048e2c7a7aac2df05ba3d52948c37b04a139c6017802d1ce10e5e0cd837b072e02328b8c03b19d93b5640e847a9d1b061476a4e59832e45c25f2cbe5033a3a3272ace550316068472c524b8e1225ba744c191032e06547444ebb832e3aea924c11f03d141fe336907e9f630154a284ef1a85a365a76cced9031606847784ed99db206347d851c1893e46c483381e125150bde156803b046a470495442ab85ee0a9615582a50769476617b93d29e373c6c0ca81a11e713c6e78d81971f6146fe02a84a1091d46de25284d2819b03341a28eb1210b490c8014f6da6620a2c1da423f8d22138c9d54115847e0452746c19b1f612f9674681a11d4d0386070847691d3015425094568eff16b425293948b8b06347b5454b8d9614ea26cd1b702e10f961e2804121be025413c9084868f00c40d09481052b1bac8a241c18b46509a066cbe5068a00c406680390382054c05e84a506c201dc00e803f00aa3fcc25b82951e860224474892f0f1e0d0c817894d03ee025214ac5ad272a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a3a93dca7714f2459e3978a7a9c3720142c58e1b019a3f6275ec21d12192c260bb81a5843206920bbc06d161203d407f8176961309141e78b0900da084c10c81749d1b452ca324e559b8637e40c78e109b7706540c58ebc987f06840c58c3e990f01b4643821322ce053c0c3c1871b7639540ce8e8c9b77061c6dd516782f605d2643c17b048a01b41e7818102ee03d4584c4a502bd28ee29682448d4f062c0d08eee848b0f3c353806d048a0d2c1a0914b07151a9e12286a722ce0d5407f810300da28ec7d18df91f5e2c2432893b49613508c76b818d246d28ee122916701fe03d40368177048a1a8c3539167070e01b407f810306aa0d2c51d814f030128ee51d8c87161223e28b3c341069601b48a58388a0af3a2c6fc819d1f5d321e076847514b52c265848fda94b7284c51e83f714d5091652d86a70206321c1c480ff01ea1a8c0369167043a0d3c1a4805320ae091252ecddf1c09091652e824514fa285c0768c03150109161228a1d142628642fe9354848b091450289ff0bfe4d5252ec9fd14ba09145085167990e0e240a78c87071203fc07a806d20ae296c35381030d46321c1c480ff22ce48dc7e58fa328763f6a8b3cc8700a6087c2c6843b025e55047e58fa31c0a3c940d0916724f555066438a5b0d4e0e2410f810300da03d407f923720af05dc0c048c5918a415a643ca5b0d4e0f3c1c38c8714b60e1caa084d2aaef06747495541879e08741a482f702bd321e10f8c8694b70f3c52d950b829e0e324b1c06d280924664b789630af22462a02c2e122954c9e7718fa3031638127d3c6b30d6a1dba7b3cf671f4e3eda7b3c6eb0dd23f32530d50b14c21d243988a7a94c32a2c3a78a7894b750147b34a5994b229842ac8a5a9ecf0f3caa0935f085201b41c593271ecd55069af842900da0f3c1c58343229550160369397079e50141c54a3b94c228ec1fb8a10a80b0cfc993c349229543be21590eea4fb1ad42168f6ea1df05dc0f347f1a84606020c3d0ef030e36a40c78db0830f061c3f850ef8336395286cc38d0cd20362867c19b1d210bd651f8a450e722922076ca8114820fdc50b406d884e03b41c483cf0716198c7b7823905ea01b40a7846085eb0f3c1b5928b0d7d01b621383cf01da0e2c3318f6f0cca08e417a93270712053c03682c3069231140f580ff20d9311602c80a680db109c0768389029e4d7c1e7838b0cca4c9c07f806d188a41b283fc8af1a813146012927c988b014c0d785a10712054ca0593f9020604bc328876f0b0614cc24a8c45005e03346bd8fdb1c7a3e8c16d927c988b33fc7028da71c16377c86c495f8abe15744af4c038c023eda076c3cf084e03b4230823505c2300c622907e98070f3c21380ed08c2300c62891bd03d5314621380ed26be31442d090ce98a30f3c21380ed08c231447b750cf884e03b41e78461046a4d7c35982e1280a1ad41c387030ca21dba643d2a902bd300e60183cf084e03b42308c51846a0b84622c2f50585300e1e784271ede41fc3319327071a43bc8364be585be1bbc8e74a6f900a33324f3c9e717f2302c0cc8c0293cf279c643819518a1279e0cb81a1188903b60a780ec900b20144f38a6f0af229ea4f3c5750ae229c2402c9e913ce15bc4f9440b80b20292076c21904260f3c1ef838d0cca4c9c86782cb04b60b840b980c3043a42cc10c821f020610ec09783732a822f94abb8e111bf200d4275819f01da201420555779b5a36c46da943b8dde258648789610ab625b25f2c03117ca50ec74590b9100d50ee01880c3025e50ec7ba939d0f261eb407684eb1f5d55061e7838d0d4e04bc7498e05005a4b9c3c987ad2a824a82a1dc19b100d2f967db8be5100d433e21383cf071a198c7b786a72876433c1409076a49f1864927543b842608641e7838d0cca05cc9935405879e0e340af86a728091afe080943a85070a0c35f53d787b24e2403993d6a70b00ac25d929f2486021c3c9878b0f1e40bc9c251c780aa05648e35537aa6e21723e4c85d0f92081a958c19325614516373914498df40bc6378094aaeb1e94a1c555ba0624a1a932c03124ca4a1a308c611273d499e0159267225d044602684b702215556980819722cd4f560de8baea25b096caaa46bf84fe00822a9c6850d7d0aa62e4955a84a713ac9b541d18b1e4daa05cc15927aa0ac415480b903ae0744a2792d7118902e69ea815901725334114912d08a601dc2a988c4849b1c7421a8588800b094c002824caae7014c7c7829b1b1955c62e48fcaa0eb199483a556f82ca222a781cf031e8555b60de81b31de955ae30d870f0c8e55a644e88ceaacf091c029556587560e741595219804a48644a055638c6a18c414685eaa2630724898556189fe4b2625d819725914d4e05a9352aabf50b43c793009ed705fc7b5878f26d90f9e3ff83e6a4c710ac23147bba4c61eec9604ce58b463392aaec5110a714d06040853d09764d02aadc2dd1615512e275944aa41f06bc9075559a84a06349c35557a10e0b22352c6a509fa19ec835487f90fe226aaaac3cd28111be680c8f711fbd1bde37b86550df148ce21b9232aaa71cfc5df50ad946e0c845445071889a42b47394b2b96a641c45958b889bc73edc6ed8de11bc5545e14d8052a4a716bc9294b538e0e2d4a217c73b085d506e1fa941aa9fb1b1ca7e54e788de) (ReplayFast.packedGroup 6 0x29dc076872d1d7a119a076c38b020210ac07f81a524fa01b40bb8071082629141e79409229627bc54685750daa44b4379821d267e1d944ef4071820601b493e810108560e2c07f81a5079e01c496580ed071a06c452089eb1506299c53f8a730aea281c48c41b1871a03b407f81a507160404215927d00da040c0dc81b105ea15e44b0916714ed06c6081838b01fe06941c681b103731a143488a688363040c03680f524fa0404209842b071603fc0d2807101da05dc1e792cb06320e341f3876d0c86040c0dc81b1071206fc4f74389820606fc5228a8b11a24ff20dfc6bd123222c452390e10d9906c65468a6d14922a3c4f98a0b0d561af41e3855906ca1b4c13c88b111761ffc3f9886d0b3206c41f441b98206245c402851f0fe209e41c48575151a29b452486ab0d7a0f1c2ac836511621fcc0dc81bf1d7d0e2608189e513de278c2ac86bd08ea22e44598873216e13dc27880db0cba0e2411e85cc8fe3282c2ba89d68edb040c03680f524fa0404209842b071603fc0d2807101da05dc1e792cb06320e341f3821d0e1f23fc47a86f3921a191648c891087cf0f3c5328a3f14f21a441f3864384b60ad21f3c9e914ee28041f38a7a8af32a3c48b8a7912322a2a1c6c0ed079e01c496580ff034a0e2c080842b075e05dc93e80f502060dac34e838d12ca441c0a985310a42162c4028fd31b2a3ffc52c9237092e03048698fee863328a44ed8a23146e28d45178a2d0d2215d439986cd1232233451988492832148451540ed879e01c496580ff034a0e2c080842b082605dc93e80f500da040c10f876d08ce1cb43b580ed063228a44ed8a37146628bc348864313ee504c45890e10d9a15e428e8a2a8c87096cab2807311f50c661e7810308264b2c07683191506299c53e8a7f217a281c4644319879e104c96580ed0d160c645428a4313da2a241f38a0504b65594039890a87cf1b4c1b2895e86330f3c20992cb01da0f9c18c8a4887cf1a2c209836506322a344f986ab07ce282c13c83c7282622c43f9811d0a3a29c21f3c25b2aca01cc48843198bfa186c85e88cf113a190a076ca47151e28d45408a8715161b5430d88c10e1d01c607f81a507160404215817724fa03d403680ed07ce28ec0388319043e1db4233872d0c8a287454385ff0de5191632286030de7452c8d74645943e286430d90bd0bfa55a432243198206296c34887f10632156437989d9143e283c2ba89191612286a379c6031f210c665238a8f122e24645848a8a80e301b40bb838b01fe069407a927d01da0f9c51d810314b601c416a82d3063a0c64379876d0fe2384c2ac8a09121e01cc83449198e722462379ca8707ee290a038c0ed020601b41c580ff034a03d493e817707ce296c3488a3b020210ac2098a1d13b2287c0388a6f0e5e1bcc50a876d143242f4460d3bd11991bce50e8a1f0e5e15d44fc43e782062c246dc8a1d1426287c5078a1b0da61cbc7dd83e7118240a43798a609b73452c6f14c87921e2444397890c92cb053c2334071a7f20f3c34e838d141a25944fa82570d7e01c415d49658642286447c8769043a119a076c0ff034a0e2c0bb80f500da03b44b24b09a2964fe24b2cf75079e3a345178a17063224244b28a0281db03fc0d2838b02ee01b41e78e8d01d929be5228a8b07ee286a530d13b142928ee5118a3507ee2832503c6870d1a2a2a4fcca1d143e286c36688c991921af24efca8d14662a1450383212ad51f5e35e88b1117243843eb93ff146e282c85682792549259603982ba92c7277c5248a450aea1c4446688b526721b0c520826113f125863a287331519257e13c86ad078e504c45887ff21c21fcc1f481bf0d99234646688d1116a21b435e85970ab229a248bca7913e215d454747f1947e50ec53c40ff82ee01b448b80ff0fe11db610f876c923b156423a8fca91eb241c47a85751221246635e88c927fd245e0bb806d020210aca1187f1a22e0e221c5c17b020210ac036838b0fe20404215806d02f6061a1c5c17b020210ac036814f030f05d40c3435b82f6257c4b042c59a6633ec0c58d6e84b33dd40d0818f1b71091648c8245123a15bc48b42458ae215d44b2410181ea0f3c080417781ea0f3c214810188c23dbc331950a81eb01b41228c8702ee2c2451d80f50a3e55ec8778587020210a412c927d14de3dba12ccb0902020d04122851f147601b40bb80f52af643bc2c390d90a62321c24a83cf050e1afcabe90b308be399c5308e1a8203091428f8a3b00da2c240bb80f52af643bc2c383cf21b214c4abc82590756258c1c4838b2816040435f814f0cca0a0c9af82c506961dbc829872a858b13041ad425980da5194036825906860b1212cd27d00da2c240bb80f52af643bc122851f1476321c40295790b0e4364298836b06b6333422a8f6f08a655f412c940b2a8155f61e786bf00420e2401d815eaaf301b4abc557ba1b201b417c80a72af30d2416250d980da54941e7838b0cc60a2c3328389029e502c12285310a3e05dc07a8a3b161201b486c834b2af20eac147805926be18cc877876f0b0e1caaabcc3cf0716198c86c834b28160914298851f14762c24643836b24fa11542c28a61276a2014809428b88520a2c7b750d980da007416340f5879e03d486c554194c2404a877c21321dd51961a582c4a8770fdc50a53558e72)) (q (ReplayFast.packedGroup 6 0x147c1c6826118f219f433585cf182200c41a2849517c2315424b8caf19824c043c98795103a41642bc8cc9274e322a2bcc36b20ce1664997952b2801147e28f8c78871b31e428f82cb18f20e342be8579182200ac0148345092a125c62a8caf011206c4660879509c2065c82c85991992557c8a28c1f19c602dc9cb45998cd60e6c8fb850b0b3e4dec3399213218515e61309456871b0b8463c43418bde12f441d426199460d043078c79071a19cc9e180bd015e00a460f8caf00a6334c0268c1104c2037462a9265069633222bad2610f1d0d061a08c7900520e2605e834b894a0d721a0c02918f21dfc63c834107120d2c63c438d98f20ab41c64389871231e465183a9015e0e940f5836d06e205e47188c271ed631021c4cc791c6231721a5ce3118290d067188cce85eb40c449442c180c6001215cc3a707360aec153407f96a63b545c7402980fe31e40148cd305ae304203fc02900fe098660882dd19a501fe01482cb06de0db403f826118e901fe01482cb06de0db403f82618582052e33e866b06d6173c135407f805201fc16e82df18c901fe5fd82db17fd00a6669807f04c219f433585cf073619ac03f865121860d0405783a706d651c415c814b0052338a0a5cb291582559c586402980fe0d0405783a707360daca3882b9074a19e40a586510e4a00a45968b0f2ace2b0a014c07f068202bc1d3839b06d651c415c80b705ea17bc31c87090e5e1ce4a2b836d06d6014c6088cc900522aec88191930b4e06021a0c2f500fe052c33e86790cd60e941cd85750ca219cc39290c3069645c42e88cd319c615f45938b2d1652188439d8b0506822c4a1a5ccd300fe098633586510cf21bf4645807f0cd619f42bc85d1069619441b6836b19c6014c3748261071115f61308052867b22fc89742c1867a0b022bcc2e100fd15d6669814b00fe19cc1d383a507360ea46518c1f0c0a304402080dd019a315424a849724ca32bc8fb8cc88a3f037460842f58296336a03fccd305ea052c2bc814b19b6147c17a857518223154aa885b118f20e9c1d2839b075232bc3028ca321f2130403f45798ce60fa22bacc11198231e431c93e90f2e1f8c1b7836d05920b948bb8c8a8a3f052c32944f78b2215f203fc025092e01fc63843e9893e53d21e3c025078e022217acc7907d20bd2209d12f205640ea1f4c14b0ce50bd60a583a7074a0e6c1d482f519b6307c30291ed0f3a1e448978c1085eb4f0c17a814b19b6307c65782eb00a6334c651886f25550bd61c6863902960a4c1cd83a7057619cc9e18c7919b6307c17a8cae87cf0bac25e93da878f468ca7543b3888a0cc21c5c2d10f1d0bd602684b705d64f6a130c5c91945052e3278c790716192c32794d70c720e9c1cd814b04c20a4c15a82f505260dbc1b682c905ca4eec4c48c4f18850bd61b7836d06e2305c5f98bf508960cd43ee82c9117a40bc1729033180d098631c94d70c9e192c1c5814b19a60dbc1b58261007609bc2e083b306de0db41b882c9117a0b9417a8c61197a3eeca5d903285eb0bd46418c4320664b8ca2e43b386de0db461482c905ca0bd460c42618c72192c1c58cd30c9e052c1b7836d18220ecc3cb87e319c63154a40945c8297334c0a58293071a338c60883b30f2e223413043b3a73a4e840188c6684c3330402992bf1945052e05d8cd3029630441308797273a4b9c0188c2a84c30dbc1b687e329020cba0a5c6790cd60e941cd836b06e200e40a5810902f61bec23183b3182e09845ff43b386de0db4a4093ba871b00ec153438b8c96535c31c838b19a6307ca2b836f06da304487c87970f1e2234817838d0952520486f438d8c12338c3748c8a8717193c63c438997062d6c1f88b6485fb545ca2b42f58dd21114443860c84c311144a3421f8b0610e409487270cee14420dfc421022e1fca0dcc96b12da1cbc4b741b18062436c23d41a588520cfc234417d885a1c9a081c7b5020637046d8817d1b99061e6de8e01031236ba0bbcfcd2ae23d72081c103214236aa081c193030636a2080c1011d2206447904101832e067473140ff9cb23b0a038c02d00e103d624b834481db0ecc17e4071833a4d2493980f080db03b407a83cf00e20eac230814f00da03d41e78071075611841098219030d03b61e780f500e20eac2308219043a040c48283cf01ea01c41d584610432087c07f86df01da118c396821d03de281c483890d0ab21af445d886d0b3903fe07680f500e201b41e783ab08c2087410984630432087c081890f0eba241c17a870e81db0f3c07a80710756118434e950a80e303fc0d2838b020210ac209817724fa03d40368103079e01c4a0490b3036206fc076865503720e243968765071a29fc13089de871b040c1c6865512c606e434389e514da299c9fe8261119a27fc45a86c2871b29943438a76871303d403890b3037e03b407f81a50716040c233821d05eb2414343890c837f1d8c4b240ed81ea01c40d890b30d4603fc0d2838b020210ac20983af02ee49f4036836b01da0bd439691070eca06fc1c6856b100a054c06090d307110e361e79409047a054c35e88b121c20aec3eb8a231492290c30d87128713144418cc6770e050bd607a8071036203b407f81a507160404215927d00da119c10e81bf920e23d432288fe8363087c3b3846681db0e2c07f81a501ea) (ReplayFast.packedGroup 6 0x2b7c4ae8073069e4e2a072cb9101ca298c06d838106f6257411e824327ae2b7c4c48f7484870d3c1a48adf04862c721c0c0e32a262e9c2978b9b0e922e442ac869507320dfc3c188c70842506c5b08601084e0e0458e44218dee37641bf43ef86fe190c8104399880a0fd458e8b61084e0e064b1896486ef036c1c14337843a2572124c65b0de1038e34c8b9d0d3a2d5c34d8b910d2e2ea433286c50d8e09244e280e316e60e0420283f5080e2c745b08a63084e05bc2328343155a07bc56f833b048e107a071c69d16ae09244e283bb0d362e4407186c506c61a645ce869717521ecc1ff93230fce1fbc3c190791082141428d8b9b0ab21d342e842498d8a1a745ab869b17221a5c5d4852f0a422e6c5c983ef155a5064427881504922dcc1db841707fe277c0fd844e84931a6c5c8869d16ae0fbc556869717521b142978b9b0ab214845c98683067644540728a632832211c3f4884d0ae2162c35883630d322e7419b8219168610841bb824907322c7413c864515bd0dde1bb8fb487df1b141f793b516e50fbe34d8b9107de047c34b8ba90d3a2d5c34c8b9d0d060edc1ff8685234a230412380db14c62b7c106938912b90fbe08f85211726135434b8ba90d8a14bc5cd85590d8e1a645ce869d16ae1a0c33586b30fde1fa43c188411022231ca0b937909e2298c06d820d02be018430d814904ea0fbc5a18337121a2dcc56f83b707fe152a1f7c61b0d8a1a745ab93b507de0edc5b9461b8d8a1a745ab8697175210ac2188b7316c2277ca0d43ef823e1b1434c8b9d0d3a2d5c34b8ba90cd61acc9da8b7307fe277c22686f71ee20c7c0f18ade87030cdc5a1869d16ae2ea434683d7138a038c1dd83810fce1fbc3c083ef13b62ab2282c9c50d1a138446d88dd172614d435884d5023603f428293790b1a1984259853d10c215fa1f7d0790d3a2d5c1dd83630cce0fbc30d8ba11736146c5c986b110ee06fc23e82750bd51ece84a8b57067606bc0fb87b317221a6c292851717362e4c2c5857113c62ea43a6901293c73ed41f890f516c11ece84a8b5707761a5498a87b30fd2432499183f117522d8434b90f48677045c08e89c50a422e4a19bd09516ae1acc21483d70d9a19ac34d869917220cdc56f833b050211a41da82b5028e07bc089823d083e271219bcb9d16ae0a4c123805304d60cdca6049df87ba14bc8408b9b0e9a2ea21a1c3d30686118a4edd3fb042a25724c4c46707ae1da42308ba708520c845a149658432451a4b1c34912b9113620a844c929704cc9bb487f8c32505443f8646928f0d3c4ae48ad8d361b3235bd1ab0155058e0b181f51d81152e349824726090fbe357827d037d0ebe34480df218a4ca2151c6b7051a0ed2141c631051a18d210fc289004107b69db8df882db105413c83bf054505662ca9184824f47b417584bd255d02e60ac80bb0b5a129448c807d01720af42698029024e0ebc8da8077007608a41a88ce102da4dca093c5ad094a02ec269815900fa02e41148351057a4f0c8e38285129502e625280bb02b201f42d680b91176134c4af9509024e00a4670891902da152c0f641278762252c09341ed99c201f40f19372817316b425280bb09a600a40ac8ce100fa24640b6812903da19a4333821f26e616b425280bb09a600a40ac807d0172193c28890232785087e094803b03c6471c0eb851083db12942d680bb043e0a0c26983ef0ed204a405d81590b5a08ac2528ce102da4a8c25280bb02b233840b6955103da152e4a382c887df02ec0ac85ad043e129426982830ed208ac3648029123207349f691b5228206aa141c4a5043e16b405d84d3025200a40ac8ce100fa2ddc48c816d0a76136c2a584fd0a2200e40e693ed0b060a0c883877120a20b2210fc1290b5a129405d84d300520564670807d16ee05b4365853b09b6152c10f851109fa02e40e680390506194c45683ef0591152e05d91c909f90ebe2d683ab074a0ebc1d6822921ba10b44af89630cd2136c2a549638b1214424afc53521ca14e24a3c427086245d248cc6b925ad245e24a85ad2729243614086bc921700c49ce490589c206c247fcbb5176e1d1c5bd48fba05e17bc3fa800b209d23d62f69083051e029a468c6b90d6e1232467c0dd1f6d23369ce9031209d06160c2819b1dad23265de8bbf0e8e2e02460c0e5070122fe08f8439204d22ee1ec83db0a7122e63cd877c916b109c21482c8913b0f2c1e9826e910f14f4373927690df0eac1ce82ba90db09e418f829e8cc31a2c36785b70cc1201629e86f48173168c05c47ff85ae40ec442888f205e1e64827800127391fc629e921e8faf15fc17287070c691ed61f581788f370b4c78c477f8d1648b2245c03109151db625d82eb0e1218a22f2d4f703d1124602f85e50921122e930848a8ecf0104612879b209d1d9609780708ebb14340f3470f85ba44ba37ec6ef243d1bd604191f08de723dc485832b12011b5601e94a28da7101c07285d08d9b0f5c86146c38cba00f49fc46bd886a529a342c68f07fe0dfa20fc41f211a4c5232dc6550cb613ca32ec69d27ed04ae0958f528c8b0d0c233464390e61fb230dc11703f24c5209fc11b027d174634683810fde1e0c42088c709e6196c37a45cf8352042a2cec38d1945166624b80cc8afb125c9cf438d871a334a2bcd42d0f1d147e24f8490871b))) (q (q (ReplayFast.packedGroup 6 0x1612370c5950dc21592509c705253e3d6c5099218946b0f1c6288a350f1d2a4e0d093b89523139c2778864951f112c2ca8208951b509497f8ec0951319dc33284fc8e1b06a426bc0d1004108de061914281f708dc01e84d729ca09bc35f80f701f61c32541d5171bd529fe01592d308f129f6539912e94f7405497c8efe94f334740d08d2294e70b7c16b8f7494e353646b342f785c20bda537d23d21f929b69d88f7494d31ba48b94a6783423eda532cfcb03423e8a531c19703223a9a521c197148529860d0819d031a3ed48ff8e8494b708d40914a5981a2450a524c71f0221291e2a194c6948329046e14a45802e4c222d7c5af25e5290e0ca8fb294834be46d94a3f8d62122251dd4450c6528d681783e4945f0b7416c8fb68c2311bc3fa88250c2128b68938e9294571e3c9a44a2983420a524f5c04d205e209482489eb259d288e3908634943f051c9cd4a1d9c8e02bc6c64801809a200250dc81924752856a0e8d148e1b534438641c7838e0532509c4e9296d283e4fc8f9d088e3dd2505c39f1ed9282639a897a940f1bbc89944818d5e1ac424049ff802e4b720acc19902b127e6221919893e70c8457f480b8332202ca1b49ef810a4baa4f5c1af05ca478a4f1c635014216224efc18d1d810bde17b835693b739a49218f36938b0074a4a480190024902326c64d1d71262ea0e8d3a9313175c29d43f78e320fda4b2c0250056372a4b1c1a123590da6317923286cf0d9c1b48778928f0a14844490d838612ec0c6928291bb1e6c80e48db91b62a4c54e8321154d236e46d8a9106462a6246dc31f06562a7a0f8c1f103f607dc0f9898a918f150c45448c1805611ea45fc7350e7625f2093c56b037a54ea078c5ef0c7a049a075c0f1000603aa451c04d096e4824001928490ef11d41a2486f8756124439540e38782038c451486d83d21ada42fc17f2472546200fc01f0591210e24f8a508ebf18847ee455d832e15721c0c6b90701119621683d70ebe1192420cf8f0c7a401241fcf8f200a18f480143af87760eba3d9c39b074a1eca41ecfef2022403c7ca8e491c2e0b5c40bc2eb0fdf00c493747d5809a0b5c932407380e64f62226c32308990d260fd9316867f0cfc1a447b3871a0c5c234478387860fc483847818db21a5c915476b85aa3d0a3b4c4a500f11d8e6ce8d730dde36321decf990b923dfa1cbc689072d0b367db8de1059a46ba1cbc3bd269639ca019c033072d1bde0f78eba881305fc20446f180564e0236dc3d9117d0efe1df886c8d0f1cfc3434685805a1a12121c6970485025e01280968287462c0a146d3a9fe4f7a363c4b72a951a762f791e8872f0b641cb4695805a53b226bc05909ad1a3e23692f68d0f18e46fd42f785c20bda342c2df2a4517de25c85f686930d24161468383863b0232fc25f08d5197621390ae885321ec40b430388520c0a1fcc46527f6109ca41418787f2061a32dc6a109f9195e32b8f7308963c4a32bc445088e3c1a322c39f20c9190e1db86848c3706bc941456f831a3b422aec1bd2505152e2a182d08a670134932451b804a3dda282c2d7206244ba27ac2df0dde023482d85668813003c004902d205e1022279c7150ee913c602982dd275110ae17d917e812b12cc02681bd012a4a348ae44219bd647b470f440983664fd2203c4072a663a92203c19d2171101629e838287f3061472b8e9087ef0a0c844863087cf13ac9b391ba879351242b343b9a6ae46ea1cccafb0ade2b9a1c1c58f243d0e063598532869f38d40668e3c86770eac38d85e8866f400c7e592ab20090a7e18786b684f318f416b83e705d600048314265aab643f2124c3d912190886214833f043b08748a3421b887618e41958920842b1b6c38140d580a203520dfc809081903961e490b501c904fe21584290151039634386c081c7045c20b87f281bf135409f883f09e901b607186cd01ca01b406f8f1880db1dac5cd806d138a07e4556842b12ba1da45d387631752039406f83d708c20d246018b1c81cb03944ae8349067e2c741c08763175210145ab91cb27f1039607280df00da27141eb846708c21dac2158b9b03f22ab2072c0df07ae0e043b18ba901ca2d5c1fa840516c22c74213896308c103961c087631752037c1eb93f901ca11842138b6107ee2c7412d8adf13123c32072c9470702197406d876b17361da45d3876317521cb456f895d06920cfc58e8b43081218040728a630faa429c85b885f17221a342ac824881cb01b44e283c5062e4fe411e940e81bf038c366806d138a257410a8aad022e08845cd821b14c607bc3b1876917522e9c2ae80df16ae4fe40728fae81bf0eec06f868f080e424a08fc27d249d039611e83f908122d8458e826504b62e7456f85fd0d160f1415f8b4304f20c8414f93030fa6195c32f81be80db0cdc2978b9b01ca2d5c9e5806d14c6047c0908aad0b162e4c2b881f50a522e442ad8f3481cb14bc5cd80e5069e2b7c19d876317521a3c39683b90a4214a45c98b9109aa156427985d10da620f442183f514c641e43c18b6128320e0c556823d048e05bc83a8b9c8677155c1a78adf077214bc5cd84290856109c5a18aad16c209e4294852106762e445c994190d624eba1c0c0e30d990d3e1eb895d00e60d3c437846081cb14a407180e504871d8c36640e581b60f5c5d480e50772) (ReplayFast.packedGroup 6 0xc407580e708ea003c0194dd99eea37647ce42db85b613ac0cf8e309bb745147dd49599bb62562832d2c703c53ab69628eac85ef0ab417b50639b82022a687cbdd1a1e2f6c6f18d249d8b06340ce8ec51a6d23ee81788faa0af018c46f5053884a43e26ddd36d036636ea828c14f045140a68ed8204a04f545c19746ad8d5a1abc3144613906e184a762d2f91a4110ae762842a8c2714f430992a69d87419c2858ec2a04333f406e8d96a02b062c69b409b85c2549483b902505ca16142c484ff035e026a7bbc8cf19ed3dce06e8d9c858b068c875418f858a06340c78cf69ee30c049954f6f85260f8a7b6c50b18dd3d9e78d93429eaf5074a954f53835e42fa79ac03d09ad3c76a0e8d52953b0b7c54e4d5185be3542781d41d1ea93bfea0e8ed68557470c15591ca9daf0b7416f8f569dab2c547ba464d8c9a3682761c03f18dd3afea3d81ad121d08ee11d82c29d7b27bc4134ebba272514275cc70723d52c5616f8b149caf388472b8e169d23016c287850b0bc93a3629e95489ccf01740a64e598a3a294272bc50b1e01395631e952f05d6223c3f291769c631bbc2e492d11c62208425794929c634d5c9684e1ba58a382a04dc09b25b12bfe0e18afe9bf71bbc3cb8795111a4164a4e91909bc7109465d4125917a0fac0924dd98dd21bac7c845638a8606342b19344839b07340c24dc185a60b5c7db457b85ae06c223fc47f0af5022616b8425011136ee8188bae9b732224a654db1a27a3edc16b8df4884b1e5c212878e9b5f198c33884fd1ec136a6169918f011534ee1ef8a92961f2c3c7db4695a73246ea0b2c19d0dce474434a8795095e059268ec3df14d11a8632d86a121752bfe0c690d500062bfa512c48f279228922e9c5d30041100e175863d05a61e743d190e90fc6389c201833093d712dc4f54c85a1fe4462614d577219e3e822b7c56f1f42062c76f456f834215ba415cc291909026e41587a50135345696f808a999f50f487c44258fc622548178424997b0c3ca36915e99770b5c973417f997605fc6dd8ed08e8f078c3a34cbb9b9636ec7894bb3a7061e3c5d94c8385ae527a63ac3c706421fba26dc53b09b614e242cd35910b248ea5dec46d177a47b2632c46d18c9319e1868b9a98cb2ef49ea4c298eee10b43b744db89b604aa47dcc2911f5318625d8b08989f068c11146f58f1e1e5437a9059188317eca174b09804a2c22615c6ef1f5530a64658577175d071e95b81c6984f545c67f4c198eee0da43ba4c17a04a445a603c2e322f92c560d093b312c52c1e583831f1629300e0de948897ff17bca144bfb8a7a065c2c8938e97e70cac208438b8a7a0e2a2f0d52f1f69109616b863d0bde0bac25e87ff04f2413c4659039175e4f9c312827b0bc2012421292289787171c27185f329552ef63d283408d1f1a3caa98b7e977712f49564a9f837a50e49468a9e97731e449b74b9d892632ea5cbc1951ee92e060ca8fa496532ca40ca930e92a3062c89442f585ea44ba4a2c6eb173924f64df806315ad10160d086eb08091a1ea828687127a1d4c3a08bc2927b1a1ca828b890e722e12490c5090919086e4908945043624f24a2c951063e2512553cb6d154e2d52511cb6d0e9a2e922d0c7290e460e7433290c28a0f168428343138626288a4bbc751172d1cf65c0873d12ee1ce44bd4b8192de25ac39b89688dc315043704a9385a62a4a534c2d514d129e6a108a7894871654a1343f983460fe209cc6890271252e5218f1c92871d245c0468f8e96250a14fd4d7053d03b61d380ec886b02043474143886a050a358c6b1296523ee04188fa8b9f00f42e743ef8d260fba0b6c31f02d904e609c894a8d3b1abc34e4ba98e5a3d9a14fc637053d1db631f876c8683020c1a040ed876203b25d0cf031e4924f6190893c973b068490f497d8e9e2dba4a9c1d523c903de07b81aa87970f2c135412b825614423a3c0550d72128c248943e8e871d1c3a1874b0ea225f23a1c9530e8625524fdc74913f52e6e2488b9391a22e4a5bdc90f120e1d344804979a12a1b2c135472f92ee25ec397897892ff2ee45db873516f51cf63a7873d12fd2e4e94592cd076928264a88a0912f11d1e4bc89770e8e25425c1c49117052df682b84071b66067c7084a25824a00824fdc74f0eaa2e2a4fbc9f714a6281418f8a3093ef27dc191832113f527de4fb832b144923fe47f8b7d17761d445bf4b7d8e961d243a18b7c97031d5439e8b8e92871cc43a48b80917f518445f894312a52e46111926304552d4e018947c92c349ec464c96126aa2a2a0a6c03d01a208cc0a6442f919210bc5dd873516f91ae635c94788d4f39543538ed7031a3eba560cf8f1bd63dfc5608e34965710e421a86348d0f54148398bb50e762dea03fcb5300fe2cac343874317192e0ea27928b091d2d960998041251d162e0eb87210b152cb65968ad091fb23f4484824711ed2d867d18fcb033e3a4a071c1f701c52d6e21c92da96af4e1c26e4b2d95de1cd45784b29837a065454f4b27a5f2347a58ec57925fd2c3e0cf8294961b0a4c0324b09808215722f2c5e501492c16061802095ff001c9414ae780aa54f256fc03909ad2b0e0178b0b04a213848bc43b989d60ee2560cecb1f2a2aee0c68aada70e4d12553c3ff17492a7e2c991048d0706f43414a9d805a545254cc5872146)) (q (ReplayFast.packedGroup 6 0x43942cf816d0c964e5c38c850722562cac2c482830c6a558c3188585025219f433382a3029213f47ae416da1fa1e5482c819102da3fa47c2d51f1fed05b67c2816d1f39439687e879520b23fa49118fee81cb13aca9c40d5832604945d580d521fa1e3c81784b7279e01343ca90590f8e1e5c41c819121ca28ec6328639200640642ca80e51f6d43960268265201d03560c890fd0f1e40bc026879520b203546328a3b0c72439427592c31f3a37ec7dd50e583de3e3c803844b099206b46db4a3b8b3e28ea06ac031250a013413290fd0f1e40bc0c8903305ca07bc7ca8ccd1dea33247ff951f24ea404c2e0952b0c9618d401d82350e3603540d681e313ee45641374ced81723d0a5d5c08f019a193c05e849519d905b627592c2800b17241bd841102da00120c9c12503251d5e05c8f36832736cc70e80b91ba234647088bab0b3e439431c864b1c16064c2758deb1c42165422586e72586216c429883913d61c1c3ab50e59c1638445d584a506962cac2cf912b032613ac51d8853258630447108f010e3214341419563076a05247afd3931ebb1b2429d4bab9c1613ac02692b11c2d1a865d586a1176d28ee02684b7205e20949679033035e0b9451d4d198c9e02f42528ced86961d1e62b872185f641748f582892aad0bfe16a844305331bbc2064125853235ec14c8d9d0e8e0a6409287211a4e54ac17f82dd26610bfe6a782ff1aa91c8609287470532127c06e87211a32345c6918ced26221e3c270942d1a4a142c2cf906726f614d402e8db587ba057a390c299062e414c3a380dd024a36d416e85c921a23514988931309c21e5c3e8864f093e23448f58f5d1b16142c2cf906726f61c8429a83dd25153d761328009252235ba6dacd5517eb54ac93a42998e8e0a648df84ff09424b1405c88ab9e4a3f4c9648fca8f9f3d7c9648f5c853346fc27f84a10e8e0a6496280b90a3b3d0c158d00f2592400a14cc1250e8e0ac48df84ff09424b1405c82991cd23aac9648ea4853302e4962952b00a60b748688f3726261e5c3e888ab0f1e40bc43c82dd21a211f428e8fff0936330c25d826525c220b49e7800900960ba43e782990fe5147616e90d11f1d0bfe275857a8563015435c91bf09420c5c05e864f04c2134c962850f18ae4c7c28e801900fa0ac417f95570c691d1e67f8e051b66128496280b91c2e37448758e10824b50745fa81251af6367424f8d6512161e3c817874720ce00fc6328d8d1a4e36b616b84eb1b42310632081648e8f349c6ca8d6512161e5482c878f08da36340ce84eb24ea31044024125a37e143c02a86b9007604948fd8746981b39f49648e5e98133e547868f6b1d953016aa791f697eb507467f803b00aa46fc35c8c0917ea143c60290e497eb12845fa92c5017236d470c90eb1ba52fd68df84a1017237ac5fa8c0d180643ac6d64c0d8a1e4b1402a86b9007630348724bf58a1e015435c803b17ea4392604c0550d7246fc01d850f18124392875d42d23dd43963a38125861a049488b50e39f26190480641c7807a071c02f84d6a1bb19d436c9562a1b738847ef92431d694366267896ca19f41648a250c98e1e014a862c08b26922c9c67550838f1e20943c8908324be250278ed4991e3942f6a4c905b12c542ee1848c849ea33d448a84de3896e420c92f857c8d3f1a7c84c49e1a3f23d1a4c1c1f11306378c4f050b98dde52d285bc7ad251142d62509214a167402470a890b1f9d378e0978203132d2cae39084c9098e2cac2c44cbb835206044804aa5837a50b43e193b693d333f46018cf692370c5c53982d519ed21560d98183830616ec42a8a8e922b3bbc7b58ffe8fd70df43f587129227246c489832b1229265e4cb8aa503fa27a2363c64b0d8d31962d2871922a254042c44a0b8c961c642d28772912f416c9f4487f90fe4782448c4a100aa515218ac0d1258e0c541d88a0a8fcb14f463246ad832200b417584bd0c7a0b5c65d88cd0fca1e4c00386ad0f5a039c1b18de28fcb224444b88950f221f949a792e5011540069ea9000a0a70e345e74ceda6de4d2468f4be1846a00f426b82e123b2234402e8ced17c20a92676c03d05c233b482950ad8f4e3f7a0b9c1ad02e5429e0ca82df0dd2440a851c1bd1a29354677192851f8128be5178d50a0a700f417082352292135c8ec951a994327bc3ce92f0993b0b4c2df4c99993232740448f7a993f328464f80891ef93da67da95271fb1232ea9786ef2add182617585ef0c7a232c30493e706624c6c8718418976317bca2d44478b22111a47dc4bd11f5049e396812681c7045c071466f805e2ec20c7c161031d03b61cf80ec824f183c09341439ca6050a07dc66f01f5071e0d181c69e9f32546488de31d1d2c36586826e98d355cc307883f18d200bc6358f8f059e4f72635cd611b1e2f645eb808898d33da47a78c6b18d2414c6aa50a1a6d23f527f3cfe711d2362a849cfe301ba3f7a846cfbd01ba3faa844c77524661dda841c79d104e43b283cd2190f1e40bc3fa861d21bd41d66ae8bcd17a202246be50739896311c79380891e0d41c630c84889aa335446ad506985be0232562c38d18091d6659e8ac506562cd2309c04d2066189c3cf870710524bf42c2444788da02049b786130f1d039622381590dd61d6410584eb01c9003e0cd800e9c6306cc941400f86f6) (q (ReplayFast.packedGroup 6 0x400c0c28ef91736051c275934924ea031445d85390f1e1e4c2e083d10f5a4d3412080528677062400980d5067601041ac9243248e3ce21acc11d1e86400c28590fd0f2a46c478087c7035e40d480c433b802638720c4c0131d62004c06a81891c3a403c842811d19ae334c80184eb0a7a4d249b5878f0b1e40bc80c92590c960b9431986350bc60cec38a86a083133874807804104ca3d0a08ec4971fe5004e00981890b4e07bc08e80d5005601046d980dd06b23a7424f850b19ca2344248858b1d4a39fc9ce8c331cb61e3c3ca81470a86063481790590382319427091d51d690d6601584b7092e39fc9ce82d7186230d451a4189823a004c06a8061011e167c0c4835901820ee43e48e9c8773023c1dc86c71cfe3a94734951f21b50ee603080c1092a134c7348e7f1d4a192ca8f8eb486b3023c066857f28f63a9424b93431d3a1e54285905923623c040d78eb5224602620c4cdb3023b06241ac80dd0026167c06a804100c20474275934924ea490c4c4878f0b8254ac24a902f18ca0ee42859067092223442c58015003a017415c83b5028e22ec29c83d104dd0ee67c388871fed04760c4835901ba004c2cf80d5005601041dc849f0a16419c24888d10b1633047c7928b028e4e7445d81c10a721e5c3c986a507a21f443c5934d02390ee606e8fe901ca3e3a1acc0d50312004c2cf804100c2023c1ac84eb269249d4921819d0f1e1e54a958495092e40bc82c8c650772142c8fb941d018218ac26943b99e5a4b0c7fb43598b3e0184047835901820ee43e4c49f0a1630121dcc0410772491c79b43b9892e3fa21acc59f0056023c18b80cd0c9e0e3424a849722560ecc7f4947b23ee419c2698b2b026643f4285928b23623c042c28795117606bc803862f0f8e026410382050eaa1d34254843b06b2440a0c4c01301aa167c3e48e1118a6127c285906709223394468858b1b8630442a181892516051c45d85350a721a9436483d11c424d343738ddf0771314e2cf89891c15310632793948f93004c2cf80d51c2213ac620856b1ba251ec09991b11cae06bc2ca87c92585310661b927913123cb261bc4971c15076e0ed941e96fb171c2e18a1a9313125c91d93a31031101e24b86f127461e1a009c013080e3aaa36ec54329f5101e00980d50056010425d8db31d4a1574486857f1cd239fc9ce82d7186230dc61a8c331cb61e5419e905905ca101c88c9385228a0fac1f684971d6a1a8474e457f81ba39a20a4ceb90afd004e23680d50082018404781490dba3ffc275934924ea490c0ce80130f2a171c2e1849520b2332c4c48f95110e404c3259397018207bc50d86ef1f69286e2b485670b36150429f92b893133ffc7ab9274910f0b5c62046dd9c2e052606a802b008212ec0a487bb04ca4d041d98f371f1e4e7416b80e51982331477787970f260cf47f487d110121e2c172811d222e101c7d783df07d60fb453490070d43192c2d6849f092226221d9c0dd1e6d052606a8e110dba0ecc3258148876713ac25d80411bd63884443885b10a6215c404902f103a41248dd82e51bbe445c6fc8b7d1a39052606a8e110d4216b436e84eb008237ac0a48e0b093e0ecc2488c11182612ec6fc935910a640bc82482e50c6a1c5438d8989828e2e6c22e86c913121b4a1d9c3b31c411b7635080bf0c9e12ec2d6939527e2125491d88591032209482e85d9273e37d2350cb651ba10ece32086e70b1e1a820a4c49724c2286a092c2d50765047616b802b2a56545c02992050af50396015939d0f261e2c3c78825205e0b5c0208083096e1fbc967935d05d20b9c08e802b08da0d9c41282d7092e49141e3926718e21204a57829d2115035606a8d7b01aa367406a81250292039436e8d8705ae1fbc1728d271b1a45446d646dd81aa04946c380e5029203546938c530dba3592629d0fd0f1e35944c5c64f147503960a480d501ca349c018939d02db11b46ca816d1b190596a8f8d9a81cb052406a812502ca34846af8d8501ba350c0728d8282cb359402684b7006203740b28d251a2e06f4629928282cb037402681651a8a13ac0ce82a9131505961328d94829333fc06ac0d51fb6049406a8165029202e479241499c0a12946768c93192e3de47478fbd2692547c3c78fc7205e20dc2d5864b272e1f5c0a48fbe99db07bc080804d19da3dfc16b808b0f1e40bc51d8c65099206b468cca0f1b6d33b602681ef0202064c16b808b1a2a1e5c3c781bd101240bc7e4903305ca1bd67da91190c63110c85c41939cee09947be4165824a346206ac125032603540b286308a0f221c23a920282cb059437a8e9c82932cac38c8507226e3c04141944f02921b243b78bab8cb614ea3ebc4bb037a164429e87d725c11bd6758804d0dea39fc485878f205e319475a951f1d491bd6018867d05ae14cc755467d809a12dc73d855d1cf905960b28631817239a20b2c08f019a125432780bd02ca3a7c74c936f032e315c1a587951d46433c74d4165806212dc02680bd0c9e0d2c752855d1d5503560c9812501aa059405c8f2c82db06740b6416599da2eac31880b9009a3c3448582d70f1e40bc51d8c650c723d1c79b84eb02c918c65d580b928f602e4318890b08da3cdc79f816d89d605b493a463188da3c24785819d09d649d49a4816d8a7a1bd206ac12503262eac06a8ff3094a) (ReplayFast.packedGroup 6 0x354a1a1c08f29c61fea166d4390fae360a11bcf271faa3f345848d7c841f44bc83f808a838f3c7c7df8fbd18c235d2092c17b0223138486040958026025408881250307127c83380150036053c2d6850b0a72101c8d88f01041e42540844125824a025405c81830c9e071a0c1c125012a02e40c181c785c60adc1fb846b0382297455e41c192b20b320c1c125012a04442d680b9272a125467f8e051bbe00ac23c8819103620946f18e0a824b044404a85ad0026053c092864b0306127c28581c123ee419c29c895f09f6426484a934c830704943258639283a004c04a811125f216b470582351c3a37ac6fc86a71c420b5422288d305ca0b241ef902514d227ac4014125a83a004c01e8111012a16b405c814f2256049424f850b038247dc833858b0a7213ec84c82b92a220f441ed937d22dd0496a0e8013012a044470292f90ae2382c70e8c8505ca125c51d86c70fba37ac6fc8e210c820492088ce1d1c0a060c04a80b902220b8c4ac846b056e377c1fb8abc8223060c04a85ad0172004c0a7803d057238442b880411c2e08d4088849f1bd637e437782d5038e192c3808e21088a163c5bf89cb164a2e6445a834300c62bba0e3c49f11a208d40e38c850d4e370c172830d09ca21a45cd84e1046d04460098e11007a0ae470584971bd637e437781110c961c04710858f21b22e62088cdf905aa1bbc6078c13092e08d40158041007a11b493081110f0e200c40c8c2508f211dc14982970b821384271933d218e0dcc1c28c850d4e370c184862f0822070c83d812306561a745594571817233fa272c4bb0a7a41243ce91390acd0fde6138dea830702542d68013017e193c9f88149829e0bec8f5905d0e420a242d787150592068c7b24095812a3812085c70108ce3e74507917a812b042c04a808f0306018406083f70292374404780610182101c70584970d8e06a40c08d18880f167c3e443f780c2377c23582b71506249a0a4c0950b3e44ac085818300c2004c01e82b907f215fc7058e1d1ba2023c708806101821b1c6f581491c41060e70e809502160fdc203864b1ba238446f58dc30366060a203ccff011e0d2c59584e51ba24b146f584071b7e382442a8e0e880f28ec20344e59e021d7489b43f79c3a3744009809502160fdc6ef846b12b20b8c272864b08ce283c58944e58b3e2c7c047893301824b140a989a503f207fc1018a9b142e2c4c233948b07ae1c648aa876e87ef0254047801302160fdc325870108ce139467d8cf50182467468244e58052167c89581db099241941b043f7812a042c047859f07ee386c06093f119f10fde04a80131c2228ec67f885308fa00f42cf912b01a212940a9834b165608d456f806f054e15cca529143070a05ec270916325860fdc71041ed82a600f40f1907d138a15ca085c09503da042c6e8808f0c9e079c32784e51c15079e2cf849f27e2419c595805d03ce46c2272c49714761b1c203c85309ca3842085c09503da374470e8013062e0e342cf912b07f2042c70543f98b3e034c24f85708217004c18b838d0b3e193c895857f01a200ac0208a491476101c3638787103204bc034905508f211dc70882931c42014c2e084e1267a165401e91430216425484d83f911fd15fe2cf80d3092a125c70585718a1647048fb858529fa178c8b641ed812a193c1c48cfe812b374404a8e168293119c8cf4095812a50e43d087c7037a05246f58e110b2207b20a4ce1728721e8443181bd0976193c0a444e59b8638742dd8e20831311b48ee41499c2214f42c88148812b062404a8d0119e633d44f48cfa812b02546e841838306388204ac4a509ca384c6f68e190b223edc0cc8aa5012a3832272ce171c2213946018df889cb06f425d8f75274e214c817883709ee13fc8df92cf1bcd062632781891a0233f46798cfb037a164429e84e510a64e9c67b44e5897620dc0a441898c9e004c252803902a602f49cb90b50e4104063bf943681ab023c2cc40279b164a1c6a2401380263f6c0098e93020203542bf80270312004c02085a30ae218ac3c7902f09ca3f0424f850b11a21244632858b1efe328c7e58fdf028e221c27081c089cb009c315878f104a40bc3cb888d0ad60104307808308de28ec81992cf06ce192c25b8f7f194a3f2c7ef82d705ce221c8fc920309ca13b42f885f3106a1fe44268881271a4334244462ba6924e747bd45718b4602fc32784d327e2125431543ed835e12aa080c18901aa0184047859f020203043e4801302023c942bf801319da3f02080c57f01aa009c00981890202021c3ca90590f1e40bc020864f14763f0463291b1035e02642538f251f9646047ef418980263a4c0098fd303120354009857f14561eec25d80411efe328c6538fcb1dc643e416b853d033a1e3c3ca833d0132209482c82e5228a3f7c7d191190c96258c1f583ed0c6615c435085d909123f02515c5ad0026035405f864f27e24e5424a8c291e064a7c14984bb225e0cf43c7879505ca498482c91d3211a45147e3462b9f823f2c9308a2a8aff004c7024189802606247e980d5002601041328f24831303540098188877317648fe8b1486b34514774433b9f9250e479041899c06372c5b28e008027004c75881890026035419d8359210a38721acc5a708da01040418495023a124466b8cd30a1633948338e1d0b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe40e381b31e3222f40d0810a8367054c01c81970365071e01c8f371f5e06540d9c8bd021754ac5618052803f007c04a800309464b14539901d0f1e3e3c04bcf0d285a3e5200fc003002602f45734003812e3f0404a8097003e3f6c08580b90026053c2d681b31f960b5c25b864b0c72183c6bd8fdf004a43e419e86e7221e1e5c3c7879505ca12bc446902f104a416490181c71dc60634001947f0ace3f4c270884b13d6125438f853b212a4dfc08684c91eca0b220e3d2f91fa63e8c53282948367193c7bf410b803e192c32780971fb602547bf8fcb1e4a547c7ef4003831a013448680031001025e00f8639012a025c327864b021602e47f98f8700624e743c7902f0f2e202444682d71b0e3fdc7f4804124061b9ca95889f20920b9488b8d3b1f51042e00f8097012a004c327864b02163fec7c48f2f1fd6070c22581970b2a1e5c3ca88090f8e08240d781b31dda519c1ef8db127723eda085c64b0c9e15d204bc01f012e004c04a810b25f2193c05c864b0c1e071c7cc86c7200636741b88ef8838f004c97c8639012a183c01886f505320b5c9ce84970f2e1e546d08d8d1a6e33ac44690590dce150c112410b8c9e02e4325860f02161b1c0f7900319aa33448078d9d14ce4e12085c0b90c7200c437a829905ae4e7424b87970f2a36846ca8d8d111a41642834097803e192c32780950c72183c08581c70b3e025c3ae8f988d8f125c6ce40978d8e0a6443c8f0d18ee31ec6b28f8f1772025a363c4971a9236846b2951f1b19071e04a864f0c96013401886390c1e1b1c0e3811903860a643c78497205e0ee46a4410b803e0254390864b0b3e193c04a810b0e8e1d7631c900320323d0c0e187970f1e27ac41c870714863eda3a3c013012a18e4327864b094a167c08581531232013425b803108da00a406d808305ae4e743f787970f1e0b9c3f1902f104a0d9c96781af0992161c8ab941f06c213fc14981e309120cd4235952b0d5e038c476410b9f323e747c78f0d0dce042a390c64f0c96013425b8031059a046416b939d038e1e3c81783b91e7e122e7a383471e310ee6a8f928720250dc6922818d14250a6602684b7006211b404182d7273a31c43be87ef0f1e1a442e182e7104a0d9c24092d912821354866869d10fa443c3fa86d110c9083e7928fcb260235ea0e1d36f11b9052679b8fff200e2ca47d74119809a12dc7868f8f0aba3e5200fc1491946070c0a4809500260e3418b820f003e046465a41c3812a05241b58371002600e40a98261021205ec0e18ca9192602e416b8d15187a31220e1c26126861e3c05c902f06860b5c6578c55147614cc664414983863f040e18fdb02920a6404a81c307720b5c2458a3b0f1e43e48628d76891702540a4829903860ee402680131f9635ec7e9802521f224343c78ee3205e4b3c20fc1af23cd05260a481c31efd0ee605c82998386052404a82991e4e3f0c7e68f81032e0ee451d878f20c50ee604a8fcd1e4e065c7c08fd5037a370468a429983863f0414c81c3012a0b5c04a8f251f96065c9f48d150f1e06f451d8fd2853302540a481c31ef63c1c14c8a3b0f1e29cc9f44299812a3c1c7bd81971efa29cc85141c38292025400983b9041e007c7f981199f32367424b8dc10915007e0e185ad029e07bc06d8cb1195a361c7f48f87008243e416b87970f1e1e4c3ca888d101240bc816878b20b2007c97c8eeb0a86063414c887918e2314488e811907ca3ea420f84a90dde2fcc88642998082319490086e7044b525c901401f9f0e361c87c878f205e1e5c40482d71fde1c8417a9259034606bc1728225003e3ea421d83df03420a62390c08f1b0e3e1c7f78f4d05ae0bd20e1c6f505ae242c3c7902f14764b3c24581af092e36540e191e71a6d1bd663d8c771aca125c43c80970f2229f2107c095041e3fcc04a86c714761e3c7b346c7809a12dc315c0310599178e7cb8f911ace2c24787420f841e3cb46c38f870aea010487c82d70f1e49948178fef1ea244da2bfca7320390fde7ca8f0d161235921dcc0b9012a05241dc8ff307720fdc2cf834b165615d438c91372426558c141867522a6513c8a683d70edd15d67968fe91f0a3e1a2b8c837205e1f5a1fbcf2d1fde3fa47d48c031f0d0ee601884b7009a083c78d93430f1e28ec166d003201e15747a1420f94e6083c80e8a3b0f1d083e539804d096e00c40e3901d0f2e1e3c404902f104a4b3c81982e5041e3c6479f853d077218ca107ca73009a12dc2ae81970dea3e520e3cf8f1ffe1f5479b4149812a023c0e3820f1f82071c16685ad272a12540478095041e05246be8fcd1f6e00940d09261243905260e382cd0b5a02fc9ca84950026023c04a820f1e060fdc6bb8d6b0292420c78e43f78aea44ba166c0b9038d083e48b80cc838f02540e382cd041e0fdc3c78a3b1f810fde2b8941d1eaa0fda2b8cf271afa4c047e642cd838e025404780cd041e0b342c58fe91e5a065c77f901d0f1e40bc6c38fa900823194a0e8ff72a5616545f242cd811e03344c584970f1e35249b78d8c841f0e240e3c0950ae20b340e384b7046e3c0c107878f205e4b3c7e981bd1e490b3604780cd0afe162c77f82cc8b1704746c4457f892e36746a48d951ae60b7c29942cda03a1e3c81788371fde0b347964571894a02f43a344e5832e277a1fbd313225e) (ReplayFast.packedGroup 6 0x3849a140978172025c6bd4383833a0f220a0cc6b0006364204bc08f000602e40a0831701ba16740668bed092a16b4a8486c71b12363c04b8d972362142c83391f703ae1614406928a812f13ac06d856b0a7a025a0a0c0b90282359215cca9d0f2a41640cd84eb268249d43778b7c828302e41c181ef005a05049ce82d70f2e1e3c44687e3112a31ac47d952f0c1105061c180b9028236246e08816828316b41c180b903de0ae46e0849f17d62f9c17584bd08da00b4041901d0f2e1e3c3c987e3112a40bc3d6833127ce41245d784170f9600fc003804b0092204c28f90670f561fcc2ec8d970f62189431485f70eda05042fa93191522066c07443b9a90a40e21c1c0b906e3000c6cf42b9805a036c00182b919b2368c5f88d691b2234ac9ce93410c8215ec0ce87950bfa171c2e1905914350ae623e846d005a12f4635934909d6490c0ce878f0f2640bc3d6849b10661edc15c92832092413c0d78615217e20146b142b9800e012407480ef0776050214dcf13017235aa14ac1a10df908dea979109140d08b6834905b148d081e31e8331083246ca0e8c63d2a5e110ca4841b385360b3c9f086150659060e2c9842e812f34a46d281d11b2d025629e819d0dce0e0a00fc1af0131004e04184bb2aea0622001c0130006007c0c18097003e025400981b3008200941038fd51f9a12ec4868ee523ce06bc7db81a10131081e04b8fd3040e02540d980250082007c2d68003093e310404b822d121a3b8a116cf7b199e3b7a103c1b30026007c2d68003093e310404a809714fa1e3c8178fd3083e24a20d9c013003e16b4001849f1882025447480971af235f46ae8d7709760b5c0d98aff1a6106ce4748d770a7a16b424f8d7d179e23440a781a301a2072c92d8d6b0d422c542c78d80812f004c00f80030306025a0a6d2c5007a0ae428585a3029e54a48fb85392a2213ec84c90f30d920f449be8978812f025400f80030026025c06f814d200601040188ef9121a403a0a6c14d040e33220a6c095012e06cc485879520b21e3c8178797101222340a680130006007c24f85ad1882037c468814f040e3bd40c685431f6a1bbc2b384e10a6a14ec287822d223232141ef864b1526404a116c2d705ca0c2486f86c9095247e48094207812a025c0d9890b0f2a41643c7902f029a004c001801f093e16b462080df008200c4486925905ca1a9c64291450c963bf20d9c013012a000c00f808f093e16b4620809701be2b020a6c013012a000c00f809701be0534485878f205e3ffc9608eee829b004c04a8003003e127c2d68c41012e037c7648f8d17663dd206fc49f0b5a310446888e9029e068c0e5946f17360e840a682e31bc242c427081b12a56400c7db82b700a63e640d0829b13e9025e009801f000623a404a809701be365c6c78d3919d62ab206fc013012a000c00f88e91b2a025c474849f0b5a31040d980df12161e3c2e28d36836723a423e8d331fce2ecc6b740df9ac634b455d8d60812f127c2d68c4109222344474814f0346072c04b946f1736365c6c78d67074205346ad92710f2a41647db8a291b4a192c88386a10d9213ca04bc1a328de037c2d6814f0396068c24f88d117360e840a6952b012e15ea06fc5ad029e072c0d1849f188223444748c7917360e840a68d4f2622025e27090c7021a1b0c29d401f8006023c00f80df012e030420340978006037c04b8013011e127c32788d103ce328c1fc40df812a007c04b80df1faa12ec11b40df812a025c06f8003003e023c06081b3093e08b40e382071e463df4a8f8fd8840f025404b80df0006007c04780c10366127c103822d9ef60cec2828fcc836735746a0849f038e35dc6be951f1b01037e04b8fd3012a06cc001809701be127c103d55f1e4906ce06f8097012a007c19d879d0f223f2425d82371e0644ba06fc095003e025c001801301b635046bc849f037a35dc0cb85912a724b24a1687c310a60824103943707821a3406f41659ace363c6a58d970af2070a09dc1b31a89025e0098003011e025408580970276059425d80410c550596047810b201d04ee0098003011e02540858097003e363c6a5849f26de3bc43c7410b893e2344203813b062e193c1c683f903cd025e001849f003e023c04a810b0182071c0b280971e6e3cfc78682d70915025e020849f038e08b49b7878f205e0ee404b422d808229cc9328ffe82cb000c24f801f011e025408580c1038e059469e8d451a8e353416b83471a7d0596001849f012a36349b7878f285a05946b141c78c964e5a0d9cd8b1ed634ca085c317071a02543278003093e124446880310026042c1d98f3f0a7a3c6416f81a120d21bbc58a83470f2a16347a3905923d650bc38d84e117364a4c7ae410b862e0e34001849f11a2025432783450922004c08581b3032e557c0e390130b5647aca0e871b2a562e6c94990c1044b1b248cd41c7a6de1e5482c81970b2a4b0c23a8be51f6906ce7ff81bd27a60bd2085c0950c9e007c085936f0f1e15c46ca410b9b1a007e00f8003237e13fc04a84a3258a22aa00fc003012a007c8df84ff09464b1428e401f8006004c04a801f0216242c3c792c5038e06cc76085c51e7d06ce485878f205a1e5c3e882d709464b14a168ef52086102406181b2838f245479b410b85ae242c3cb805515be08b406887d102a6)) (q (ReplayFast.packedGroup 6 0x3cb4792859902b104d604880051a92001409a809100063d1209ac005012204d40accf0d1e5a03847924135812200140078f471e861a1478c40e18f36205a007c4a5001d025641b902f097a0252063c5ef05be4132007c0bd18ad00160028407018e003c00280e1017a129462b8135005a01341328fc91ed23f5209ac00f01c202f400280c7094a315c02684b700060644048802d0b3e4a0c0d78589086650ac6a840e1800a35ec0638005005a013425b81910122083c7e5878f0aba40bc41280991fa640cc0d7859f0b0e13fc7d184890c324ec47ed40c7800a3f02007c00501b6038400780c71ef1003e0708005001e04d47bd8d7720721e743c8819b1f4104d6026802d25fe1e3c817904f1efd003e026846f097a064401680db0106018400792ff25061e3c0d781b7037640bc4128367209e40cc160819305da167c2c393a309fe122430e85db093a1fd4416853f0a821fcc3c2813509da0de4038400f801e3dea070c003000a3f72063cf4f1f85003e1758a6e800b073497780c7001e00146c68bf51b39001604780cd092a43f43c7902f259e06ec8198825096e01341608265032210d49e7802d250a4bbc3c9881d0f5a1e5c40487d1111a1e640018083017a315c02980e1200a400c176800505a1038602990fd0f2a4164275927526221be40ac8fb6801f073406390fd0f1e40bc81982e525de036c0078d8d017a0bda007c23d011e031c0668495039a43f43c7902f259e06ec0d79033104a12dc02682c1032210d49e7802d250a4bbc3c98091000611b406d808309d649d42e080e11b3a367c69b85c3001d031e0638f8f21fa1e3c81781cd104a12dc02682c1032210d40169285018e1e4c048927502e654ac7cc41739f3213ac001846d0b8608f496781bb035e40cc25b93cf009a036c0418f9b1d96003e1768173001d07360638f871fd249d40e6952b1fe507360018ff5011e033424a8fe909d649d42e080e121fa1e4c3d69453103a1e2c3cc802d030a010409980651ede01c20c2c46d1b122f541a080e9839a170c2e3853f0a8220c2070c0bd288e0ab49a6807d06e61d92063c00301c2031c07484eb201103a606380e901c243f43c7902f000600b47fc92cf035e4a14048800321fa1e4c016819121821eb43c78825205e11b406d8083096e01349e782c11df606140b98240830b0ba41738cd901b6020c0c28173818605ca0c2c7790b72003a063c0e905d20b9c00180e119b243f43ca87c70f261e3c412902f0f2e20242368191005a020c16b8185096e013429993cf0572430498885c30b8e0b0400780c7046212242818847109e212443287fd10d617cc09a84490fea082c36885410b2e1904888423185d20b9c66c8083219a08c443e88830fea21943fe86d10dae1504224840d1f650b063578a3e857313ac00180e1200908c62f885f32615073624d8476830b000c0708ff481d3038487e878f205e000c8198ff481c3370487e878f205e2ebc81c87970fc63fcc175863d29be1ab2019c5ef05ba4c442e49055093613ac27780330c0e182c417863b0da222da007c7ad0ef603a411881350f9900162f782dd2622172482a84eb09ce13bc303860b24fe001431d86d1045e50ca002c2df03220aa416d800f000a139c09a86e50a9d02562c8853d037a3a3430f92e0812302541dd83c10122000c04a83bb01c24d047ee40e1812a000c1dd90048123000c04a83bb0122404204bc003202102560488003012e404407081852a12025c001802d200a406c04a9016830b0f2404bc097030a02447ca8097030a07349a08f7e839b025c7cc8185a6921e5482c819d012216b40709509272a18e40c285ef221a376c7da418581c254249a4879520b202448078b0f2031025e7c7900301c2542480386851f5d024e1bd90550b920b040074091812612f404885ad01c2025c020802d030a4e547ed86390bde0ae486f86270f3a1c1c3c88589039a021a15cc2e501c206142d693950c7202447ed95090126472c2f7802d1eaa443c5d49092830b024420440e580064012049c407012316b400180e1012e128c20c939501223e4c9a489890f1e3e2c8168ce5217e483c7674091894616b400180970082024480490b301ca1e3c7f6902f205a339485f818507da3bca048c4a30006025c020934924861e3c24b902f0122024c0d791b11fe9024627580970572129c1c193490f1e40b48179243092e01040ce84a30006024425584af19ca3bea257cc2b1ff10ae604b9243092e13ac0ce84a3000633640f78099035e46c465c8ff9110e0ae47d544a3812e010401684a3119a12ba251c4bd094613cc1dd8f9089e7025c02093490f1e40bc82784af897a128c2d6809700823e3c9a489890f1e3db47c344a3812e023c06e80cd023a46c480181af033a026220cc00308323e6c245c0dd202d106618b800319b207bc32990050e5a337480b82b91f71102600184091fba025c25e90df0f3a1e449a483bb1ef5102620382eb1efd101e0018fdc87f32034a8843c980063e6a1e0c003202d0eee04b8041209e1e743c8819b005a23347db40e18006038424a80970b5a127c7e08fdd1f960eec910934881c3025c24a808f019a490c0019005097a03841758f8e8337066c64e43bb897a020c7e08fcb1fa611bc0ce93490a7a41e200fc22902f6007a070c02d21be146c3ce87911036) (ReplayFast.packedGroup 6 0x355a004c07b1af604ec00485ef006212f40418049028206243cc857e8093020c06e8d4503121e6458c9342801300c425e808f037a3dac04881411a662f5c5ec8d83019a127c4578d6f26864a0c16f87970f1e002402580490fa240bc5f0849b25c2355441682ef0b921fcc1ba8250827735ec6ca807b02ca17bc09d84bd0106060c69f8d4505be54340c441838062013403d84bd037a22bc9414165827600c4026807b097a365c6a5855d1b1d04ee03d80311ee6025e6ce8bdf1aca2f8c044407b8006401400180051d66000c03d8efb06e2000c03d80970276010425d80250aba3d14074c0e9225e4d0c6e081a1119e3dd2074c1a301d104ee02084bb004a157429e81591fc23b9c0a7813b1ec600f48638fa509c2068427a413b83461c3c074c78f205e24a404ac1af20d901ee1b88003004a0104486901080ab0094a1287930f161e3c8178005096e1bc445183e529d500ce16c93a4805b00147594027a02a2d5a002c07b000601540138d7f0006066c0198005093e419c01f859f032200b425e8f53250500ce013807b0006066c02a802d006635dc6bc8091a5fe02543c7403380f6001424f800303360154117402780f6001424f80030336015487e878f037600cc0138d91285a3662019cef11b1d009e002849f004e00fc247850f001206ec0b28003033643f43c9881d0f2e22343cc846d00f6064402a847d0122036c0478341006603a46c5813b1aaa06f4170823523b207ac6b881ad05be2762074c003033643f43c9881d0f5a1e3c03d8005093e064402a847d285a51345ee80e8804f06ec001819b21fa1e4c40e878f205e1e64236807b03220154002847d0122009c132843517ba365c074834082cb000c00280db0306000c0cd90fd0f1e001424f807b00aa00b40a0942d0122036c04781651ac6343c6cc422f805a364458e8d988377001424f800300aa024406d850b0b3e419c02e816d0cf6199c27e937b1b6a14d203dc003000a036c03d81838a16167c8d88585024f10e4077c49f23ee142c468867302da54449c9912526f5024e24f91f711a200a432883f880f7000c04980032022000c03d40e9805a13ac074927480f70104132819a80ab000c0778fcb00aa014c0779005033643f43cb888d0f3203bc8018cc3197e01ea077c005258a066c8df84ff09424b24808819b005a4bfc3cb888d000a12848df84ff25924b1402a812701de1f3a093d2752a56403a077c005258a00b47ea82dd193e003c850407b88da00149e185d900c211f42f7834105ba4c442e488790c1608bc24d86d1152220ba02ac003000a4b1402a807a81cf4b247e7407ba02e3f7480893412009015600292c5000a1284307819b237e13fc03d92c928be039c87e878f205e06ec539805481cf00b464c8fda80f70014307945f005a09d40cd90fd0f1e40bc00284bd0f2e2254a2f807b209e001c9e185d905d62ec411a81bb033643f43c9881d0f5a00ec0c8802d09d646ec07785c106e609c4165805480f7517c7ca4055800a4f0c339819b21fa1e4c3d6878f0076015435c84a1237e143c093818301ce04bc03d81e3046250b427580050942066c0c88091005a00ec02a80db117a289406183eb01de454c0d68fb5147a0fd453540e7807600140c193c30b7a015424f93c9033606440168233059609c41b98b0501cd08ce01680050336064424f945f279202343c7902f04660904a168275993e3f6a120cfc927aa3dea119c03b000a01541188b0502e508c60c8802d011a1e3c817823127aa3ffa118c00528be3e3a0ddd0011f2103ae27591bb224203aa0c1c19b000a127c0b6818309fe06ea0e6ca9515b207ec56741bb856200120c1c00503764f0c2f48275204601540c1849f02da024c0cd8191039a0c5c05e903700fa54ac23585212182249c4b884ef215107360cd85ef000a015487e87930f5a064401681cd007601ec097823301864a8453981730b82210445341cdaa561ffc93a8f8e8377060c0498005093e066c6ca90eb1b19060e0cd90fd0f1e001424f8fcb285a3f4a0b6d2b5091d024e0cd81bb008212f487e82650f2e1e3c3c987d1205e1eb440e90df23da0b947ca900f1f6a0b7c04991cb00a5049e0cd8191005a13840938041026605b40c1902320d606ec87e90c104ca1e4c80787ad2a56233407583e31f2906ee02081ba8307001424f819b2792049c0b684e10082036c28f8921002a41ac27e86a9030606ee1328fd2830704cc0208191005a43f486082650f26403c3c58b0d2a5505b606d9392824f001424f80db024e123c246805f272617a2093c0050a2e1464289850909fe127c0cd8091005a036c352865b09fa199433386a9024e060c83a816502da43f20c1c1270306194c002849f01224f0c2f4839f075621bc23087708307001424f819b012220ac39181bb08ce1a1a093c005093e4f240cd812727e220ac39181bb067e1a1a093c005093e066c3288723030606ec45f81b9024e0d442ca807d1b1506ee00290132592401a0c1c651000a02f41a6835506a6060c13592c90375060e6c581831b2506ee6cb8d8b1aae19bc6cd419b800a127c0488f451e8612f4792819b1e7e142c2cf9067007e31bc3c793491e6d066e04893411e6d064e0318afa82e700b40ce923e826b000c79840058006024400281351e8905660018f28826b04d40028091011e))) (q (q (ReplayFast.packedGroup 6 0x224073809100020252073ce6915ce3cb2070c033001e02e4047804d0112025479280cd026e3d0a04ac4bd037a4a1c433802681133f7c7a380310121012e0188e3080930424092810e806700cc5398f991b8200ce25280b9009601240a980390066000c047808905d6205c80e87970f1e1f8c817904f175e00fc83e829304f20cb4197863f012a3cbc1a18cb71ff636ec9ea81f703f616ac7768ff1062a26b204ac4a520fa0a4c13c8003258a22443418ef71b763d02044cf9901124b1405c80490066000c4488c088113012c019901d0f2e22343c78825205e02e425e80311eea1e9c7ce85ab1f0e3e3c026903302324ec4063887f18dd012e05c804b1b820f22025c0031e8a012c019901d0f1e40bc3cb8809009200c40018ff51f36405c94292cf1df606bca339005129618c47dc404b8066000c02492c51122000c8088f6b1df501260018005094a02e402491bf258a13fc0258e6d1d5e4b24754404b806602e402493c30bb246fc27f92c5094a00140258c0d1cf5012e25e8031000a0bac0258ead1cd60244753404b92164d8c5d840498066000c00280491d6600c4002804b1d3e30b46178088809700c402683b901c2233453140498062000c0028e831cf6397c7408e79097a065c026867d2686167c3c7902f104a31bc81984ff091218645364033800a3a4c7bf84a5009641f401f804900660184827879d0f461e4487487e3112a3f6c03dc2eb097a09e416b863d2626389c5d8827b27ce0a849f9820680973f6c149804904f23dfa024c0b9000600cc0028fd71f063f847948e97258a0b5c7e2885f1dce03440258fcf1f4a252c0d793e908861bbc0bc91a90f2d00ce05c80490ad600cc7c040498ad602e40198f270ad602e401980031fc24f543ce87910282022c9f481951f4100ce25d800900c200cc16b8049037a4d3c44687e3112a01ec175863d04f21ffc71388fb17624f9c345878f04f616d498982a110a2173203dc1bd094a000c0258fc5237e13fc073404b80062e0468a404985ae01840ac8c4718961094839808b0002413c201829a80673c1c7bd853d0b223b52004c009009601ec0b084bd07ee3e3a004c04b001201ec02485ef0066010425e808301d2025416f912f0f1e1e64817928702760624792413b801203a4020804900f612f401985ef0096025416f912f0f1e40bc94383b30675025601280410106060c043817b030202543d2813b18c23eba04ac0952235060e041878f0f3240bc943813b9e26062478b40e9806604ec068807b097a002402480e91f6a0b7c897878f205e446c0d78797101219442d5860f20da05e40bd83df2462060c36282151ffe1dcc377909c83071dd48c1876e827701ec25e800900923ed416f912f0f1e40bc88d804b027655b476040e98096002403d80490bde009425e80e903060b7c9d8912f0c761e64809808318c20624795418380960124004807b1f6a3eec6308f13026e0d12074c04b0292012c0048f211f923e847e88195153d012e024804b01d203747e540e982c204ec76581610066012c02480e9001229cc20f82f481d33f2406e8f8c8097012c0c1804b0066053c2d680490012009403d84bd01ba02fc00f8f68809700cc0a785ad0092058409d800900f612f4307804b017e007c38080e902f606841ad822b1f7622b4a5e858f037103a62d6814f017e007c06e80250132021c0d7879528b241640d18358803f117c00f85ae809717bc25e808314fa1e640c48f7e809300cc0b0813b001201ec25e80491f2e3e047668f9101d2178a024c009004a023c7ed80cd092a0124a848fb72006403c202901880930024020802500f612f41664033800a3ac4019800503220122019c161001201ec25e8005006639f472f81bd172e0262019c0051d62012c004807b0066010425e8005033644bc19e878f05ca40bc94391cb1cb9066e00282df1cc20b7c00480250096066c3ce87911d12021a0cdc041000a4a1c7304033800a3aac00480490336010400281bb001201240cd80051cd650e43ce879100663eda0ddc70f0f1e40bc9438e6883370014758819181ba3a4a0c1c1611f2901260b0804882cb068ca2c4161801201ec8f6879d0f22010401288cd225e05061698fb682770024012807b02823ed409d91ed2062137209dc14102763e520a0c13b00120094960879d0f2229f40a08fb709ba3e020a0d2c10f3a1e4453e8161268504ee004807b02764b042a4879d0f4a1e440a0846d26860d040b0c18b1f6d0506004813b25821e743c880252ab205842b78fa120d23f3209dc13b1fa60374807413b801201ec09d878f205e2eec79f413b92a23ed2025c0051d5501260028e7e804f14f49b240098012365c0048d7b006201ec01380911b1d009e01380091a95009e09d8d87009216b40048d7b00f6183c24f80271ace54246c78da50e023ddc38486eb0b1e0d1c5df8a2f24625492013c5ad029e127c48c8031097a183c047831705d6009c6ad9271059e1e3c817926d209234e401f81a30396147c7db8d8f27de06841718a0c804f2fa40a78235009634e40138fb6809700f40e58e6709ad012600480051a5100266bd803100f600140048bc9179634940448d1b01ba345c0488d22801301ec2f78d7b006204ec0048d8517b62f7424f80891ac640846a38d8b26de46e43cb8d35111a3ed40638be10b92) (ReplayFast.packedGroup 6 0xce0008cfe805f0004210402d82b6447a011c67501aa03ba00fc0011c09002624f91f6800b022c8158e26800300b40008041004a007c4669003000a00cc004802d0002007c0128041119a47b43ce8791260250947a192f91df1007e00f8f7f005a007c00280231f3217bc0198c6908d612f4004808f2a6a54ac76592f9018237849404023803e3e3c00f8f75000200940d080870f1e008c7bf8495006600242cf8497009a3e1a011c02d000212f401281a1010e1e3c81790df05da0b943c9878b0f2e20244468099046a001401e801f00824a7c0338293022e0f1483b82cb00461704137837305920f7c403840f03ee1bbc3758c7f18fa1142011c1a1018e3d6c7c04005803e001473f8001004a00b40208005119a3ac2000c02d006600242b58023005e0004018904f17a22f346be879d0f46109487487e3112a01ea017c01f005a00cc04b40238066359400fc01f2006007c7e58033003e363404780cd092a00cc00f802d00120c5c011859f0c1e16647f48cc520ce47dc026801500be0174917878f05564322011c38d1935007e00f802d00aa17bc0198023005e46e469b404d805a12f40198ec3001100be02a8033005e012e06e8d7a805f00b402a85ef004612f40198ec12a6a3502011c0330012167c02a8005004600bc0258197009a00b425e8033001235ec01893430f1e40bc4128c6f1ae640cc27f80e0809700cc6a4402f81ba2c9a011c0330012008c048806519ca3b12011c02f0062008c02a80330012167c89581db062e0014829804b1a3e354c8e08385258e0b84152914881230154048804b8066012c06e8d74812300cc004859f005a12f424f9067217e00fc30d4065832e2c62025c02d0066023c6ba8bd31a8600c406692ff1ada1e4c3cc804b103a11d40c240558066367200fc055003e0c5c01684bd00660024047859f00ca167405f814f25f23b6404c81af299a08a422c84531fb6033424a95110239019602a801f004a00b40328091151a1e3c8178ef917763d0a048c0330012167c04780cd0b3200b425e860f012202640d790bf0b15019600f8fda80ab007c0028eb0803f001402a80dd1d2601540a780dd006600242d18025005a12f42b580bf003e29840438797111a42b47d1405580ca015401684bd004a2a343c7902f21be139404c81af104a00cc004859f0082020c04a80e305a231bc2a184ff01c23b42071c0330012167c01680e3177642fc78f40e38b3e42fc76e4095805a12f40128a8d0f1e40bc86f82e509ca02640d78797111a00cc004859f0bde010404795350b3231bc28585891da6409406394052a55015601980090b3e00b42f78025008212f43078083011e024404c8087035e1e5c3c7879328ce42fc2c3888d205e209440e84ff21be0b9404a805508da16643fa91cb1dae54ac82288c080ab00b425e8099036e0094043878f205e437c17782ed006600240d7858709fe0f7c3c9878b0f2e202444690bf008200140718c9519223e7c37782df00aa031a071c02d097a40bc86f8825004a0104244861927623e8a04ac025012a3c4c78f80e1a0e24ec204ac5991e590246068831702f6065c0d0859d24b63c4c06a85991e29019601685ef004a12f4002947b010e1e3c817806501222eeca9a8e628123001472d4065805a12f4012947b010e1e3c81790df05de0bb44128099035e00cc004859f0082001404790bf2856161c1ef84ff01224ec430c84891cca06dc03240919d0a16647434065804a021c3c9878b0f1e20943cb880927621bbc16f804b281a186402a8489185d0156206840f0882038c3f980650fa6091c1df402d800600b2028d09f151d00b60288ff500aa07bc0478033005a0304004859f000a127c28591f711a24fc401491b10b0a10e4a8891250a720554759402d8066002418b802d0122025424f850b02da19d406ac49f20ce017c468850b0b3e46c42c284390e4a54449499112812b01447fa4091871a32aa028c091011e01442cc8fdc80a3024406a809500a23f7204ac0330012167c02a80911f06125c04a8f9281ab3f8401980090b3e401402a8091092e00cc0048095a4424dba02ac055012300cc6cf40559fba3d1424580551e8a001475980330012127c833805f23ee167c285814f0a7248bca9484e111a219cc8798089202e4c4402940898a16053c29c952920ce017402f814d269a075c08394c521290156047805501aa04d406e811d0199015600280551d063a840288eb680ab3fd402a8f1100a23d2202accd9006600242b592f9011201448048a7b19d20152044ccd91f26320402a8ece80a3125c14c82d718e9012e16f951d018d00ce01980bd0172129400180050096022402892c515ce46fc75795611cd901460258003000a3acc044804b006602f405c84a500060c5c13090cb007e01447ee8ff51e8a337c01884b7114623142ae8efb258e4042044c0e5009700cc05e8005009602247f48ae71d4902260258033001e02f405c84a5062e09840028757198a3a947e590cb0062014494288c51dde4b1c0a4404b806602f4252804b071202240a9836119c209da044c03300960e2431c80051d6217bc8868e8a809700140448eab011202447e984a5006602f48658051007e054c5bb8197097a00c40259283035e0c5c1308ef5199a1ed4462409181723cfa044c0e10066003c05e80b9000a)) (q (ReplayFast.packedGroup 6 0xa405d80ea80ff01fc1b7836d24ba03aa03fc59d19b60e9c1cd8317005201fc07580bb057619fc1d4867307d214441d286790e5647341728cc90136037c1cc82fd02960b2c01483a7074a0e6c1d4836d06d630443028cd3191600942f790f9221e2d3c8c7409b8136037e31e8cd2817702c48db409b805201fc1b58b5906da2d8c33c866b0e062edc1fa8c8a80ff0e9433c872b199201fc2d58ce280ff16ac2d6802900fe167462e8c490e1218fc3d98b89088a310a03fc59d0b5616b42c68029074a0e6c18b844b08d2026c6558cc70a7a01fc05d84eb187235645f7802b182a251464740bb805219e433586ff16e901fe01486790a4a485c03f405580aa163408380bb0232130c10384c924861c1427083810126046c0a480eb01de04240a780df0a7614d4364850f2175041e02a8119017204ec0e3849f012603be16b9441023605240778107024e43e4933814f078e1e5c3c7879318e217042e385c32a560a4c14e8297101240b43c584e10ab215442ad84e3007a4cf437890c706e605840a18411081e032421e8272827702e402a80930213042431e81228213046c16b90f90f2e31c444685592962048a02ac31700aa09c4a844055862e163402a82711881015606381090b1e09dc02a813581ba026202ac13b00aa04d213bc0b9023216647b94109821203740a04125a3a2049213ac0b9023509c606381b7892a06da137c49724850996986872b086e02a2130c0411b2109462ca80cc83f326dc5b381f91545004624b8010848f2b5c3998ad48483052491d8118847718ec066423388de12d49834011808e29fa006c011001a4102118cdb9118108be04a811926861e5482c80bf04574e9c0a142078342050a0f5c6c908b507864c68a5f00c628120ebd53728ed072e24a9440838b0be40768893208e02a400e842a837b06642a1856318e648942b381f907ea261a0ddc0350a864d0c454936b0f2607e485b4167802212b40b34001800228520dbc001069d06ae000920683370004689419180020bc20c2c00105e5060e00081c482f300047224171800238fa0b6c0011a1505960008e2a82c3000471641598002308a0abc0011a1905360008d08829300047144143800238da0a0c0011c8104f60008e328277000471d4135800238e2093c0011c8504960008d0682470004726411b8002344208cc0011c7904260008e50820f000461040f18002306a077c001183903ae0008c1e81d31bbca7840d98cd229141c380d881cf0b5ca08860c81cb18dca6b854d053d038e0ad81ab044503860ef95312759035600e925c819b0004727400585ae0012063c0011b4d02fe0008e2e81330004725409580023922049c0011c6901060208f8f011f000450e40838002010450e8d60808336348018041009a020c729803b011e302c94b408f8106013401d9161046a048c89f8307009e02c4a7b8e53011e024c0ab9131244e30fc8d040938076458411a8123227e0c1c02780b129ee394c4f3947b03c6050a047c03b009e44fc17280b10c7a4eec14987688107183c0298fcb066e223c3cc806592163842026c0011c8d01066e08e1305aa37da019d4b1111211da001c4431d15000600180011c2100be61b8e04803f19d40b84013893e2342003cd651efe4aec73f4003803e004c04780070006000470e8deb1c3e39546fc40078006000470f84bd00020c5c5628007017a003c009846d017212940418e1d1826388470b85ef0c761b9c2cf80bf1b86076c0178db328f613ac34a92c31bbe215c01d9037055a1eb440e801d012a01f2017d2c71189004e23680070006000404184bb0a7a004c0de802f001e387c70e8e210bde2184013402f8006000470f80011c3a004c00087e51bd5004e00380b90131001e0008083018e00bc019804100ca12f42f780071c0a385c2368013031241ec6e887a51b86446c0d78df9012605946d94007800600040178317158a001c0118e05009a382a011c59f093e142c85f816d0b0a0784011404d8066033440c804d000237440158787005e125c8e2805f184a36cc2e083391bbd001e0268065018e00046e880071b8503360198065097a40bc88d81af0b3e00048d88e051c16125c9d1408f800237440268e16805f000467f802f018e007c00180011c2e14f470f8001177a37aa017c02f093e000c2cf850b23ee05b43398675217e161406a8126805f000470580c7006600040018e051c3e125c25b80030002020c04785ef005e37ac3d282eb0c7a062441e859f0c25031e0008e1c817f150c95985ba813718fca4740998002374204bc6871c41024e29e846d0bde024a048c4952475001e003800b097a0244003c5430bde12f46508341000e1efc8214095825e03aa049d2b326b102460089208811708ec340407b8bde208440f888d20b243dc5be860a80bf125c23c404d80ca017c00f804d005607bc001856b000237ac017879d0f3e206c3c5882900f6382c61b92d90de21d9c23b923b02360a7407e908f027901ee02f804d00ca00046f5849f23ee17640788e1c80cb00040018e1e80bf000c0008e1f0002387425e800300aa013400f846d000217bc032849700be209c40d89ef24762902032c0011c15017e00f804d0b460004041849726ba13fc9ad8dc30a860b4440c90550136014a02ac0bf0b46142c9f890bf0b0a075c049404d8172) (ReplayFast.packedGroup 6 0x5ae0cb80c682af06740634141818e013408c8095029213ac29e809907061bbc0a1412585f6555c8f5411b819a1b9c04c41178172000207dc1412a3e05c2062c31f15b502260938599023101760268023818a024c00080c70112031407d8095019a169408c80eb001216640db81270046419c285805d153103ee04480950246026400080c7004a031407892ff032e1e5c3ca888d20b24d44961809310ee0462078c009017d031604c8123018e18f42f7910d0285022609180990bde031c0008025010214f425c808921f20b5c31e910f0f2e1e3c3cc86ed0dc6223444a82d1254e062430394f908e6002c238809b01e221d204dd0f90f2e1f4416b824b01364952044c0010246031c04c80890231026e3c2882d093102262f784b9010206243cc93010126037405f40838a7a0a52000c11b1af60224041809b000211b40628d0119fa33d467b85ef0a7a12e448d863d2a5e52fc885888b010a352482c8cf126b2493467740c58112020c040812500623674062808d032e33ac0ab8a78818b11b404d80010f2e1e3c44690410bc2358a044c0fb013600040448d011ace365c6c78da31f6e045c29e830f02ca068488c8d491af607549a183df0b22110c06287952a86201c6d287c71a520dcc32593b7041632140d7812f01a253bc8c340898002367c04482cb022e44d44ac4089800205946a4830f22320f7c04d808919fa33d467d8cf70dde4e9c2218199037e216a044c1d5000205946a488af011a1e5482c88af013636343b1808882cb0c3c88c80b521ae0c4405481c9242104960008dc114e103ee6bd80fb1b3e367407d826109c2026c0b28cff024a36520b2c16501f6098453c8cef033e33da0b2c11b01f609840b2816b1a92066467b416ba49a063c678416581f609840cb8ceb02af49346a441258a7a12e42f7808108da00c40c4904109621e6440c808d0c0611ea07dc11b09c233fc07d8d7b022e026c092829f1a9105361d094dd117504963258029016a0c449cb932d18da12549138b5302f6494a08bc0010596045c0cd8d67226a0b3c6ad41178596000416b82dd29b605b207dc11b061e026c00080fb180e045c8af90872231045e00e84c9220103ee04d830f046a4efc873830f046a4efc15391170c6e00a426284c909820c4486b9101015217ac00a84310cf64e4c09580fb2526257a04dccff0002359404d811b001235246ce8d8d2a3e0a646d0404b8c96012c0e3409b800235940048d491b3a22bc6cf87630009023e0f2871d28d5012e2d2809a8003367404781171b3e1ef40008cff009635242c8853d217a35ca000c0011b29045e0008d950082046c05b8d7b19fe0d1409b849518ae3682000c11b19fe000424a83451af5000605b835d001235243288cff016e000417c80a903be34bc6bd8261237a11aca958b790e0206a454040efa3ea03b40a583b505f2411c054801d03d6077c935400184f219340048d490c1e031c0ab8d7b0dce16540cb8001029a0b742e491ce818b1bac16980c481c7164490f40c58b2a065c44b8564811350dc6ca407b89c22fea004c23300f6002406392f901c602e467280c502e202240b240c585ae046406288230f3243e409240c58482046c24b81268113060c13781788013002403d81608013093403d811900f603140638227004a0184071818d0012049c24b80ef045a050a004c07b02b2053c01480c70446169c2858009093e54a4833853909c213ec14790f3055242640448052818b01ec04c80e30a8601ec0f7856b049a09d406280c721f20b5c0b588a50f2610743d6811909d6094c0b98887022e1f042cd427580f60522126c07b04e908ce03d82230125089e03d8098844701ec063807b026a04620c1c0b90335045e08b818283ab00c40128d7a81c7013403dc1d524d20ab41268029272202d42d392f504e247d4a3494cd0036005400e803f05ca089c8c6807b057a056c0718261044608a40bd843b0516043c270858912a6459421984ff2a420b1c31c82cb26fa17041198e011c2a3824166c4b5059908ce5858fa11b523dea03dc0b525ea00742d382ad049a01ec974823188660b1a03dc2cb0b4e075405a91f528d200a4a66918d057a0c2c17c92f5007e005400d82ad049a09c49c8926903de15ac0ad80e3044608a40bd90af021e13844a9916526fa13fca9085c10c7201ec5858d7b1fb600940468797111a181c30685ef0dce3f9203dc639046601ec16a8cf91bce08c4706407b9f763edc6008dfd19ee2ff4373807b11810b5616a8d031bde08c471142d5896a0b346808cf10a86232c67a42cd8056125c90d42339bfe37946de8df31fb608cc70342b988da1e4c40e878f004a020425a855523e5093601485a9016a51a412680b50b520754a66840b143d0ac6015849728ea121c81e847708f209ec9e042ad816a5322155c6970df50a9e187915f210e445a123c2470e9a1d0457e42a18c9632f214fcd9517f6363214dc2df0342041a14cc64b293509e618780b7279a071213bc58f249504ee384813a84e70b5c040859127d2235c5ff4271a32610cca96414b83ca3eb209dc96f12ba132c4bd4109898e1602083d3e920b650da06fc155295901fe8d181c28053167407583a7073600a418b82bb00fe0e941d49503182218146518cc1195e49141378053186600f4153409b8e32278a014c07f0b3e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b401480bb00de03bc1da8109010602e40638729023238846e88e171c3e1b9c2c987090e022efa08cc00f015e02041a280fb841e3f4c7e0838b1fb903be00780af0002124c6538cb301ea304a072c3d907b614da066c2031201031e00780b70c9e4f4408c40b9801e020c01480b7018602ec07686510b5602e407281108173198c33687031f4d01be0078029016e030c05d80ed015e000405c8c570ca216ac8018cd7092a0ed470e810903d601bc36f9301032e1e5482c943701de403a05cc00f005202dc06180bb01da02bc00080b90c72193c80c8cd701f61ca41da80cd11ea3fcc08480c72005042600780b7039216b401640c7a01e163c29e901709721c2470e8f43018e4c043c78975106e11fa05cc00f016e224c05d811b0b3e042c00785ad0b3e163405b80af0002042480c8e1d1fb63fcc8078f432006405c040811d0a7a12e498080b9018d046e00780b7017640648018119202e03ec3948277201d046600780b7017603b4182863520be02a42f581df25d9039600780b7208e007417c80a903be224c05d80ed0c9e417407281250bd6454c0f54111876a115436492348217003c05b80ed0c9e4f4418292fa81f7003c2cf827081e30a943c640eb9e4a065c70240e98dd61b9c7db40cda86a003a063d0170276403a061c00f00ae076405240c19e8a18ec7a140bd9c423d1c803824f1fbd02ee00780b70602077405440b98c221e3a04ac691008e1b0442288b1090e51d42144093801e002408181a708d6024c48480b1016e000415b8a032ae6540c05e40938df2024c0bb952b2005024e00780290b4a00245d0846b0206069c04a91f5120e02e405780ed0296024c1da84551202080c02988df26c20f3c47e40b9801e241c8fa9503005200245d080b9000244fc05d82e5225618e452e8e7125fe1e5c02987e3077a0b3c1988203257a237a05cc0610172482a04ac00f2a0600245d080b1016e000405c82e3001e02dc05882b70002540c0048ba113ea297402982cf012902fe14c800e817b545c78680b9aa2e025673f8f7f1d9602547c34099939a272c39a89b8812b125c3d740938746057c6d7406f80de3c92044c8ef11ce0cac4704083801e077c05b91de80df0d147a1405d9bc2070202acf45000a3742026c3c709f21bc2024ccbd001d00d616b841280471c045bc82e308ce283c58b400f818e026401a81190062003c066804d0dce01240118123017217bc11d80bf032e547c881809305ba09a40294049809a003c066804900020154049951f21f202fc3ca800920b20254514814280ab0124000804d001e03343738035023200c404480dd021602fc04a81970b2a1fc2024c04d001e033401a80b902a6129405f951f0126193c05e838919c20492007c099009a00d4024800f018e00040118119026a02fc044930102161e5404a905904550126063811900aa129401a81530172013405f809305ae01240e3807d02460a4c0e88142809301340188055017202fc97f8793103a1e5c446809305ae065c01a81530b56129448c8029009206ac81d847b02461384078853b045e1434364830922a10126026803100aa02e405f92ff0f2e2024446809305ae065c01a81530b56129448c80390052020c02e806f2076012409180cf03c62cac117406f80aa00d40a984a5009a02e405f8093032e0b5c01892ff0f2e2024041805d00de03043ca90590f1e40b401c85ab005211d45fd8095046a050c07484d7018605840d481bc81d3054c49f806f123206a412e81db258e07b202ec03913fe017494a40c1809a00c402a80b9017e4bfc3c7882501260b5c0cb803502a616ac2528919007200a443c8f5b0e0a014c2e084e10a7614d436484ff018203a44ff8fb120fa15cc2e78127007e120c963919681d300d401c806f01d24dfc386810c81d3096c12b92d51421030601c807d16ee24bc12d810e80ab16ac02680350002008c0ea864b00aa03040e393f1092a046443c80bf0126049c029819725fe0b5c7ad87050f2e1e4c1e385c109c220243c582930de204bc99e808386e603a40a14055806a053c004804d0046192c0ea80010b5600a407580830232081c9a1879520b2025429e81430dde0a54a17805509c2125c29d81270d921b4c22b8b9a8107002402681d5092a015402680950106050a078c5ab009a046429a8207022103ae02680230c9616ac01480eb01e21c0c10a871521ba44643ba8283093e0c3422e8b9281e300d40a780090cd213ec35185370a7604349bf849f03461364095803d05c503ae02680230c9600a43c086c50d921c0c86e8635093e319a038c98303e2265c0ff8201132501762e08048806b01340a08009017e0174000816b006a0504075814902b2167c1a583890232031c04984eb24ea4d0c04c81bb05ae17040d5879702c200ec446880903b6050c22186ef082254bc1b9812322c62cac0f1405d806a05040a480c7023213ac2cf813302b203ac030805d0012490c977927500e2125409385c103560dcc0f390670a16470445d934c806b052401a805d0c9e024c078803500ba192c06380fb09d6026444380cc81e303c40a040358292046c08c80c70132192c09180350c724ec40a1411b8292050408d8009017e05b42e081ab019a055c0b880c72a3e4aa409e41578b2a055c275856910ba1e649a480c682db09440ab83e70231) (ReplayFast.packedGroup 6 0x461c0074259804e191210ec0270439095e01390ae84a7009c8ac42518d6e003a09fc13f001d093e0138258849b4d4c007424ba736003a120c0271ee908ee0138f9c8467009ca9f422fa78a003a116d503001d08aeaa6800e844f53d40074223a9ee003a107d3ad001d082e36a800e8197032c0074207a3ea003a0ffcce7001d07c6528800e83db440400741eba44e003a0f3c6f7001d04b6096800e83cb434c00741e3a64a003a0efd32d001d0776461800e83b7009c88c41d9a312003a0ead15f001d074e8ad800e83a343ec00741cf804e43ca055c0ab001d027e04f800e80b30164007405780ae003a0e4c0271f2107160138f988383009c7ca41bf804e3e6a0dec0271d9506ee0138f92836f009c73d41ab804e3c220d1c0271cfd067e0138e5e8337009c7644191860e003a051c0a3001d063e187800e8307009c230417f804e119a0bcc02708d105de013846282e7009c7bf4171804e3e3a0b6c02705c505ae185800e82cf009c73c4161804e3e1a0afc0270569056601382ba82af009c15940b18162003a027c04f001d052e01382b6815b02b400740b5816a003a054c0a9001d0296052800e814f029c007414983be003a0a1c1e5001d05060e4800e827b073c007413b83b2003a04ec09d001d04de0e9800e81430284007405b80b6003a08cc8e7129a018c4914111804e194a07fc0271e19026604c80ff13aa1d344df40ff8e661d044de40efa31a003a076c02708ce27e465d40e5801e538462285ec81bb3d1431e8f42819b2bf457b862115950176013805c81670f7435e40af801e016414080a68137009c6f54097804e37a47ba81991b8d020e013839f075611a2037d17d001d00b6217802d0e8a1ce43a98b8e805b00b43a0874d178d00b65c587331719002e0138df0800b003c25c853d032e020416b85ef000a09cc9f486ed0dc602c43c78799000241041688189006a11cc0058471013621d2013c00f010602cc17c80270596411c00e82c2804f020c04b806f004e03742b7800f019a020c04b802701ba04dc05980ed0b5a050c18b859d015e0004012806f011a1e3c7ee8ee301de12e42f79227005a40b40b39472819b020c04b802701ba00247e94027a006003c0668651012e020c09b80b301da16b40a18009062e16740578001004a04440c6808d0f1e20dc80b8cd7201e406491384b9004e00b60d7802c819b025c0378ed9001e020c05780011fb616b405993f1023a025c012808d16a61e3c270882501ca03347f940e5826e405a066c00f015e000404185ad01664fc408e80ed02860c5c2ce947519ae13fc91380e505f24942063c907019a237a05bcf27092e3cba041c0830279021e80785912005020e18b859d0b3e44ac0078119012e02dc2cf950323ea052c07684d3076a12540418fc1068a3fca041c00f016e167c2698495027602bc0008097004a01bc063817f010e1e3c7ee8495012e02040378fdb1dc6152c04140c7812e031c7a1800f012e01bc06380ff027615ac0578001004a021c382878f0f261384412878b0de204bc80b815728ea1b24a744119801e04ec04b95030ca204640a080c70292405c2b58157801e12d40578001012e125c0638047004a01bc07f80870e0a10d47ad878f0f261e5434888250f1641649e394750582400c37890190b6a1354a6186e1207d052604b80c71e85050609d8f25001e025c7ed80af0002194431c80251fba3f7c2f790a71f4504667e086511fe6025c03781191dd63cb40a087951fd2416436e4141a6da025a09dc279001d04460378ef8812f387400782f9001e05040a183170b3a2eb402b81110276304c04b82a52752014a088c00f016e05040a183170b3a03b422c81108277003c05b83570596025e00780b7264a05040a180970ca237e471081410286025c09b80090c721ba470f85ef296204ec4424143801e02dc7b84097801e050418b859d016e03b404b81119826489a04bc143001e050422c83a3074204dc18b859d001202dc07685ad022200b404b80a307b60d7a0a1d29b001d025e3948096826f003c05b81368283003c8de800f016e01bc702846b1bbe06a40c08908827b003c05b806f05f2411c054801d00ae5234164413b80de385c6e194e71c1504de03781c4826b21b40074133801e14b472c412b87424a72093c6c921110496007852320dd048e47f89fb02461d343a28b84824727ec5c387531781046e01281d682171a3c4bf40f58c8e226445087d9102a06441c8844c818f003c05780f5000102ee00783a1075a076435b40b9801e153435b406f817201ba041ce11068a3f2a037c00f017602dc03780c701061c040858729200e3ebc7ff90050dd2048a07dcfaf1e6e065470840c7801e02dc44980c681e3240c82b88f6818f003c07d80f107a2031c2978525017216b403780b716f21c0475f80d10236043a091c709130103c606384c501e1046e00a904681e3003c05b80bb0172020c085872901f601bc06180f102321b9c4b987010e5e17fc31d8fdd1c3e40441a38fb88233003c05780011fee3f7c07a8e2081e3003c05b846b074600a4078410982f624fca3d40fb801e02dc03780c301da00a405d80ef0769031e00780b71126003c05b80c301da00a405d806f01de0ed408480b9018e020c0578001023200bc04080fb2402125c7fa81371fdd046600780b70186)) (q (ReplayFast.packedGroup 6 0x52a45aa4073898e130c26480b1016a01cc5b38b3501ea2dbc3a780d705061ddc5b8831d023e17f405e411f9fc6402c712855918e1035e26384c300e62d9c05880f516de1d3c59a811f16d61a7c5b480d716220c742ff8649277a226a06bc0d7030b08540ed40d780e6130c05884c716ce03d45b7874f166a047c5b58667050a13242f585e901ae18d208fc5d90c3209f41138007063a2c448968b511ce622c443d94150bbe2da42d9825f0ba903d659a829f044e2dac003861904fa0c7458880f516e21e045b9811f282a197c5b4411f8846220c3ed818481eb0a7c1138007063a2c445b58077047a096c12f8b5116d21a4c2fe811e80e7131c26184c9016202d407a8b3700e618cc1138b3b000e07a403b832916021d54149823d04b6097c5978b39076e1a4c2da825d07de0dfc2fe863d0fce1fb43f48b4110f6438443988110f0243342ee85cd16860e541e393190e26164470a425d87e20ffc5998b410d2e08520f4c227000e0ca45808633166e1d5459f8077047a096c59790a508860372039c4c3098e03d459b875501620a7c59f807300ee08ec1948b01047a096c59794a90e022d02039c0f5098602c414f8b3f07860a142638b370eaa132405a87770eea0a6c1948b01225a2cbc34480d7128e2ce42a988b30fd201cc513901f035a08f41bb407387fa42941d7823d00e626aa094d371222e407a06bc0b1053e0a1426384c3016a016c0f881e50252160c21c81e900ee018412a825d07b23cd406b8baa8537167404b80070406079436d89aa81eb131c26184c901620c8c20a8097000e07c411381e5053e0a0c36f829104761dd436c8583261a183c07a809b0382071414d817085231d544bb428382461ddc11d40c58eb20a0c0628b6c85070c841918ace8133131c26184c9016202841488123053e0a0c04c42a994461d543a48b7085070f7429090c303e2199433385eb0bce0eac3938282853f0a1414cc3db00c1026626484c701420a4404c41b5937a018c56a40998992131c09180b10986026484381b50b41091e569874d15f102660858099048e250c0318a2285232d6c31a86870556420433a950e8517078c31682c28493269c4d1832b133905660a481ba82af013c05880a680f301e4124800080c301840ac414b80c2055a03bc0610295000603b800080f301e4000407580ea000203ec07d000105460a8800084f70abc000424f894a00020a9c153000105760ae8000807300e400040b18162000201dc03b000102b60568000809f013c00041cfa48a0ac2080c1970201072625c844681db07bc076402389e2008a0dec1a11b51041e0cb810683770024a1541b780262e0a067c0d1019d06d60c781da81770ea405d419b80ae0a2a0cac0b52a0d062e02c829080ef013c03b4079809e01e203ac04f00e905be0c7911682cf10b4059c3d302f1019624b9475104e1e44032409785c6007e00382bd000e078c161805b093e02cc04b824d02da4f2400f9334812f02cc02e816d000e025c161849f03c607749e49335058e19d40b788f8812f065404b40b3800e0af4059413382e603fc0d181710382512c04d40b3800e08b400381e30322016c11181dd0026167414782c3093e143ca2785e90cce19d498680b3056a16b42698111220e1b24078c70304c902ce00381dd03c6064416185e90cea4c3424f823500b601841268f35035a4e4ca3d9153016603c409982a909a61dc408840f1800e127c29d8ebf0b560aea059c00703c6077400980610b3a073c05980f0822b05ac05440cf8036033c14f400781360b740d18115000e00240e04007822a001c0b085ad029e06ac0b9802b02ce066c2a481b5031609020dac1c90102090483481650f1e0b440dd41ab8282313a0b3c1670389067e396858f01d21c2438082e1177d059e127853d02e60204015824120d21e3c1688165037d04560b082dd0229001e16e80b50136001c0b0811582e203fc0238173092e0204015846d2602065c3c787930f2a10d43828f5b104a20dc3c5905909c613a4a7586f1078a04c40b384b30b2250c4a1b84810afa16dc2fd86cf0cc209eca558115106a1ff43858779036a1ea20b3c17326021e4c3c586f129d6125c0cb8f5b0e0a13840e0812f05261704980879520b21e4c40e87971012065c0b9849705be071499e837304820a64377840f08220f7c101820f148e06f2003c0b505ba01840b98167033e06dc24b800682034c043ca90590f1e02040809430832b06540cb80fe832b06540d540d981b2534a173c691008e12cc9cf84830fea16d42a386b0832b065412042e3816a03fa16ec2dd02e10b86906940301510b7e0b9805320aa071216ec17302c209bc04d42d9835e098216ac05b0ba6016c9f2414582aa051407742658b561dc20e7c0af039d091e1238b2c809302740794027804e0122011c0270045003e132800e85a70ccc00742c387d2003a06ac0d5001d023e047800e8097012c0074165801e009c0b242a1801e009c15040e181c2003a003c027000d0b0601390e2857b435c00742bb804e376215bd029001d0ad6748800e85672e7400742ad804e2e42154c02722d10a9e189800e854b551c007429f8bca003a14cc02714e50a560138a0e851f210c0074073804e01ca13cc0270cad09de013865c84eb009c4204273804e20fa138d52d001d09a68d3800e84c3) (ReplayFast.packedGroup 6 0x134c31c9256819302a406282d7006202343c9881d022e54ac4609267092a16b416b80b509a618e4073855902da24c2062c0b5003e045a054c11703de013408b81ef012e43e43cb8895016a00247ff80a9092e3fa42d681e305864fc417285d90c5a551480240a983de045c04b82d70efa54ac2e0846d016a02f40658cc500123ffc0f7809721f21e4c3c587970fc61e3c16b80290b5a05940a38275200a03142f794d505263bbc05a824d02824d34054819b04510316197911d05ca00fc053404d804e374405a8029017a032c60981eb0742013205ec16b026e02a2026c5ad016a032c026860f019200a40a383b5018a029c00a801d017a044436484c109b502f605a85ad0c1e039401481db246202f406c40c5816a032c01483b50b5a013430780d7018a03663078e111c2e067c71040c58b5a02d401480c5024d035e05a80cb00520ed40a385ad019201343078111018a1b2406b8265001e130433b955c81af013430781110d9216b406480d7098214e206bc5110cd20c62064c04d0c1e02d4014805b002607740f18223027a16b424f82c327e24cd4151828d022219d4364815b018a003c29d85d704c901360b28e1e804f00246e8802700123cda013c59f022608b401380091d82150c0264095a48a014a026c09711ba1e3c04080d6804f002404b80dd11ba1e4c2cf878b0f1e2094816879b040e15ac014822d01c6044c4ed8f2d18b23d0c0c080f518e23b0401383c70de254ac2e084e10a86192c149829d025e032402685cf01be4c7406c8095212a03dc1848185151503762cf80dc822b0a4c09794b881bb00246e880dd0227038c11784ff0012025c46e878f104a1e5c446879b045a3d0c7969475268e3d14254822b13c23cda071c009092e08b479640dd8992009e116802681af3cb47a282d11e85009e0048ec11e6e150c04b88dd0f1e02047968f4305a2009c7a240cb80b2064405340bd817a03143ba86c903a204540f540c5827e11740f540bd832202bc03ac239031501ce05780608093054413d80748087013c0588157049e00ec03c80a48017131c26184c9016202d40058043012e0314050804900e602f45678aa3064e2c4401982bf14962d740ba8162817b0cac1948ab9152a00cc15f89fd02ea058c566407395b20cac5b340498986132400580b10086025c06280a1098e02d45ca8b6d15b60c9458d8aab00660afc52f817502c62d7a021c00b098e130c26480b100862e545b681fb0406080455589c314be02840628b3d000e10540f8852117460a0c3a9937128c62d7c3c18b548087002c26384c3099202c405a8043000e07c402480cb017a14843ba80730475032e05a84c90986131c00580430092028431a8273098602c400381f109fe05cc0df809b0392032c0e04049898602c400381f1098e132406b858301ba01242c184ff02e606fc04d81c1039205c2024c0490476167436940dd816205cc01586df013607040b8853d032e038a06bc4c30162001c11381f10026167426384c903ca02f4146843702420ed41ee8283217e0da2021c0c501420734195832716ce2a8c58881f5149600ce15f9482801702c401982810532002c05a80b10992130c26380330142010c149877501ae025c0898f431ba2037479285ff0c5e0f1c1138f2c8227025c07acdd111723c9206bc033098e028426180b1017a0a041ec8060817b02f40fc899503f6270205ec12f03f2080c0fb8aa880171c040054073852225f45b34045816202d404b86411e8d002e05a80b10992130c26380330142010c1498045009201cc1ed83d905061ddc03881f902f60ca40058fe31c4a466c5a9407380660a0403080b080930aa4878400b831e08ec31e80b100160b047f282d7225e499c1e387950bfa3ff482c822d29e6404a022c0b50162132426184c700660284021828105ca0a4c024804517321d5403083db0eee3d1a035c3cd04b6052a022c0b50162130c149803305ca132426380a10086012404b80450e9601ac7a58dd31e4e1ddc1e3829f044e3cba035c0b50bfa01ac3be8f2480d702d46e84049812e01144b2832d16e21f7c3c8881b225e374c6e585fd08f101161948f430c022dc2021c2e505262e545b68aab082e07ec04b8043174a0114200879b1b9101164b28097065e1f7c3c8881b225e372ca678dcc8087259404b82e5052602f40218b1b065e0afc89687df0fc22d7c5aa87910f160d941f883b7225e01a42278bf7101d010e04b879b1ba100ce26384c3099202c405a8073172a2db459e8049017a00cc18d859d012e001c11d8203044e07944e1829f0db61dd2019cb1b02da08f4019820103f6297c0948aaa80672c6c8968b55076e0d8c05e86df167a1054149896501ae2e8c3558033008644bc3c9878b00d2011445894068087375c6e98dcb1b9a37548a78dcf214a21641cb403392ca010c6e98dcb1b9a00cc27583968087025c89787970f2622343c5881d1c4e01a40358f391e4e010c91d90ab18e1035e59e8293053e1e043198227173e2e9c3108f311baa0f1c79440bd8ea61d045d18781174d01265b68b3d082a2e5405e8ba3053e089c5cf80070d5e09f418d8b1b02da2e941548b6d047a096c12a8b55154e0d8c1db86430fce1fa43f9881102260e4c09883490402270c5558a5f00924e2205ecba5167a2db435d828306362c6c03b823d04b6))) (q (q (ReplayFast.packedGroup 6 0x14600a80b1016a02dc22584971fd638342ca80512aaa4f8c568405d802a02c4003872d0d9a42542f688ad0d324d34a8b805d00e6133c057806d15c62bcc0668add08ea3f72057caeb15e22b845748ad9158e11d43af406d8e5a1b3434c88ad0e6601b4572891d15e901ce57d8af90e662bb202ec0150162001c31f80531fba387c9228ff4803f18e44a1810a8037005405a8f250b2a3f2a00cc9d1174a018c57c4017802a134426680b1002e006449e8731036900665b8873116e5005e8b589bb00c62b4a00ac01b00ba006400a801b059600a406580bd002e1acc06781eb07b609aa00bc72d00360b2c11a801700d622fc00a801b05961cb400f932f04ee452c00d82cb002a007c8b7872d07f5007e396801b059608d400b8019002a029407082170426084401e889d0559006600a801b059601ac396801f00e6006400b88bf018a02cc1e54073803e005400d82cb00d61cb411a801704da02cc45f401f802a006c165872d00e64254135401580360b2c035872d046a005c00a80af0076098c00f8129098a0482067c6b307a207aa057c01b0596033c00a872d046a005c99d80ae819f0054396801b059608d400b806b27d622fa00ac72d027e005406783d302ed033e09f872d00360b2c12b9148802b1cb400d82cb046a005400bc113046100560658015007a033c1ea83d704ce005c03580e1021206b464340e1814a01ac007824d042e08440c38960819f029409f80290e5a031410b82131b5e07aa057c06b117d01460cb8051268501ae396870080371cb4035814b0e0202bc396813f04ae01ac2d6811f029e06ac007800902ee4c9c1eb896104220774052801b002a007408784db0a2a09147e940af80d616b43968150814f1cb40bf406b8e5a05fc396870100d61cb4053852b01c20482053c4c10e8501ae39680ed026e049c035852f028501ae08f80ed0e5a04dc0938153019e039c05384d30a4a01ac087803d02d901ae08f811d003e039c3968701025202bc03540a7823e047400f80ed0e5a04dc09381530c7201cc08c844b1ba21c040908525212a047c067811d003e0434087817b002a00f42df80a70f2e0b943f1902682a71cb42cf81438e020482093c72d01da04dc08f811d0e02049c2cf807302a6056c29081430b0d056e359802901964a4a0a9c01f0232112c013932112b623cc031892a81db1cb40a980e1824e047c08e80e70e5a05fc07080ec82a71cb4380872d02fe22fa08ec24f023904ae127807c825304a4095413787ae031208fc72d0e02047c396813702fe51ec0d681270b3e2dea08fc72d026e05fca3d81ad023d03a639680e91e2e3cf479c41378e5a16b409b81518e02052c0904137826e1cb409f85ad02ee1c041eb814b0372003c5b088c8829700240b282e0826f003c7e58009001e04dc2c78fd2826f16b40048211014a007410c872d027e05dc1eb81dd002a136c1d08701026e14dc544817d037104de39685110cee05f4260873c82572824495832b12a904a6504874b0e62255a076c72d003e32ec076802704f1049e170908701a90486090895712aa1ccc4a74121824226043a6896e82431cd43a0896c823f24444808735121d04760a98039000101ce05780290d660f6c039804302bd039e08f893b01ce24b439f87350e821cec49a8939126224dc3b0852f09960472073c11f1276039c39680c501660f541eb811d126e1cdc39c8935099624c208fc0e70e5a047c49a84c1024224b40b380c507aa0472090c11f126a131449887530e9a048208fc11f125a1d443a58121926e1e0449c411f81ce1cb42328167018a0f5449b811d0e9e12fc498411d91c6247c497806300f9039e3968009001e039c49d82e103be4b6c5d4893881cf1c1c2d680e6822701bc00e81ec81ab03540f640f780b60a7c84b934c81eb03d4085874d0e822f1207ac10b17121ccc5c340e7926224ec39c87410e6624dc4968243127103967da822d1f51038e24185f30d61037e01d8a5a81bb4924095800100fa00ec99940d99372271c195899e81930a0403040c5827e05e2059c13f016502a605a807307b24652007c00f0152400a007c1ef022e025c2d680a9016a002401480c500b6078c161828f27e2143c11180c905ca0a8c31c828b01b24cdc08886750d92003c8a9877081b310ec0de8fb681af4cdc7af8110818b05942d680b5018a032406c80d7029e06aa06cc1170152047492140d781523ac2062c0a9202e07bc08b80970152002466a8cd11df2403c7f9811d097203240c692452a6a3d6c11f87048153032405480d702ca031206bc11703de025c87c878f00620204004846d0c7a4ec48208fb4818b02a406280d70b82045c06481ef012e43e43ca90590b5a02d4004802901b23acc0a781ab01ba138423a8f611db6404477d853d228a406c12580cb035e07443dc829301bd03762d680b5029e06ac01e811703de025c87c8793103a1e3c816803108ee47cc24a80b509a60acc01481111fea3bec125805b279206bc7ac802081b3045c0f7809721f20b5c2d680b509d651040ce849509a618e46fd8fb881af045c06481ef012e0b5c2d680b50052434401a877d0af6125427084d3070218e492b85591262259c12f892500c623ac0ad814f054a3aca062c0c5019307bc0268116818b0314064952b01520b5c05a85ad022e499c2bd84950abe) (ReplayFast.packedGroup 6 0x137c038821f027600f4a8b806d00e6006a03fc43b0b561ddc362877329fe000c01480d30e2e05240458073982e05b2038c43b0b5653fc014825100ce055c00380090eee0a7c10d809d0512000c0f781351e6a545c036816d003501b618d83291591019e2d58003005210ec24f82c3051e08b428780670d9201ac9e4806d0ee648c41648437054501b621d8029000616ac24f82c3045a0a3c03386c900d61b14287806d07560b0c8a985e880db00a4151818480d707645cd40678eea1ddc60c86d903ca10e498681b729fa1c0a001c009000605cc2218fa28007002403380030345019e0358067001207bca3d92ef00da110c7d7800908864bbc9a1879520b2488c072406d82c208b4099406b8012528404d406782ae02c41278067001207bc0278223014a01ac2d584d301ba030c014806d038e01bc0ae8071070203ba038c06d00ce02c40ab824f001207bc03585ab09a6071c037815d266611ac029947b071e06b447e406f8162093c269815702564ccc1ed80d70a760b0c0a6406d80ce010e01485ab049e010c331867109fa0e02035c0b1009e019c00481ef087616940ff81a70206031c05882070b4a055c014815d225603ba033c2950011017600a8e208093005475a401f802a00a461d80428013007c004800d802a003c7ef4009803e045c00f843b00ba002405a87f68013007c0078fdb003e002405a800f087616c402e82c5009241440d7817b02e644a43cb888d0f1e40b4033800d1dbe3e842a4816907e6389c0358fce801b007c05a800f087616c402e82c5009205ec0b991290f2e22340068ed12a5e0594773400d803e002405a800f087616c402e82c5009241440d7817b02e637048948797111a1e3c816806721aa00347ee806b803e017421d80b50b620b14150406782e63f247ea8ee11f6a475ca9783df01aa3f5a02ec01f0b62012400780b50876019c0a0822918520172033c01f0b62012400780b50876061c894878f205a017411481af1d2a007c0078049087616c405a818700ba08a40d7800902e60b5c7e98a2d1dc5017600f800f009244a43c9878b0f1e009404080b5001204bc02e820d03ba029401f8067092a06547ed8fd31f963f04325853d05a23f7202ec01f016a16c402e80a911ed0176024801f001e05cc05a88d5004a0204004843b05260c94379808d0c963f6c3c78fdd1fa641047e54055802a3f7a028c0b503ba04f402d822303c616c40148009093e0b0c14793f1038e0a341518509028e1b2492980d70836041407c82d48093007c0078e04808b00540228f45038e3d1a022c79b203a1e3c013846d01023d0c79b90411e7d007e07f80310b56005400f8f46806300547a3401f8876007c7928f190062374479b81a100723d0c377805480733c640358f431ba21e6c79b81a1225e183c013879520b200a43778f3f26b250bc73484e10072125424b8f2d092207649498f5d172500e60138f3f1ba21e6c897879520b21e5c404878f24ce00e4796800b27e100e64128081002e12cc2be943103421bbca068bc3285d00c631c864b1e6e3c647928f4300563d149d8804c803f3c64027876b0162007c02281ed00a200e462d8c4d18be00c431e93b0807302c40ab8029007205b42358ba1126500e601c804f0092082a028c43b1e32007c02281a1035a01440b6805d00d70054331866d0d661ad40788c6280bb02c402780a501be00ec0ab802901de01e413d84c10de5014678c801f008a0684058876b28850116058804f0089007e058804f003e011602081ed1e75007e00f80b1023a36aa00fcdd31b962fe401482db0086371200ac06b0029006e00d8b07065627ca00dcabf156a0c8c55b401780fe53aa00ac0150036007c056801707a61cb412c8060803f1cb40bf801b802a1cb400f80b50352060426384c900364dd414a804501d22a1a00dc015002e1cb45278a570e8a1d2452a8a5327d61b2c267869b149a006a00fc015098e007a016c0610756094200fc01f04e2005c00a872d016213240ac812308660a7c0c78632803f007c0168017002a1cb405880510992048a02bc3ab073a0182028c3db0d96018433283ab0e4d00b600b80150e5a00b405786b307b61b2c334869b0162133c14f80c900ee018411380bb00b209fc2888f35271214d200fc0b50029005e00a80b5014e005c036801f024500762368825004a020424b92ef05ce47ca00cd3010f26207408d802509c64914080805e802f01b400a80b50e5a005c116801901060f5c232855727f6069421380ab03a6017200cc0150992014400c8261003a01bc02b818f002a02c400b80290d661cb431982a704d20f4407b816c80a30054261872d00da007c05784330032005c00a80b50162161c29081bb0352060403880c103c1006600b8149002a0284116806d003e02bc60b84c30016005405880070e5a545c00c82330c82014200fc4c90029005e00a80b50e5a005c2ab801f031e01cc84384c903a602643194073802a13240ea401f8e5a01b400a80b5002e155c3948111015d005e00a84c900da1cb405b81d50166127c2988073003e005a05bd0870872074c2d040b3873a1cb48618667075601b40ea85e9044e01cc057c01f01e901ce0b5839d075601b400a80b50e5a4fec02e80aa80db131c00a4019848e2bb200bc01501ea1334058801700321cd45d3819313a5)) (q (ReplayFast.packedGroup 6 0xa4364806d0a7500767e5801d08fa001c00c800f092e01dc01b80051c22014c7ff90f905ae4bbc63887970f261df4752869110121e2c03086f106e60e1409881e71f5e4a6404f80650dbe023c8028183141501de0078f36803b3f2c24b8019001e12cc23e8007008e3cdc7088cbf21f20b5c9778c710f1e1e4c3be8691104a20742e180e3003901ae8308076805300a40354079805201e200ac015012502e600a90128007000c15b40b78006202a05ac02904d102ce0019554815f005411d40ad802a50ca055c00310e102a60019486814f00a407740a380061032050c0030411027e0018410813b000c46c4099802a3eea046c0152019022e00a8e6e8113000c1024087802a3b1a041c003066101de001832c80eb000c19a4073802a3cca038c0151e09019e00a8e74804b00546314019802a000c70e806708fa001c7ed8497008e495400780251e86014c80c900319aa334497781970b56005c0e180191d621c1414b829d0f1e1e4c80788250f1620746e086f1039e006c09884ff01fa0dcc117884f1f6e3be43fe83e1100d019e7f98015000600a47ed800f1c3a019c80c90031e86192c24f822d0b56403c043811b2aaa01ac270812f1eb901b6001812f040a06bc05582211831019e0018e1d1fb6003c236808100da405c03384b9038a400c66a8cd11e86070c29e819702361e5c3c787f51eb613a427187e303664eaa036c22d201d019e001828f09fe08b470e8fdb001e12e40e290031e86021c0e1955503921e5c3c780630fc620dc16984f680c340743c9881d0f16009424b86f1078e47cc08a92668013041c2fd9430800700240018294805b00547fb401b804a005c02f86f1022a47ca002c015200d000e004800300fe006c325802d08863edc004800300fe006c325802d088616ac03090f90f2e22347d78c8d19123ee400285ef00b2389a030c009000601fc00d864b294200b202cc0e505723e8a02bc53d0bde12e4040802525fe1e3c3cc82d103123f02016c173000e05c40df846d0056026c0e2822d01024bfc5ff81c0803716ac001807f01b6002421d8067000e006c0aa86c90eee00b4191805700da0f3402c8203169202745984059935e02744d44057800601fc0338007005a0cac19485ab0876006c36481550012110ca7f80db00ae016410081fb00e201844c28083049101861e6809d00c101c64cd80a111e101864c880a111c9016602b800302aa0e7403f80db00e227241e6809d1365015e1ce8009000601fc06d820303ee01c41e6805701422ac404e8aa080af25ac04e8948805b000c00d8155001216ac0168057040607dc03a40578012271c47781fb01422662016c5ab0876006c364877700060554004807f00ce001c06d806d01460f3410189b5013a273a00dc00300fe019c003843b0b5653fc014800903de006c0398089005a1dd414f805700c201dc02c83b104fe3cd409a856b0116023404c820303fa06a453a4099801207bc0d489c704022632046c5210b09022e11e8009087e110c22480db06520c8c046820104060264045809f01e62682045c323047a002421f84430892036c896825f014e0df404580f31351029e00a87e70fda438443987130e2218f430b86590caa172c5a64099946e03cc4d8408d802a2d2c5818b45225a185c3f58b30805b000c03980890036002403f8067000e110c2d580db0eb600b404c80a706520c8c0468b49160602748968b30811b000c0468008814f000c06d807f01320024221808d01472ed45a3809d06362d648968b208133002404c912d013e028c1008b4706362c82051ca310636286204fc00906520c8c50682011605026600480990646022c04e8b49040228ca045c08b001102660048099013a2d641008a3881330264004409d802a0e5c11e8076805b10ec0018073011201fc2d594ff005200b204cca8504022ed2045cb3104022882044c0c900fd01ce00d800300fe019c003843b0b5653fc014800900e61dd4036843700e208040fd82030132022c05080a3013a0222045c009040207ec04c8003005210ec489808b013e027607982872525020e15f8082813310ec37980a113da0cac4eb406d8012000c03f8067000e110c2d5843b00d901ce00d8009000601fc0338007088616ac21d807300db01b410081fb13ee236c046d371010707bc0d4820f1f6a16447d74073800601fc0338007001216ac21d808d0106080c0fb8072811b000c03f8067000e16ac21d94ff011a05ac038408d8142000c03f8067000e10ec2d594ff00520514045c009040607ec046401b800601fc03380070036032421d85ab0ee610dc3bb94ff000600a40048449088601c410081fb0406020c04f80a1011602364cc832b131d022e00a80db252614a414386bf01e627944ee89f10ab21742041d3970a62022203fc0b1023901c6038807380e60cac03ac96901422aba039ca9701422492038c0030052002421d81f703e603649498059050e03cc500832b14e9006e2d5843b0ee6019c0048157000e006c21c805711b607ec036c06d06560c8c563406d968e0c7c576401b887616ac0ab87730006006c030807700b209fc79a8c16803710ec00d80290b5653fc0368075017101b621d800903de019c0ab8007030206a44fb401b805210ec2d594ff04a2019c0ab800700121ddc3b9800303de0a7c10d809d00fe) (q (ReplayFast.packedGroup 6 0x14007800d00dd0006006800300860002007c5ab0001001e00780070185002e00781490015003e0038011000600240058001049e01fc08b93970086005406e400d800601fa002c005000e07b2000c00300fe002400b8005000e0174006818f003a0154007800100e2019ca2588c7017207fc04340018012005c001800700ba063c00e8055001e02bc01d8013032e070c3c98795103a1f1c044812f003e02440004013800e0024001800b00ba063c00e8055001e02bc012879b0116072c03c400d8012063c00c805d000e000c00e80af059e0034097807d0526004c057806b0035007600180410119003605782cf001a005c00d8197213e022200dd01d00a90066001824e802f06bc005401385ca0022008c005000e088a005c005000e0292004c00302ad001e00180b0800b013c001c00900aa000c00c8011001200140078007004601ca003c00b0006001c04a80118006002c0098011001200b4004800504de0122009c00900a9004600180070032002c87c879710120b5c004800516f202640d0809f06e6000c003801900160b5c004802d00c20152005c05d0013002c0048e048017002c2b58003000e006487c8797111a0024002801100523f72008c0bf0017000c003801921f21e5482c878f104a1e5c3f182d7010200240028fc11fa611bc02384b3208250c47ee864b02ca063c0758f250c6650dc2c885d90bf202cc0058484801316ac00880090006004c7058019002601340158005092e385c00b8479103e4164a2840178966125c0238019009a006c41384830a024e7c015878900d200142c8853d181e183c2e3801729561b8c2b0401b800a3aec00c4017800a138c2e08019009a16440078003000e412c02991c51b6600f41498297002e007404e823522c622d4129401780320134002885328a1004e015800f0006001c00c8005010243e416b87970f1e1e4c404878b103a004c922826f002e017c8f98053052e138c00e8eab1e7e006c0cb837300623ed200ec46d0056011c1b38497104a006400284b328621a749cf40138006001c00c90f90f2a416400780051e5a3fbc9d38fa8801300440078003000a006400e80091e5a3fbc02b8ff48013000c003801921f21e4c40e802b001e004c02f901100123d1200ec0110006001c00c80051c3e013470b853d0b220072008c003000e006400890f90f26207401080270096000c0038019001e0014a8b952b002e00d47fa40278056006424a9090804302fc0088005004e065c2b580210006001c00c90f90f2620743c5879710120b5c0078005005e004c00d83731f7200c6377809e805f000c003801921f21e5c446802f0009008600180070032004487c8797111a15ac0028021005f3fd4014c5ef1c4e54bc02c4021800a09bc0098eb28023000c01780270006001c2d58019000a00dc95d8db3025a0044014803d045608bc0a492c701a2304c27f80b5046a008452c803f09c2382c1668e1e8023000c00380192a2e54ac0088ddc8053006401484ff054200c42f78e1e806311b400180051c16387c6e184b51d7a51d2014cf010006001c2368019000a382c70f8dc3096a02142a194bf1bf100260018007003243e43c782d70102002400240138006001c00c90f90f2e223400285ef0572389a005c06300e9000e001822d0382000c04b8173000a002c9b7879520b200649d382408017026c001c00300160036006803080170064116849f002600142d580511ba2020487c8f251e7e1e3c3ca846d008a14f482c90411e8a192c01c8f19060606843778029043a08942b34003800608b400c87c50f2243e489c80050032514470b40038006320c00c40038016000c002822d1c2e164429e80191c3e007611b8df88007002c00e8005003243e40cb8797045a22343f180750106000c03182e503ca06bc05085911fa6404463885591c4d002e00e8005003200cc87c81970f2e08b43f180750106000c03182e503ca06bc05085911fa602e463884e1001500ce116801900b600146fc8e1705b2522200ec005003a06640cb8df8803b001400c863d0c7208b400e80551fba38147e9807b00c900760028019045a18f400e80330dde3ee200ec01d0c7208b403680b91c2e2414032406d800a016c2c882d9014100760158639000a0064116863d2a5617242fe801d0066019402e81070171019611682c3093e016c2d58065272d00ce80881071c3d007611680190c7a0014270801d2022046c70f401d824a006411681ef00b6149c002801d1bf2385c0559489016e164409c81af14ee2c8c01981e4803b138423e8019000a075c87c80e50f2e202403682fe800b006400e8fcb001e05c470890f905ae3fa43cb878f0f2a1e64161822d111a225440487c70bb23ffc03b952b0b8e170c0478faf01f600142fe80a300db0f7c0b7400580323f2c01581711c2243e43c9881d003a3fa424f80050b56003c16b878f0f321e5c44688950f2a1f1c16185d9045a3ffc03b85c70b86023c32580290d92016c79b80fb038e01b429d84e108ee1f8c03a80630005023e6618cbf001e3cdc040846d04e64014a5885ef097217dc41d86230a8a15dc2b680a90159002e2d5849f0c96071c005802907aa3d7203bc1710032384487c87950f8e00142d5801d1fd208b4161849f00b63f2c0078f3705ae00d40d8900509c2192c0e380fb00cb) (ReplayFast.packedGroup 1 0x480070006001400040098ce20002003c6630001001600780190701000600480070002029a001c00d09f90006000800302b9000600080030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31964 : (runProg 6 (evenMask 217) (s31964,get4 s31964 0) p31964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h85 h94 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R (R Z7834 u110 110) u118 118),(R u1 Z3 1)⟩,⟨Z793,Z5081,Z793,Z793⟩,⟨Z1515,(R (R Z6059 u70 70) u94 94),Z1515,Z1515⟩,⟨Z2768,(R (R (R Z6995 u70 70) u98 98) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3789,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z967 91),Z5181,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z6487,Z1786,Z1786⟩,⟨(R u121 Z2945 121),(R Z7235 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z499,(R Z4757 u8 8),Z499,Z499⟩,⟨Z1182,Z5421,Z1182,Z1182⟩,⟨Z2181,(R (R Z6728 u70 70) u118 118),Z2181,Z2181⟩,⟨(R (R (R Z3208 u94 94) u110 110) u118 118),Z7397,(R (R (R Z3208 u94 94) u110 110) u118 118),(R (R (R Z3208 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z674,(R Z4903 u8 8),Z674,Z674⟩,⟨Z1330,Z5737,Z1330,Z1330⟩,⟨Z2418,(R Z6847 u98 98),Z2418,Z2418⟩,⟨Z3337,(R (R Z7649 u98 98) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3639,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z823,Z5102,Z823,Z823⟩,⟨(R u27 Z1570 27),(R (R Z6155 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2824,(R (R (R Z7033 u52 52) u70 70) u116 116),Z2824,Z2824⟩⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,⟨(R Z1013 u52 52),Z5240,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u104 Z1851 104),(R Z6551 u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2978 121),Z7263,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4785 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1208,Z5490,Z1208,Z1208⟩,⟨(R u108 Z2259 108),Z6755,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3257,(R (R Z7447 u98 98) u110 110),Z3257,Z3257⟩⟩,⟨⟨Z691,Z4952,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5782,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2467 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3386,(R (R (R Z7691 u94 94) u98 98) u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z892,Z5132,Z892,Z892⟩,⟨Z1618,Z6286,Z1618,Z1618⟩,⟨Z2874,(R Z7136 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R Z400 u70 70),Z3873,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5324,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u102 Z2049 102) 104),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7303 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4818 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1236,Z5549,Z1236,Z1236⟩,⟨(R u37 Z2284 37),(R Z6783 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3274,(R Z7480 u118 118),Z3274,Z3274⟩⟩,⟨⟨Z738,Z5014,Z738,Z738⟩,⟨(R u27 Z1400 27),Z5869,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2541,(R (R Z6926 u70 70) u110 110),Z2541,Z2541⟩,⟨Z3467,(R (R (R Z7737 u52 52) u98 98) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨Z924,Z5155,Z924,Z924⟩,⟨(R Z1653 u94 94),Z6346,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2929 57),(R Z7191 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z472,(R Z4735 u8 8),Z472,Z472⟩,⟨(R u85 Z1122 85),Z5383,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2117,(R (R Z6697 u52 52) u116 116),Z2117,Z2117⟩,⟨Z3161,(R Z7357 u98 98),Z3161,Z3161⟩⟩,⟨⟨Z618,(R Z4874 u8 8),Z618,Z618⟩,⟨Z1253,Z5671,Z1253,Z1253⟩,⟨(R Z2350 u38 38),(R Z6823 u110 110),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3301,(R (R (R Z7527 u52 52) u98 98) u116 116),Z3301,Z3301⟩⟩,⟨⟨Z766,Z5062,Z766,Z766⟩,⟨Z1450,(R (R Z6014 u52 52) u116 116),Z1450,Z1450⟩,⟨(R Z2618 u52 52),(R (R Z6956 u70 70) u118 118),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3547,(R (R Z7766 u98 98) u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R (R Z7840 u110 110) u118 118),(R u1 Z10 1)⟩,⟨(R Z801 u8 8),Z5086,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1520,(R (R Z6078 u70 70) u110 110),Z1520,Z1520⟩,⟨(R Z2777 u38 38),(R (R Z7003 u70 70) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3813,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z977 91),Z5189,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,(R (R (R Z6517 u52 52) u94 94) u116 116),Z1791,Z1791⟩,⟨(R u57 Z2950 57),(R (R Z7242 u94 94) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z506,(R Z4762 u8 8),Z506,Z506⟩,⟨(R u85 Z1187 85),Z5436,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2198 108),Z6734,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3219,(R Z7428 u110 110),Z3219,Z3219⟩⟩,⟨⟨Z678,Z4910,Z678,Z678⟩,⟨(R Z1354 u94 94),Z5749,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6853 u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3352,(R Z7657 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z828,Z5106,Z828,Z828⟩,⟨(R u91 Z1584 91),Z6166,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2831,(R (R Z7049 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3839,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1021,Z5270,Z1021,Z1021⟩,⟨(R u37 Z1880 37),(R (R Z6558 u98 98) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2982 121),(R Z7281 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4795 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1216,Z5496,Z1216,Z1216⟩,⟨(R u108 Z2265 108),(R Z6761 u118 118),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3262,(R Z7451 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z4966,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u91 Z1385 91),Z5788,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2471,(R Z6901 u70 70),Z2471,Z2471⟩,⟨Z3403,(R (R (R Z7701 u52 52) u94 94) u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z901,Z5137,Z901,Z901⟩,⟨Z1623,(R Z6310 u98 98),Z1623,Z1623⟩,⟨(R (R Z2885 u40 40) u52 52),(R (R Z7163 u52 52) u116 116),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5336,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u104 (R u102 Z2053 102) 104),(R (R Z6674 u52 52) u116 116),(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨(R u108 Z3097 108),(R Z7337 u110 110),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4831 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1241,Z5569,Z1241,Z1241⟩,⟨(R u37 Z2291 37),(R (R Z6789 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3278,(R Z7486 u118 118),Z3278,Z3278⟩⟩,⟨⟨Z752,Z5039,Z752,Z752⟩,⟨(R u27 Z1404 27),Z5961,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2560,(R (R Z6935 u70 70) u94 94),Z2560,Z2560⟩,⟨Z3475,(R (R Z7754 u98 98) u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3759,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z930,Z5162,Z930,Z930⟩,⟨Z1657,(R Z6377 u110 110),Z1657,Z1657⟩,⟨(R u121 Z2933 121),(R (R Z7198 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z481,(R Z4741 u8 8),Z481,Z481⟩,⟨Z1156,Z5397,Z1156,Z1156⟩,⟨Z2134,(R Z6703 u118 118),Z2134,Z2134⟩,⟨Z3173,(R Z7361 u98 98),Z3173,Z3173⟩⟩,⟨⟨Z642,(R Z4885 u8 8),Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5711,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2355 u38 38),Z6827,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3308,(R (R Z7554 u110 110) u118 118),Z3308,Z3308⟩⟩,⟨⟨Z773,Z5066,Z773,Z773⟩,⟨(R Z1473 u21 21),(R Z6018 u118 118),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2642 u116 116),(R (R Z6976 u70 70) u110 110),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3564,(R (R (R Z7783 u52 52) u110 110) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R (R Z7844 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z806,Z5092,Z806,Z806⟩,⟨Z1526,(R (R (R Z6086 u52 52) u70 70) u116 116),Z1526,Z1526⟩,⟨Z2807,(R (R (R (R Z7023 u52 52) u70 70) u110 110) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z320,Z3820,Z320,Z320⟩,⟨Z985,Z5194,Z985,Z985⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6533 u98 98),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 Z2954 57),(R (R Z7251 u98 98) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z511,(R Z4767 u8 8),Z511,Z511⟩,⟨Z1193,Z5454,Z1193,Z1193⟩,⟨Z2222,(R (R Z6744 u52 52) u116 116),Z2222,Z2222⟩,⟨Z3234,Z7432,Z3234,Z3234⟩⟩,⟨⟨Z682,Z4924,Z682,Z682⟩,⟨(R u27 Z1364 27),Z5760,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2439,(R Z6872 u110 110),Z2439,Z2439⟩,⟨Z3373,(R (R Z7675 u110 110) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z852 u21 21),Z5111,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1591 91),(R (R Z6217 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7091 u52 52) u116 116),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R u104 Z386 104),Z3858,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1032,Z5295,Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6587 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7287 u52 52) u116 116) u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z570,(R Z4806 u8 8),Z570,Z570⟩,⟨(R Z1225 u8 8),Z5514,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2269 108),(R Z6769 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3266,Z7459,Z3266,Z3266⟩⟩,⟨⟨Z725,Z4978,Z725,Z725⟩,⟨(R u91 Z1390 91),Z5816,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2481 104),(R (R Z6911 u70 70) u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3432,(R (R (R Z7720 u94 94) u110 110) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,Z5142,Z908,Z908⟩,⟨Z1631,(R Z6328 u110 110),Z1631,Z1631⟩,⟨(R u104 Z2905 104),(R Z7171 u118 118),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1108,Z5366,Z1108,Z1108⟩,⟨(R u104 Z2057 104),(R (R (R Z6689 u52 52) u116 116) u118 118),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3111 57),(R (R Z7343 u94 94) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z605,(R Z4855 u8 8),Z605,Z605⟩,⟨Z1245,Z5598,Z1245,Z1245⟩,⟨Z2330,(R Z6795 u94 94),Z2330,Z2330⟩,⟨Z3282,(R (R Z7508 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨Z757,Z5052,Z757,Z757⟩,⟨(R u91 Z1424 91),(R Z5991 u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R (R Z6942 u52 52) u70 70) u116 116),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,⟨Z3495,(R (R Z7758 u98 98) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨Z934,Z5171,Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6387 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2937 121),(R Z7205 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z485,(R Z4748 u8 8),Z485,Z485⟩,⟨Z1173,Z5402,Z1173,Z1173⟩,⟨(R Z2138 u44 44),(R Z6715 u70 70),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3179,(R (R Z7385 u110 110) u118 118),Z3179,Z3179⟩⟩,⟨⟨(R Z665 u69 69),(R Z4891 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5715,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R Z6834 u94 94),Z2389,Z2389⟩,⟨Z3313,(R (R Z7563 u52 52) u116 116),Z3313,Z3313⟩⟩,⟨⟨Z778,Z5071,Z778,Z778⟩,⟨Z1501,Z6023,Z1501,Z1501⟩,⟨(R u37 Z2706 37),(R Z6981 u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3570,(R Z7788 u118 118),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R (R Z7850 u52 52) u116 116) u118 118),(R u65 Z22 65)⟩,⟨Z815,Z5098,Z815,Z815⟩,⟨(R u27 Z1560 27),(R Z6126 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2813,(R (R Z7028 u70 70) u118 118),Z2813,Z2813⟩⟩,⟨⟨(R Z324 u8 8),Z3826,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1000,Z5204,Z1000,Z1000⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6545 u98 98) u110 110),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2974 121),(R Z7259 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4777 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1202,Z5466,Z1202,Z1202⟩,⟨(R u108 Z2253 108),Z6750,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3245,(R (R (R Z7440 u52 52) u94 94) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z687,Z4933,Z687,Z687⟩,⟨(R u27 Z1377 27),Z5772,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2458 u44 44),Z6876,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3380,(R (R (R Z7682 u52 52) u116 116) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5123,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),Z6226,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2859,(R Z7128 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z396,Z3862,Z396,Z396⟩,⟨(R Z1039 u116 116),Z5317,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1972 37),Z6595,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7292,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z582,(R Z4811 u8 8),Z582,Z582⟩,⟨Z1231,Z5545,Z1231,Z1231⟩,⟨(R u108 Z2274 108),(R Z6776 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3270,(R (R Z7476 u110 110) u118 118),Z3270,Z3270⟩⟩,⟨⟨Z731,Z5005,Z731,Z731⟩,⟨(R u27 Z1396 27),Z5849,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2497 57),(R Z6920 u70 70),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3441,(R (R (R Z7728 u52 52) u94 94) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z914,Z5148,Z914,Z914⟩,⟨Z1649,(R (R Z6336 u52 52) u116 116),Z1649,Z1649⟩,⟨(R u57 Z2923 57),(R Z7182 u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z455,Z4525,Z455,Z455⟩,⟨Z1112,Z5375,Z1112,Z1112⟩,⟨(R u57 Z2074 57),(R (R Z6693 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3132 121),(R (R Z7350 u94 94) u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4861 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1249,Z5634,Z1249,Z1249⟩,⟨Z2341,(R (R Z6802 u52 52) u116 116),Z2341,Z2341⟩,⟨Z3290,(R (R (R Z7518 u52 52) u94 94) u116 116),Z3290,Z3290⟩⟩,⟨⟨Z761,Z5058,Z761,Z761⟩,⟨(R u91 Z1428 91),(R Z6007 u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2594,(R Z6947 u70 70),Z2594,Z2594⟩,⟨Z3536,(R Z7762 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z190,Z3780,Z190,Z190⟩,⟨(R u27 Z941 27),Z5176,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u38 38),(R (R Z6478 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2941 121),Z7229,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z492,(R Z4753 u8 8),Z492,Z492⟩,⟨(R u85 Z1177 85),Z5413,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2147 108),(R Z6722 u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3184,(R (R (R Z7392 u52 52) u116 116) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4899 u8 8),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1323,Z5724,Z1323,Z1323⟩,⟨Z2401,(R Z6843 u98 98),Z2401,Z2401⟩,⟨Z3317,(R Z7643 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z784,Z5076,Z784,Z784⟩,⟨Z1510,(R Z6044 u70 70),Z1510,Z1510⟩,⟨Z2755,(R (R (R (R Z6988 u52 52) u70 70) u94 94) u116 116),Z2755,Z2755⟩,⟨Z3577,(R Z7794 u118 118),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R (R (R (R Z7837 u52 52) u110 110) u116 116) u118 118),(R u1 Z5 1)⟩,⟨Z796,Z5082,Z796,Z796⟩,⟨Z1516,(R (R Z6060 u70 70) u94 94),Z1516,Z1516⟩,⟨Z2771,(R (R Z6996 u70 70) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3792,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z970 91),Z5182,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,(R Z6498 u94 94),Z1787,Z1787⟩,⟨Z2946,Z7236,Z2946,Z2946⟩⟩,⟨⟨Z501,(R Z4758 u8 8),Z501,Z501⟩,⟨Z1183,Z5424,Z1183,Z1183⟩,⟨(R Z2193 u44 44),(R Z6729 u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R (R Z3209 u94 94) u110 110) u118 118),(R (R Z7407 u52 52) u116 116),(R (R (R Z3209 u94 94) u110 110) u118 118),(R (R (R Z3209 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z675,Z4904,Z675,Z675⟩,⟨Z1331,Z5741,Z1331,Z1331⟩,⟨Z2427,(R Z6850 u110 110),Z2427,Z2427⟩,⟨Z3339,(R Z7650 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z825,Z5103,Z825,Z825⟩,⟨(R u27 Z1571 27),(R (R Z6156 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2827,(R (R Z7034 u70 70) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z343,Z3833,Z343,Z343⟩,⟨(R Z1014 u52 52),Z5258,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1853 108),(R (R (R Z6554 u52 52) u98 98) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2979 121),Z7264,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4788 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1210,Z5491,Z1210,Z1210⟩,⟨(R u108 Z2260 108),(R Z6758 u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3258,(R Z7448 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z698,Z4955,Z698,Z698⟩,⟨(R u91 Z1382 91),Z5783,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2468 108),(R Z6881 u118 118),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3388,(R (R (R (R Z7693 u52 52) u94 94) u98 98) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z5134,Z894,Z894⟩,⟨Z1620,(R Z6306 u94 94),Z1620,Z1620⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7141 u52 52) u116 116),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5326,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u104 (R u102 Z2050 102) 104),(R (R (R Z6659 u52 52) u110 110) u116 116),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7304 u118 118),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z593,(R Z4821 u8 8),Z593,Z593⟩,⟨Z1238,Z5550,Z1238,Z1238⟩,⟨(R u37 Z2285 37),Z6784,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3275,(R (R (R Z7483 u52 52) u116 116) u118 118),Z3275,Z3275⟩⟩,⟨⟨Z739,Z5017,Z739,Z739⟩,⟨(R u27 Z1401 27),Z5870,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2547,(R (R (R Z6928 u52 52) u70 70) u116 116),Z2547,Z2547⟩,⟨Z3469,(R (R Z7738 u98 98) u118 118),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z161,Z3754,Z161,Z161⟩,⟨Z925,Z5156,Z925,Z925⟩,⟨(R Z1654 u94 94),Z6348,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2930 121),(R Z7192 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z475,(R Z4736 u8 8),Z475,Z475⟩,⟨(R (R (R Z1147 u70 70) u94 94) u118 118),Z5388,(R (R (R Z1147 u70 70) u94 94) u118 118),(R (R (R Z1147 u70 70) u94 94) u118 118)⟩,⟨Z2122,(R (R Z6698 u52 52) u116 116),Z2122,Z2122⟩,⟨Z3166,(R (R (R Z7358 u52 52) u98 98) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z621,(R Z4876 u8 8),Z621,Z621⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5689,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),Z6824,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3303,(R Z7529 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z768,Z5063,Z768,Z768⟩,⟨Z1457,(R (R Z6015 u52 52) u116 116),Z1457,Z1457⟩,⟨Z2632,(R (R Z6971 u70 70) u94 94),Z2632,Z2632⟩,⟨Z3550,(R (R Z7767 u98 98) u118 118),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3604,(R (R Z7841 u110 110) u118 118),(R u1 Z11 1)⟩,⟨(R Z803 u8 8),Z5087,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,(R (R Z6080 u70 70) u110 110),Z1521,Z1521⟩,⟨(R Z2778 u38 38),(R (R (R Z7005 u52 52) u70 70) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3814,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z979 91),Z5190,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,(R (R (R Z6518 u52 52) u94 94) u116 116),Z1799,Z1799⟩,⟨(R u57 Z2951 57),(R (R (R Z7244 u52 52) u94 94) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z507,(R Z4764 u8 8),Z507,Z507⟩,⟨(R u85 Z1188 85),Z5437,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2201 108),Z6736,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3231,Z7429,Z3231,Z3231⟩⟩,⟨⟨Z679,Z4914,Z679,Z679⟩,⟨(R Z1355 u94 94),Z5750,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2433 u103 103),(R Z6869 u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3353,Z7658,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z829,Z5107,Z829,Z829⟩,⟨(R u91 Z1585 91),(R Z6194 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2837,(R Z7050 u118 118),Z2837,Z2837⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3840,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1026,Z5273,Z1026,Z1026⟩,⟨(R u37 Z1881 37),(R Z6562 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7283 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4797 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1219,Z5497,Z1219,Z1219⟩,⟨(R u108 Z2266 108),Z6762,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3263,(R Z7452 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z4969,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R u91 Z1387 91),Z5798,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z6902 u70 70),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3408,(R Z7703 u94 94),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z904,Z5138,Z904,Z904⟩,⟨Z1626,(R Z6311 u98 98),Z1626,Z1626⟩,⟨(R u104 Z2893 104),(R (R (R Z7167 u52 52) u116 116) u118 118),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1095,Z5338,Z1095,Z1095⟩,⟨(R u104 Z2054 104),(R (R Z6675 u52 52) u116 116),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R Z3100 u116 116),(R (R Z7339 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z602,(R Z4838 u8 8),Z602,Z602⟩,⟨Z1242,Z5571,Z1242,Z1242⟩,⟨(R u37 Z2294 37),(R Z6790 u118 118),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3279,(R Z7487 u118 118),Z3279,Z3279⟩⟩,⟨⟨Z753,Z5040,Z753,Z753⟩,⟨(R u91 Z1421 91),Z5963,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2563 u52 52),(R (R Z6936 u70 70) u98 98),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3479,(R (R (R (R Z7755 u52 52) u98 98) u110 110) u116 116),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3760,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z931,Z5163,Z931,Z931⟩,⟨(R Z1658 u94 94),(R Z6379 u110 110),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2934 121),(R Z7199 u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z482,(R Z4744 u8 8),Z482,Z482⟩,⟨Z1158,Z5398,Z1158,Z1158⟩,⟨Z2135,Z6710,Z2135,Z2135⟩,⟨Z3174,(R (R Z7366 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨Z643,(R Z4886 u8 8),Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5712,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,(R (R Z6829 u94 94) u98 98),Z2382,Z2382⟩,⟨Z3309,(R (R Z7557 u52 52) u116 116),Z3309,Z3309⟩⟩,⟨⟨Z775,Z5067,Z775,Z775⟩,⟨(R u85 Z1487 85),(R Z6019 u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2644 u116 116),(R (R (R Z6978 u52 52) u70 70) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3566,(R (R Z7784 u110 110) u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7845 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z809,Z5093,Z809,Z809⟩,⟨Z1553,(R (R (R Z6088 u52 52) u70 70) u116 116),Z1553,Z1553⟩,⟨Z2808,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2808,Z2808⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z989,Z5197,Z989,Z989⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6534 u98 98),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2955 57),(R (R (R Z7253 u52 52) u98 98) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z512,(R Z4768 u8 8),Z512,Z512⟩,⟨Z1194,Z5458,Z1194,Z1194⟩,⟨(R u108 Z2250 108),(R Z6745 u118 118),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3236,(R (R Z7434 u94 94) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z684,Z4926,Z684,Z684⟩,⟨(R u27 Z1365 27),Z5767,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2445,(R Z6873 u110 110),Z2445,Z2445⟩,⟨Z3375,(R Z7676 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3660,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z859 65),Z5112,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),(R (R Z6218 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7108 u98 98),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨Z1036,Z5303,Z1036,Z1036⟩,⟨(R u37 Z1969 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7288 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z576,(R Z4807 u8 8),Z576,Z576⟩,⟨(R Z1226 u8 8),Z5522,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2270 108),(R Z6773 u110 110),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3267,Z7460,Z3267,Z3267⟩⟩,⟨⟨Z726,Z4984,Z726,Z726⟩,⟨(R u91 Z1391 91),Z5839,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2488,(R (R (R Z6913 u52 52) u70 70) u116 116),Z2488,Z2488⟩,⟨Z3433,(R (R Z7721 u94 94) u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z909,Z5144,Z909,Z909⟩,⟨Z1640,(R (R Z6333 u52 52) u116 116),Z1640,Z1640⟩,⟨(R (R Z2907 u116 116) u118 118),Z7173,(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1109,Z5369,Z1109,Z1109⟩,⟨(R u104 (R Z2062 u103 103) 104),(R (R (R Z6690 u52 52) u116 116) u118 118),(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨(R u57 Z3112 57),(R Z7344 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4856 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1246,Z5602,Z1246,Z1246⟩,⟨Z2332,(R Z6796 u98 98),Z2332,Z2332⟩,⟨Z3283,(R Z7509 u118 118),Z3283,Z3283⟩⟩,⟨⟨Z758,Z5053,Z758,Z758⟩,⟨(R u91 Z1425 91),Z5993,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R Z6943 u70 70) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩,⟨Z3508,(R (R (R Z7759 u52 52) u98 98) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z184,Z3774,Z184,Z184⟩,⟨Z935,Z5172,Z935,Z935⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6388 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2938 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z486,(R Z4749 u8 8),Z486,Z486⟩,⟨(R Z1174 u21 21),Z5406,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2140 u44 44),(R Z6716 u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3180,(R Z7386 u110 110),Z3180,Z3180⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4892 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1307,Z5716,Z1307,Z1307⟩,⟨Z2391,(R (R (R Z6835 u52 52) u94 94) u116 116),Z2391,Z2391⟩,⟨Z3314,(R (R Z7633 u94 94) u98 98),Z3314,Z3314⟩⟩,⟨⟨Z780,Z5072,Z780,Z780⟩,⟨Z1504,(R Z6030 u70 70),Z1504,Z1504⟩,⟨(R u37 Z2708 37),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3572,(R (R (R Z7791 u52 52) u116 116) u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7851 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z817,Z5099,Z817,Z817⟩,⟨(R u27 Z1564 27),(R Z6129 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2815,(R Z7030 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z326,Z3828,Z326,Z326⟩,⟨Z1001,Z5216,Z1001,Z1001⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z6546 u98 98) u110 110),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2975 121),Z7260,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4780 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1203,Z5469,Z1203,Z1203⟩,⟨(R u108 Z2255 108),Z6752,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3246,(R (R Z7441 u94 94) u118 118),Z3246,Z3246⟩⟩,⟨⟨Z688,Z4934,Z688,Z688⟩,⟨(R u91 Z1378 91),Z5773,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2460 u40 40) u44 44),Z6877,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3382,(R (R Z7683 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5128,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1606,Z6232,Z1606,Z1606⟩,⟨Z2861,(R Z7132 u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u104 Z397 104),Z3863,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1040 u116 116),Z5320,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1973 37),Z6596,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3052,(R Z7296 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z587 u44 44),(R Z4812 u8 8),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1232,Z5546,Z1232,Z1232⟩,⟨(R u108 Z2275 108),Z6779,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3271,(R Z7477 u110 110),Z3271,Z3271⟩⟩,⟨⟨Z732,Z5008,Z732,Z732⟩,⟨(R u27 Z1397 27),Z5850,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2511,(R (R Z6921 u70 70) u94 94),Z2511,Z2511⟩,⟨Z3443,(R (R (R Z7729 u52 52) u94 94) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,Z5150,Z920,Z920⟩,⟨Z1650,(R Z6340 u118 118),Z1650,Z1650⟩,⟨(R u57 Z2924 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z459,Z4585,Z459,Z459⟩,⟨Z1113,Z5378,Z1113,Z1113⟩,⟨(R u121 Z2093 121),(R (R Z6694 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3138 121),(R Z7351 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4866 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1250,Z5641,Z1250,Z1250⟩,⟨Z2342,(R Z6803 u118 118),Z2342,Z2342⟩,⟨Z3291,(R (R Z7519 u94 94) u118 118),Z3291,Z3291⟩⟩,⟨⟨Z763,Z5059,Z763,Z763⟩,⟨(R u91 Z1429 91),Z6009,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2606,(R (R Z6948 u70 70) u94 94),Z2606,Z2606⟩,⟨Z3543,(R (R (R (R Z7763 u52 52) u98 98) u116 116) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z191,Z3784,Z191,Z191⟩,⟨(R u27 Z945 27),Z5177,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),(R (R Z6479 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2942 121),(R Z7232 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z495,(R Z4754 u8 8),Z495,Z495⟩,⟨(R u85 Z1178 85),Z5414,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2159 108),(R (R Z6725 u70 70) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7393 u52 52) u116 116),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z671,(R Z4900 u8 8),Z671,Z671⟩,⟨Z1324,Z5734,Z1324,Z1324⟩,⟨Z2403,(R (R (R Z6844 u52 52) u98 98) u116 116),Z2403,Z2403⟩,⟨Z3321,(R (R Z7646 u98 98) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z787,Z5077,Z787,Z787⟩,⟨Z1511,(R Z6046 u70 70),Z1511,Z1511⟩,⟨Z2758,(R (R (R Z6989 u70 70) u94 94) u118 118),Z2758,Z2758⟩,⟨Z3578,(R Z7795 u118 118),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3601,(R (R (R Z7838 u52 52) u110 110) u116 116),(R u1 Z6 1)⟩,⟨(R Z798 u8 8),Z5084,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1518,(R (R Z6062 u70 70) u98 98),Z1518,Z1518⟩,⟨(R Z2774 u38 38),(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3810,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z971 91),Z5187,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,(R (R Z6510 u94 94) u110 110),Z1788,Z1788⟩,⟨(R u57 Z2948 57),(R (R Z7238 u94 94) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z503,(R Z4759 u8 8),Z503,Z503⟩,⟨Z1184,Z5425,Z1184,Z1184⟩,⟨(R Z2194 u44 44),(R Z6730 u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u118 118),Z7410,(R (R (R Z3210 u94 94) u110 110) u118 118),(R (R (R Z3210 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z676,Z4905,Z676,Z676⟩,⟨Z1347,Z5747,Z1347,Z1347⟩,⟨(R (R Z2429 u103 103) u109 109),Z6851,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3341,(R Z7654 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z826,Z5104,Z826,Z826⟩,⟨(R u27 Z1572 27),(R Z6158 u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2829,(R (R Z7035 u70 70) u118 118),Z2829,Z2829⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3835,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1016,Z5261,Z1016,Z1016⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R Z6555 u52 52) u98 98) u116 116),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z7279 u52 52) u110 110) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4792 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨(R u108 Z2261 108),Z6759,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3259,(R (R (R Z7449 u52 52) u98 98) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4960,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u91 Z1383 91),Z5784,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2469 104),(R Z6882 u118 118),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3390,(R (R Z7695 u94 94) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z896,Z5135,Z896,Z896⟩,⟨Z1621,(R Z6308 u94 94),Z1621,Z1621⟩,⟨(R Z2881 u52 52),(R Z7142 u118 118),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5330,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u104 (R u102 Z2051 102) 104),(R (R (R Z6660 u52 52) u110 110) u116 116),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u108 Z3090 108),(R (R Z7316 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4822 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1239,Z5567,Z1239,Z1239⟩,⟨(R u37 Z2287 37),(R Z6787 u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3276,(R (R Z7484 u52 52) u116 116),Z3276,Z3276⟩⟩,⟨⟨Z749,Z5020,Z749,Z749⟩,⟨(R u27 Z1402 27),Z5871,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2551,(R Z6932 u70 70),Z2551,Z2551⟩,⟨Z3470,(R Z7739 u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z927,Z5158,Z927,Z927⟩,⟨(R Z1655 u94 94),(R Z6358 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2931 121),Z7193,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z478,(R Z4738 u8 8),Z478,Z478⟩,⟨Z1148,Z5389,Z1148,Z1148⟩,⟨Z2124,(R (R Z6699 u52 52) u116 116),Z2124,Z2124⟩,⟨Z3167,(R (R Z7359 u98 98) u118 118),Z3167,Z3167⟩⟩,⟨⟨Z622,(R Z4882 u8 8),Z622,Z622⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5696,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),(R (R Z6825 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3305,(R (R Z7535 u52 52) u116 116),Z3305,Z3305⟩⟩,⟨⟨Z770,Z5064,Z770,Z770⟩,⟨Z1463,(R (R Z6016 u52 52) u116 116),Z1463,Z1463⟩,⟨Z2639,(R (R Z6972 u70 70) u98 98),Z2639,Z2639⟩,⟨Z3551,(R Z7768 u98 98),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7842 u110 110),(R u1 Z12 1)⟩,⟨Z804,Z5088,Z804,Z804⟩,⟨Z1524,(R Z6082 u70 70),Z1524,Z1524⟩,⟨(R Z2779 u38 38),(R (R Z7006 u70 70) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3816,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z980 91),Z5191,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z6519 u52 52) u94 94) u116 116),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u57 Z2952 57),(R (R Z7245 u94 94) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z508,(R Z4765 u8 8),Z508,Z508⟩,⟨(R u85 Z1189 85),Z5440,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2203 108),(R Z6742 u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3232,(R (R Z7430 u52 52) u116 116),Z3232,Z3232⟩⟩,⟨⟨Z680,Z4917,Z680,Z680⟩,⟨(R Z1356 u94 94),Z5751,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2435,(R (R (R Z6870 u52 52) u110 110) u116 116),Z2435,Z2435⟩,⟨Z3359,(R Z7673 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z830,Z5108,Z830,Z830⟩,⟨(R u91 Z1586 91),Z6197,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2839,(R (R Z7064 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z384,Z3841,Z384,Z384⟩,⟨Z1027,Z5276,Z1027,Z1027⟩,⟨(R u37 Z1882 37),(R (R Z6585 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7284 u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z560,(R Z4802 u8 8),Z560,Z560⟩,⟨(R Z1222 u8 8),Z5498,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2267 108),Z6767,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3264,(R (R Z7457 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z4972,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u91 Z1388 91),Z5812,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R Z6906 u70 70) u94 94),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3415,(R (R Z7718 u94 94) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z905,Z5139,Z905,Z905⟩,⟨Z1628,(R Z6312 u98 98),Z1628,Z1628⟩,⟨Z2894,(R (R Z7168 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,⟨Z1106,Z5353,Z1106,Z1106⟩,⟨(R u104 Z2055 104),(R (R Z6676 u52 52) u116 116),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u57 Z3106 57),(R Z7340 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z603,(R Z4849 u8 8),Z603,Z603⟩,⟨Z1243,Z5572,Z1243,Z1243⟩,⟨(R u37 Z2296 37),Z6792,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3280,(R Z7501 u94 94),Z3280,Z3280⟩⟩,⟨⟨Z754,Z5041,Z754,Z754⟩,⟨(R u91 Z1422 91),(R Z5989 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2565 u52 52),(R (R Z6940 u70 70) u110 110),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3483,(R (R (R Z7756 u98 98) u110 110) u118 118),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3762,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z932,Z5164,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6385 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2935 121),Z7200,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z483,(R Z4745 u8 8),Z483,Z483⟩,⟨Z1167,Z5399,Z1167,Z1167⟩,⟨Z2136,Z6712,Z2136,Z2136⟩,⟨Z3175,(R Z7367 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z645,(R Z4887 u8 8),Z645,Z645⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5713,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2385,(R Z6830 u94 94),Z2385,Z2385⟩,⟨Z3310,(R (R (R Z7561 u52 52) u116 116) u118 118),Z3310,Z3310⟩⟩,⟨⟨Z776,Z5069,Z776,Z776⟩,⟨(R u85 Z1493 85),(R Z6020 u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2645 u116 116),(R (R Z6979 u70 70) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3568,(R Z7785 u110 110),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7846 u118 118),(R u65 Z19 65)⟩,⟨Z811,Z5095,Z811,Z811⟩,⟨(R u27 Z1558 27),(R Z6094 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2810,(R (R Z7025 u70 70) u110 110),Z2810,Z2810⟩⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z992,Z5198,Z992,Z992⟩,⟨Z1818,(R Z6535 u98 98),Z1818,Z1818⟩,⟨(R u57 Z2956 57),(R (R Z7254 u98 98) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4773 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1199,Z5460,Z1199,Z1199⟩,⟨(R u108 Z2251 108),Z6746,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3239,(R Z7435 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z685,Z4927,Z685,Z685⟩,⟨(R u27 Z1371 27),Z5770,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2451,(R (R Z6874 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3376,(R (R Z7678 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5113,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7114 u52 52) u116 116),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u104 Z388 104),Z3860,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1037 u116 116),Z5313,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1970 37),(R Z6590 u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7289 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z577,(R Z4809 u8 8),Z577,Z577⟩,⟨(R Z1227 u8 8),Z5532,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2271 108),Z6774,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3268,(R Z7474 u110 110),Z3268,Z3268⟩⟩,⟨⟨Z728,Z4987,Z728,Z728⟩,⟨(R u91 Z1393 91),Z5847,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2490 57),(R (R Z6914 u70 70) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3437,(R (R (R Z7723 u52 52) u94 94) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z910,Z5145,Z910,Z910⟩,⟨Z1641,(R (R Z6334 u52 52) u116 116),Z1641,Z1641⟩,⟨(R u57 Z2915 57),(R Z7177 u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3979 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1110,Z5371,Z1110,Z1110⟩,⟨(R u57 Z2067 57),(R (R (R Z6691 u52 52) u116 116) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3118 57),(R (R Z7347 u94 94) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4857 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1247,Z5613,Z1247,Z1247⟩,⟨Z2335,(R Z6800 u110 110),Z2335,Z2335⟩,⟨Z3284,(R (R Z7512 u94 94) u98 98),Z3284,Z3284⟩⟩,⟨⟨Z759,Z5056,Z759,Z759⟩,⟨(R u91 Z1426 91),Z5995,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6944 u70 70),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3509,(R (R Z7760 u98 98) u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,⟨Z936,Z5174,Z936,Z936⟩,⟨Z1726,(R Z6390 u118 118),Z1726,Z1726⟩,⟨(R u121 Z2939 121),Z7214,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z488,(R Z4751 u8 8),Z488,Z488⟩,⟨(R u85 Z1175 85),Z5407,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2141 u44 44),(R Z6719 u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3181,(R (R Z7388 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4897 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1318,Z5721,Z1318,Z1318⟩,⟨Z2392,(R Z6839 u98 98),Z2392,Z2392⟩,⟨Z3315,(R (R (R Z7639 u52 52) u94 94) u116 116),Z3315,Z3315⟩⟩,⟨⟨Z781,Z5073,Z781,Z781⟩,⟨Z1507,(R Z6042 u70 70),Z1507,Z1507⟩,⟨(R u37 Z2712 37),(R (R Z6983 u70 70) u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3574,(R (R Z7792 u52 52) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z820,Z5100,Z820,Z820⟩,⟨(R u27 Z1565 27),(R (R Z6153 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2819,(R (R (R (R Z7031 u52 52) u70 70) u116 116) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z331,Z3829,Z331,Z331⟩,⟨Z1006,Z5224,Z1006,Z1006⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R Z6547 u98 98) u110 110),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2976 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4783 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1205,Z5472,Z1205,Z1205⟩,⟨(R u108 Z2256 108),(R Z6753 u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3247,(R Z7442 u94 94),Z3247,Z3247⟩⟩,⟨⟨Z689,Z4937,Z689,Z689⟩,⟨(R u91 Z1379 91),Z5778,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R (R Z6878 u52 52) u116 116) u118 118),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3384,(R (R Z7684 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z5129,Z883,Z883⟩,⟨Z1608,(R Z6254 u98 98),Z1608,Z1608⟩,⟨Z2863,(R (R (R Z7133 u52 52) u98 98) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u104 Z398 104),Z3866,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1041 u116 116),Z5321,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1974 37),Z6598,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7297 u98 98),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4815 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1234,Z5547,Z1234,Z1234⟩,⟨(R u37 Z2278 37),Z6781,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3272,(R Z7478 u110 110),Z3272,Z3272⟩⟩,⟨⟨Z733,Z5010,Z733,Z733⟩,⟨(R u27 Z1398 27),Z5851,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2516 121),(R (R Z6922 u70 70) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3446,(R (R Z7735 u98 98) u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z921,Z5151,Z921,Z921⟩,⟨Z1651,Z6342,Z1651,Z1651⟩,⟨(R u57 Z2926 57),Z7188,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z463,Z4587,Z463,Z463⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨(R u121 Z2106 121),(R (R Z6695 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3144 121),(R Z7353 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4867 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1251,Z5653,Z1251,Z1251⟩,⟨Z2345,(R Z6819 u98 98),Z2345,Z2345⟩,⟨Z3294,(R (R Z7525 u98 98) u110 110),Z3294,Z3294⟩⟩,⟨⟨Z764,Z5060,Z764,Z764⟩,⟨(R u91 Z1430 91),Z6011,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2615 u52 52),(R Z6950 u70 70),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3545,(R (R (R Z7764 u52 52) u98 98) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z192,Z3786,Z192,Z192⟩,⟨(R u27 Z954 27),Z5179,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,(R Z6481 u118 118),Z1765,Z1765⟩,⟨(R u121 Z2943 121),Z7233,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z496,(R Z4755 u8 8),Z496,Z496⟩,⟨Z1180,Z5417,Z1180,Z1180⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z6726 u70 70),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R (R Z3206 u94 94) u118 118),(R (R Z7394 u52 52) u116 116),(R (R Z3206 u94 94) u118 118),(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨Z672,(R Z4901 u8 8),Z672,Z672⟩,⟨Z1328,Z5735,Z1328,Z1328⟩,⟨Z2404,(R (R Z6845 u98 98) u118 118),Z2404,Z2404⟩,⟨Z3322,(R Z7647 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z789,Z5078,Z789,Z789⟩,⟨Z1512,(R (R Z6057 u70 70) u94 94),Z1512,Z1512⟩,⟨Z2764,(R (R Z6990 u70 70) u94 94),Z2764,Z2764⟩,⟨Z3579,Z7796,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R (R (R Z7839 u52 52) u110 110) u116 116),(R u1 Z9 1)⟩,⟨(R Z799 u8 8),Z5085,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1519,(R Z6066 u70 70),Z1519,Z1519⟩,⟨(R Z2776 u38 38),(R (R Z6999 u70 70) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3811,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z5188,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1789,(R (R Z6512 u94 94) u110 110),Z1789,Z1789⟩,⟨(R u57 Z2949 57),(R Z7239 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z504,(R Z4761 u8 8),Z504,Z504⟩,⟨(R u85 Z1186 85),Z5427,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2197 108),Z6731,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3211,(R Z7424 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z677,Z4908,Z677,Z677⟩,⟨Z1353,Z5748,Z1353,Z1353⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6852 u52 52) u116 116),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3351,(R (R Z7656 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z827,Z5105,Z827,Z827⟩,⟨(R u91 Z1580 91),Z6162,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2830,(R Z7036 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3837,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1018,Z5264,Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R (R (R Z6556 u52 52) u98 98) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2981 121),(R (R Z7280 u110 110) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4793 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1214,Z5494,Z1214,Z1214⟩,⟨(R u108 Z2263 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3260,(R (R Z7450 u98 98) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4962,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u91 Z1384 91),Z5785,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u104 Z2470 104),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3401,(R (R Z7696 u94 94) u98 98),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,Z5136,Z898,Z898⟩,⟨Z1622,(R Z6309 u98 98),Z1622,Z1622⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R (R Z7159 u52 52) u110 110) u116 116),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5333,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u104 (R u102 Z2052 102) 104),(R Z6666 u110 110),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨(R u108 Z3094 108),Z7319,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4827 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1240,Z5568,Z1240,Z1240⟩,⟨(R u37 Z2290 37),Z6788,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3277,(R (R Z7485 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z751,Z5038,Z751,Z751⟩,⟨(R u27 Z1403 27),Z5872,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2558,(R Z6934 u70 70),Z2558,Z2558⟩,⟨Z3472,(R Z7740 u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3757,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z929,Z5159,Z929,Z929⟩,⟨(R Z1656 u94 94),(R Z6362 u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2932 121),(R Z7196 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z480,(R Z4740 u8 8),Z480,Z480⟩,⟨Z1154,Z5393,Z1154,Z1154⟩,⟨Z2126,(R (R Z6700 u52 52) u116 116),Z2126,Z2126⟩,⟨Z3172,(R Z7360 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z640,(R Z4883 u8 8),Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5710,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),(R Z6826 u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3306,(R (R (R Z7553 u52 52) u110 110) u116 116),Z3306,Z3306⟩⟩,⟨⟨Z771,Z5065,Z771,Z771⟩,⟨(R Z1469 u21 21),(R Z6017 u118 118),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2641 u116 116),(R Z6973 u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3563,(R Z7782 u110 110),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R (R Z7843 u52 52) u116 116) u118 118),(R u1 Z15 1)⟩,⟨Z805,Z5090,Z805,Z805⟩,⟨Z1525,(R (R (R Z6085 u52 52) u70 70) u116 116),Z1525,Z1525⟩,⟨Z2806,(R Z7008 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R u91 Z982 91),Z5192,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6526 u94 94),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u57 Z2953 57),(R Z7248 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,(R Z4766 u8 8),Z509,Z509⟩,⟨(R u85 Z1190 85),Z5442,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2205 108),Z6743,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3233,(R Z7431 u118 118),Z3233,Z3233⟩⟩,⟨⟨Z681,Z4921,Z681,Z681⟩,⟨Z1357,Z5752,Z1357,Z1357⟩,⟨Z2438,(R (R Z6871 u110 110) u118 118),Z2438,Z2438⟩,⟨Z3372,(R (R (R Z7674 u52 52) u110 110) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z840 1),Z5109,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1590 91),Z6199,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2850,(R (R Z7078 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z385,Z3854,Z385,Z385⟩,⟨Z1029,Z5294,Z1029,Z1029⟩,⟨(R u37 Z1885 37),(R (R Z6586 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7285,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z565,(R Z4803 u8 8),Z565,Z565⟩,⟨(R Z1224 u8 8),Z5511,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2268 108),(R Z6768 u94 94),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3265,(R Z7458 u118 118),Z3265,Z3265⟩⟩,⟨⟨Z724,Z4976,Z724,Z724⟩,⟨(R u91 Z1389 91),Z5813,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2480 108),(R (R Z6907 u70 70) u98 98),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3417,(R (R (R (R Z7719 u52 52) u94 94) u110 110) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,Z5141,Z906,Z906⟩,⟨Z1629,(R Z6326 u110 110),Z1629,Z1629⟩,⟨(R u104 Z2895 104),(R (R Z7169 u52 52) u116 116),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1107,Z5363,Z1107,Z1107⟩,⟨(R u104 Z2056 104),Z6682,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u57 Z3110 57),Z7341,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4852 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1244,Z5594,Z1244,Z1244⟩,⟨Z2299,Z6794,Z2299,Z2299⟩,⟨Z3281,(R Z7506 u110 110),Z3281,Z3281⟩⟩,⟨⟨Z755,Z5051,Z755,Z755⟩,⟨(R u91 Z1423 91),(R Z5990 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z6941 u70 70),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩,⟨Z3491,(R (R Z7757 u98 98) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨Z933,Z5165,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6386 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2936 121),Z7201,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z484,(R Z4747 u8 8),Z484,Z484⟩,⟨Z1168,Z5401,Z1168,Z1168⟩,⟨Z2137,(R Z6714 u70 70),Z2137,Z2137⟩,⟨Z3178,(R (R (R Z7384 u52 52) u110 110) u116 116),Z3178,Z3178⟩⟩,⟨⟨Z647,(R Z4888 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5714,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,(R (R Z6833 u94 94) u110 110),Z2388,Z2388⟩,⟨Z3311,(R (R Z7562 u52 52) u116 116),Z3311,Z3311⟩⟩,⟨⟨Z777,Z5070,Z777,Z777⟩,⟨(R Z1496 u94 94),Z6022,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u37 Z2703 37),(R Z6980 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3569,(R (R Z7787 u52 52) u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R (R Z7849 u52 52) u116 116) u118 118),(R u65 Z21 65)⟩,⟨Z813,Z5096,Z813,Z813⟩,⟨(R u27 Z1559 27),(R Z6098 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2811,(R (R (R Z7027 u52 52) u70 70) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z995,Z5201,Z995,Z995⟩,⟨Z1822,(R Z6536 u98 98),Z1822,Z1822⟩,⟨(R u121 Z2973 121),(R Z7255 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4776 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5462,Z1201,Z1201⟩,⟨(R u108 Z2252 108),Z6749,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3240,(R (R Z7438 u94 94) u110 110),Z3240,Z3240⟩⟩,⟨⟨Z686,Z4930,Z686,Z686⟩,⟨(R u27 Z1372 27),Z5771,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6875 u118 118),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3378,(R Z7679 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z866 65),Z5114,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R (R Z6220 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R (R Z7124 u52 52) u94 94) u116 116),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u104 Z389 104),Z3861,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1038 u116 116),Z5316,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1971 37),(R Z6592 u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7290 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z579,(R Z4810 u8 8),Z579,Z579⟩,⟨Z1229,Z5544,Z1229,Z1229⟩,⟨(R u108 Z2272 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3269,(R (R (R Z7475 u52 52) u110 110) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z729,Z5002,Z729,Z729⟩,⟨(R u27 Z1395 27),Z5848,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2493 57),(R Z6917 u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3439,(R (R (R (R Z7727 u52 52) u94 94) u116 116) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z911,Z5146,Z911,Z911⟩,⟨Z1642,(R (R Z6335 u52 52) u116 116),Z1642,Z1642⟩,⟨(R u57 Z2920 57),(R Z7178 u98 98),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4023 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1111,Z5372,Z1111,Z1111⟩,⟨(R u57 Z2070 57),(R (R (R Z6692 u52 52) u116 116) u118 118),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3124 57),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z608,(R Z4858 u8 8),Z608,Z608⟩,⟨Z1248,Z5616,Z1248,Z1248⟩,⟨Z2339,Z6801,Z2339,Z2339⟩,⟨Z3288,(R Z7513 u94 94),Z3288,Z3288⟩⟩,⟨⟨Z760,Z5057,Z760,Z760⟩,⟨(R u91 Z1427 91),(R Z6005 u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6945 u70 70),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3512,(R Z7761 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z189,Z3776,Z189,Z189⟩,⟨(R u27 Z938 27),Z5175,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1734 u38 38),(R (R Z6477 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2940 121),(R Z7228 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z491,(R Z4752 u8 8),Z491,Z491⟩,⟨(R u85 Z1176 85),Z5410,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2143 u44 44),(R (R Z6720 u70 70) u94 94),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z3182,(R Z7389 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4898 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1319,Z5723,Z1319,Z1319⟩,⟨Z2398,(R (R Z6842 u98 98) u110 110),Z2398,Z2398⟩,⟨Z3316,(R (R Z7640 u94 94) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z783,Z5074,Z783,Z783⟩,⟨Z1509,(R Z6043 u70 70),Z1509,Z1509⟩,⟨(R u37 Z2714 37),(R (R (R Z6986 u70 70) u94 94) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3575,(R (R Z7793 u52 52) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z822,Z5101,Z822,Z822⟩,⟨(R u27 Z1566 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2821,(R (R (R Z7032 u52 52) u70 70) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨(R Z1011 u52 52),Z5231,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6549 u98 98),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z2977 121),(R Z7262 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4784 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,Z5488,Z1206,Z1206⟩,⟨(R u108 Z2258 108),(R Z6754 u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3251,(R Z7444 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z690,Z4945,Z690,Z690⟩,⟨(R u91 Z1380 91),Z5779,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6879 u52 52) u116 116),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3385,(R (R Z7688 u94 94) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨Z887,Z5131,Z887,Z887⟩,⟨Z1614,(R Z6272 u110 110),Z1614,Z1614⟩,⟨Z2868,(R (R Z7134 u98 98) u118 118),Z2868,Z2868⟩⟩,⟨⟨(R u104 Z399 104),Z3868,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u85 Z1070 85),Z5323,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R (R Z6657 u52 52) u110 110) u116 116),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R Z3074 u52 52),(R Z7301 u110 110),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4816 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1235,Z5548,Z1235,Z1235⟩,⟨(R u37 Z2281 37),(R Z6782 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3273,(R (R Z7479 u52 52) u116 116),Z3273,Z3273⟩⟩,⟨⟨Z737,Z5011,Z737,Z737⟩,⟨(R u27 Z1399 27),Z5852,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2529 121),(R Z6923 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3449,(R Z7736 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,Z5153,Z922,Z922⟩,⟨Z1652,Z6344,Z1652,Z1652⟩,⟨(R u57 Z2927 57),Z7190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z471,(R Z4733 u8 8),Z471,Z471⟩,⟨Z1115,Z5381,Z1115,Z1115⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6696 u52 52) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3158,(R (R Z7356 u98 98) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z612,(R Z4869 u8 8),Z612,Z612⟩,⟨Z1252,Z5668,Z1252,Z1252⟩,⟨Z2348,Z6820,Z2348,Z2348⟩,⟨Z3297,(R Z7526 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z765,Z5061,Z765,Z765⟩,⟨Z1447,(R (R Z6013 u52 52) u116 116),Z1447,Z1447⟩,⟨(R Z2616 u52 52),(R (R (R Z6955 u52 52) u70 70) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3546,(R (R (R Z7765 u52 52) u98 98) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z193,Z3787,Z193,Z193⟩,⟨(R u91 Z964 91),Z5180,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,(R Z6483 u118 118),Z1773,Z1773⟩,⟨(R u121 Z2944 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z497,(R Z4756 u8 8),Z497,Z497⟩,⟨Z1181,Z5420,Z1181,Z1181⟩,⟨Z2170,(R (R (R Z6727 u52 52) u70 70) u116 116),Z2170,Z2170⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7395 u118 118),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z673,(R Z4902 u8 8),Z673,Z673⟩,⟨Z1329,Z5736,Z1329,Z1329⟩,⟨Z2406,(R Z6846 u98 98),Z2406,Z2406⟩,⟨Z3323,(R (R (R Z7648 u52 52) u98 98) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z790,Z5079,Z790,Z790⟩,⟨Z1513,(R (R Z6058 u70 70) u94 94),Z1513,Z1513⟩,⟨Z2766,(R (R Z6992 u70 70) u98 98),Z2766,Z2766⟩,⟨Z3589,(R (R (R Z7833 u52 52) u110 110) u116 116),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31964 ok31964)
