import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s34623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 1333096278779019300) (lf 878307492130979886) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 876623) (lf 1144008874627416104) (lf 876623) (lf 876623)) (node (lf 6778593321) (lf 1062970470351863900) (lf 6778593321) (lf 6778593321))) (node (node (lf 113811198828687) (lf 3227975) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 954873085252239432) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 1035953270164340836) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084202605) (lf 1071964472984059972) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1515673) (lf 3506559) (lf 1515673) (lf 1515673)) (node (lf 855787295844221082) (lf 1144039659006836836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8255135771) (lf 9372026963314640552008) (lf 8255135771) (lf 8255135771)) (node (lf 2089207) (lf 882802294323183642) (lf 2089207) (lf 2089207))) (node (node (lf 4362330137) (lf 954849991749959710) (lf 4362330137) (lf 4362330137)) (node (lf 9371810785588751483038) (lf 9150422815860589019164) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305041) (lf 882803944261713956) (lf 15101305041) (lf 15101305041)) (node (lf 141304358985967) (lf 1062952877964492860) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 1008905281906409524) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925259) (lf 9150620980841263448104) (lf 1925259) (lf 1925259)) (node (lf 1126030764565946594) (lf 882790198889971738) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1220629) (lf 3244381) (lf 1220629) (lf 1220629)) (node (lf 516119) (lf 963886881576763476) (lf 516119) (lf 516119)) (node (lf 9003002017000365523092) (lf 8264979113515059462196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731607728) (lf 1153042460416409692) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 8043618171440365453450) (lf 1008889888743620632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658630518499585720348) (lf 1144050654123114616) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105181121531399715726983244) (lf 9372063005305799114848) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599003) (lf 1062963871604375578) (lf 16980599003) (lf 16980599003))) (node (node (lf 2885984291) (lf 107213927809064) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620096901296) (lf 9371909845535072895004) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778806341) (lf 108863665078342) (lf 6778806341) (lf 6778806341)) (node (lf 70927023841345) (lf 999920075367235676) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1220741) (lf 3359023) (lf 1220741) (lf 1220741)) (node (lf 131404458745999) (lf 900827140340645946) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1135009372222488634) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 11812323370) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361316282518) (lf 1008923977362178134) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868629) (lf 9298059838636526469184) (lf 16711868629) (lf 16711868629)) (node (lf 2056371) (lf 891794094777778196) (lf 2056371) (lf 2056371))) (node (node (lf 6241624093) (lf 756690508633669660) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 8264852999531353325596) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 98416626614298) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8117450188125295378468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99517413499043) (lf 1035935127954047016) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 9298275991627431346204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 1112511166368432188) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926084087873) (lf 1071971073140834364) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607913) (lf 963875882702389312) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 1135017068803883080) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332567638062) (lf 129754184401004) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429659287) (lf 3473785) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 1080987065200279648) (lf 12953526441) (lf 12953526441)) (node (lf 16711950489) (lf 8265096218100487585864) (lf 16711950489) (lf 16711950489)) (node (lf 16980582645) (lf 8117450179329202356244) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 1035913685531148316) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 864785696924631068) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 135804585361502) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224522429) (lf 114362363183146) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3154452519) (lf 123156846174304) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1112519962998456388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686273) (lf 8707863109667572662340) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 286727) (lf 286727)) (node (lf 101716705222821) (lf 1026927929101942830) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 8412580081105698816040) (lf 1679555) (lf 1679555)) (node (lf 8120770601) (lf 96766956519444) (lf 8120770601) (lf 8120770601))) (node (node (lf 927837191354310794) (lf 3293515) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103916265447589) (lf 1026930675532202056) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804051) (lf 1080990365949755494) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107217) (lf 999907978457628742) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404368998033204142098) (lf 711652313336627224) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1117019164512288870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853147) (lf 9298194957620464107604) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515448) (lf 1071953478673088538) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6510092319) (lf 1008913529518686238) (lf 6510092319) (lf 6510092319)) (node (lf 106115691421873) (lf 9371810766343270563868) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564942032) (lf 135803646017572) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578824415) (lf 999906881227702340) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597579) (lf 3178789) (lf 1597579) (lf 1597579)) (node (lf 129754989961380) (lf 1035926879670681652) (lf 129754989961380) (lf 129754989961380)) (node (lf 7315497029) (lf 1026916384095633454) (lf 7315497029) (lf 7315497029)) (node (lf 13429788193594314408036) (lf 1153006176532693018) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46732801187861) (lf 3162463) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515687) (lf 1026937276360065108) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 9371846808334429126708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111830139851395718072385586) (lf 1071986463216615532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 237595) (lf 1035911486507892760) (lf 237595) (lf 237595)) (node (lf 106115557187757) (lf 774704908015468568) (lf 106115557187757) (lf 106115557187757)) (node (lf 105181121517887267174711324) (lf 9150666049822886068324) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816699) (lf 114360215486500) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 864783496760524840) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 16577593520) (lf 7315693637) (lf 7315693637)) (node (lf 70927023743073) (lf 1153043562209738846) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176731410574) (lf 1008913531397734458) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448519) (lf 1026926279700283456) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368016167084) (lf 13959807018) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822122132367603810436) (lf 3309935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 1035945575126450262) (lf 3825639449) (lf 3825639449)) (node (lf 15101255833) (lf 9150593972437638709312) (lf 15101255833) (lf 15101255833)) (node (lf 9224480056518695862450) (lf 882802293920530452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386186389) (lf 878300893853155356) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 6420223628153316507676) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825498701855) (lf 135802303660092) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792886373586534460) (lf 8117459195324550135844) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125906229469349) (lf 1116999921246863400) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 900814494077878302) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 1153057306910392380) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304359002353) (lf 936857587298123844) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13490135173) (lf 3375425) (lf 13490135173) (lf 13490135173)) (node (lf 1080969475564880044) (lf 1026926277485690944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670284) (lf 1080980470345105492) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735783) (lf 891816089842401340) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 1135030260728823904) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227672) (lf 8486511190180933402696) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549861) (lf 8707754996888236507156) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 1116999920441557020) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 1026915283510263836) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 140749502005376) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104127525053) (lf 990900775847247914) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745435815) (lf 126455381057638) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 9298194927933650157598) (lf 13490512069) (lf 13490512069)) (node (lf 6913040425) (lf 135803646296134) (lf 6913040425) (lf 6913040425)) (node (lf 141303956119745) (lf 990906280519106630) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173604) (lf 1135014320159031342) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695939) (lf 9150485872852442087464) (lf 1695939) (lf 1695939)) (node (lf 7315742763) (lf 114359142563860) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460773) (lf 1080973874818842696) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 1135039059036438640) (lf 14832804037) (lf 14832804037)) (node (lf 132507191877809) (lf 120960238862428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102815008792731) (lf 878300893584719896) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 1117024658312331376) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 9150621006130030886998) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 8117414153830718210074) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 532509) (lf 1080950781316562974) (lf 532509) (lf 532509)) (node (lf 141300197728441) (lf 8855337961075482624028) (lf 141300197728441) (lf 141300197728441)) (node (lf 106993846205060452603936802) (lf 107764152565802) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445881521099734106302) (lf 114362498285638) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 1116991672963498036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 893005) (lf 864790096044884020) (lf 893005) (lf 893005)) (node (lf 13429788193594314358860) (lf 882795696448110628) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 1080980471888609364) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 8855301948771138011194) (lf 14430134471) (lf 14430134471)) (node (lf 2007251) (lf 936833394820726804) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069845) (lf 1116976279800709144) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399599773) (lf 1026915283241828376) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218653) (lf 9372026979807314968678) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 990888686051360804) (lf 2072701) (lf 2072701))) (node (node (lf 10773132748219717271556) (lf 954870334661230632) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 9150611967044938924060) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 135804585640030) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590881) (lf 8117450201319434911804) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1171591) (lf 3522869) (lf 1171591) (lf 1171591)) (node (lf 106114751783085) (lf 1116994971498381370) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 1135012670757371968) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007367613317292) (lf 130851414065194) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080579607) (lf 3391859) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 1117010368419266646) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 8855464081656258527296) (lf 15101239497) (lf 15101239497)) (node (lf 8121131093) (lf 1153018271563251732) (lf 8121131093) (lf 8121131093))) (node (node (lf 103364630364308) (lf 900805696709787676) (lf 103364630364308) (lf 103364630364308)) (node (lf 9298023808194401632412) (lf 8412471988117571960860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658223678075989245982) (lf 135802974748742) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 139105067180253) (lf 1062963872275464228) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125906229436549) (lf 1144021519011135528) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1026915283644481566) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927779) (lf 114362364092484) (lf 7449927779) (lf 7449927779)) (node (lf 141304358969537) (lf 9445624786226239815748) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 109961364422788) (lf 3547567) (lf 109961364422788) (lf 109961364422788)) (node (lf 483379) (lf 1080969473014235200) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 1008923975818674262) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 1062952875682791484) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (node (lf 33539064422427) (lf 1035953267949748324) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 8486529204579442917448) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 1062963871201722388) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459918) (lf 1144021518205829148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 1135001674567352348) (lf 12953575583) (lf 12953575583)) (node (lf 8657838175) (lf 882803943187972116) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 129756331606058) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503515811) (lf 136350985707640) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 837764099965665320) (lf 14027399365) (lf 14027399365)) (node (lf 8121016393) (lf 1153057307581481030) (lf 8121016393) (lf 8121016393)) (node (lf 9482770506747171569856) (lf 8781713137456840015942) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 1342130966965346338) (lf 878307492533633076) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1794243) (lf 8486529186987256873000) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 1071938084704993300) (lf 15906726115) (lf 15906726115))) (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1135017070347386952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1144052855360962684) (lf 14295802005) (lf 14295802005)) (node (lf 141303419117745) (lf 140751448162432) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120407194820755) (lf 900827138058944536) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738221977629) (lf 1144046256076603504) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 8117450182627737239578) (lf 8389615675) (lf 8389615675))) (node (node (lf 794649) (lf 1134993976845107230) (lf 794649) (lf 794649)) (node (lf 9445602264933595545776) (lf 8486457122796149047324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 103366106939452) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 122059750768734) (lf 2105473) (lf 2105473)))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 1144013270727770164) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738501) (lf 900822191598796858) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 999889286759956516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023615) (lf 1135023667417153620) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 9150611983537613340730) (lf 14430036119) (lf 14430036119)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635))) (node (node (lf 237589) (lf 1143997877564981272) (lf 237589) (lf 237589)) (node (lf 106115557138589) (lf 9371810764144247308312) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344028) (lf 9372081028500401651824) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492541) (lf 936852087592419364) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10773348927599102173188) (lf 1008913530189774888) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97926681115943859833552900) (lf 9150620974244193681436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 125909316706469) (lf 140754065686656) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889394241) (lf 9445624781828193304636) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 900825487919087680) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972559) (lf 1008916279237279816) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574767) (lf 108863463473222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 1026943869671735392) (lf 12953526453) (lf 12953526453)) (node (lf 14295834777) (lf 9372026958916594040896) (lf 14295834777) (lf 14295834777)) (node (lf 8389566517) (lf 8781496937186935144468) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 1008892087766876188) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 9297915703657241051164) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 16577593486) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 107763951239210) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526037914533249156) (lf 105564660129856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 9297942726354516951070) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 1112511166905303108) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224751857) (lf 1071971073677705284) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 109962438312068) (lf 3260741) (lf 109962438312068) (lf 109962438312068)) (node (lf 1466515) (lf 1135012668542779456) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 1035951071141085280) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 114362363789380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 3383707) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1117018061242564708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087635) (lf 8855473093253559795784) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 8781713109969049321492) (lf 1040503) (lf 1040503))) (node (node (lf 253981) (lf 864777999202385950) (lf 253981) (lf 253981)) (node (lf 17114325179) (lf 9371729701549977747484) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 882803943590625306) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 882808892869345340) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8486285992611741450374) (lf 139649520590974) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647245) (lf 1026915284315570216) (lf 647245) (lf 647245)) (node (lf 7584129097) (lf 129756332187756) (lf 7584129097) (lf 7584129097)) (node (lf 3318163) (lf 1071986467645800556) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 900827139535339566) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 9297942731852075089960) (lf 876635) (lf 876635)) (node (lf 8121098313) (lf 1112518865097424988) (lf 8121098313) (lf 8121098313))) (node (node (lf 783713206178758790) (lf 3162443) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 963880284506996808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 1080989266438127716) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657969263) (lf 1153029266276876356) (lf 8657969263) (lf 8657969263))) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 1144039662764933220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967087323) (lf 9372081006510169096264) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 114361021710362) (lf 2023655) (lf 2023655))) (node (node (lf 6509813785) (lf 954870333990141982) (lf 6509813785) (lf 6509813785)) (node (lf 1581121) (lf 9371783744745506291740) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 882795694904606756) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 891820490170613828) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 103365905588388) (lf 1008913530995081268) (lf 103365905588388) (lf 103365905588388)) (node (lf 8634058124478226382986) (lf 9298194933431208296488) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1941613) (lf 114359545217050) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 3277149) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123072213014) (lf 1008922874092453972) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 1153054011597390000) (lf 1062971567380463710) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 8043618172539877081226) (lf 1008913529116033048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11658900736126696767516) (lf 1144050657881211000) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105180088500219139439820828) (lf 9372081019704308629600) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980598971) (lf 1071971070859132954) (lf 16980598971) (lf 16980598971))) (node (node (lf 2886000675) (lf 810740301231980584) (lf 2886000675) (lf 2886000675)) (node (lf 565315) (lf 8412724189696705167388) (lf 565315) (lf 565315)) (node (lf 6778806309) (lf 13960085555) (lf 6778806309) (lf 6778806309)) (node (lf 70927023808625) (lf 1062970470150537308) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1351813) (lf 3440943) (lf 1351813) (lf 1351813)) (node (lf 855780697969049742) (lf 954870335869190202) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 1144016571477246010) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590573) (lf 103363622961194) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 3244399) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 1026938372113596502) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 9371846814931498893376) (lf 14430150809) (lf 14430150809)) (node (lf 1859795) (lf 114359141744660) (lf 1859795) (lf 1859795))) (node (node (lf 4093878293) (lf 878294296783290396) (lf 4093878293) (lf 4093878293)) (node (lf 103915996946589) (lf 9297870667660967264284) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701915) (lf 135800693047332) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852675792889672658288700) (lf 8707745998485074772004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229436579) (lf 1080956278874701864) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 774711505487986718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 1071960077420576828) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 116061638510497148122693696) (lf 1153035866433650748) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11342651527) (lf 3522875) (lf 11342651527) (lf 11342651527)) (node (lf 864788446912544936) (lf 963877535526600768) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8855446076609906966728) (lf 1144024268058640456) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 110621361574202983892762670) (lf 130853696028782) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671546515) (lf 3506553) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1080987068958376032) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 9298113886230101524552) (lf 16711753881) (lf 16711753881)) (node (lf 16712114405) (lf 8707745989688981749780) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 1080949681804935196) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 900814493943660572) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 129754385727596) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527069) (lf 999906875724562474) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6912548903) (lf 123158389948512) (lf 6912548903) (lf 6912548903)) (node (lf 4899528773) (lf 9371954882630858309662) (lf 4899528773) (lf 4899528773)) (node (lf 7584145509) (lf 1153029268759904324) (lf 7584145509) (lf 7584145509)) (node (lf 141304224555201) (lf 9445732872617296904260) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 1035935128356700206) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 8412616109902717845544) (lf 1794253) (lf 1794253)) (node (lf 13282160192310947151912) (lf 846758103336058900) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7600842271574514024582) (lf 3342667) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447573) (lf 1026930679290298440) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 1117019162968784998) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 1062958373240930374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404369013426501156891) (lf 878288798956634136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1135033559263707238) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 9298276022413756923988) (lf 14967070931) (lf 14967070931)) (node (lf 17249018101) (lf 1153018271965904922) (lf 17249018101) (lf 17249018101))) (node (node (lf 237593) (lf 1026907585788018718) (lf 237593) (lf 237593)) (node (lf 141300197744829) (lf 8265042150715703230492) (lf 141300197744829) (lf 141300197744829)) (node (lf 1859683) (lf 1062947929356861476) (lf 1859683) (lf 1859683)) (node (lf 140204578824383) (lf 1062957276011003972) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 1035935128759353396) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 630853) (lf 1116988376643207214) (lf 630853) (lf 630853)) (node (lf 13429734148749317144652) (lf 90169483280420) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83417800140907063963435012) (lf 3211615) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515671) (lf 1035944471856726100) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 9298167918430513791028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 1153051256509431916) (lf 2023669) (lf 2023669))) (node (node (lf 4093878299) (lf 1035935126880305176) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187741) (lf 8486258962213521129496) (lf 106115557187741) (lf 106115557187741)) (node (lf 105181121531399715324264476) (lf 9298240002412830916708) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16846250171) (lf 846773497975242788) (lf 16846250171) (lf 16846250171))) (node (node (lf 1017911383462019235) (lf 878307491728326696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630403) (lf 9371954881531346681884) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 120958292983900) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743041) (lf 1071986465498316908) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 1026922978950807610) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966989007) (lf 1035933478955040832) (lf 14966989007) (lf 14966989007)) (node (lf 8855504637150434525356) (lf 120955809267754) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 1080981567642140758) (lf 8120639541) (lf 8120639541)) (node (lf 16711868617) (lf 9298167925027583557696) (lf 16711868617) (lf 16711868617)) (node (lf 2007157) (lf 114361021661204) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 878304192388087836) (lf 121506572230805) (lf 121506572230805)) (node (lf 7084401006900703232156) (lf 7379454319987958022172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364451415) (lf 107764153172036) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768237) (lf 8707755005684329529380) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517413499013) (lf 1134999474403246120) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 954857689606422558) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 891820490371940420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002337) (lf 8117459212916736180292) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13490266245) (lf 3408193) (lf 13490266245) (lf 13490266245)) (node (lf 1080969475564880040) (lf 1026927930309902400) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898670280) (lf 1117009267364134996) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192058031) (lf 114361826918460) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 1135030264486920288) (lf 16711622809) (lf 16711622809)) (node (lf 1117010369560772760) (lf 8855446071655795523656) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980549845) (lf 8781541973183208931348) (lf 16980549845) (lf 16980549845))) (node (node (lf 855771350710796430) (lf 1134992877333479452) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 1035922482765021212) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 140754065408128) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 1062958370958917674) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342766215) (lf 126456924831846) (lf 11342766215) (lf 11342766215)) (node (lf 14027399367) (lf 9298239963929923944478) (lf 14027399367) (lf 14027399367)) (node (lf 8121098343) (lf 1112511167039520838) (lf 8121098343) (lf 8121098343)) (node (lf 141303419248833) (lf 999913479773864006) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1106053) (lf 1106053)) (node (lf 1342104577880973346) (lf 1144021519413788718) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1794255) (lf 9371846801737359360040) (lf 1794255) (lf 1794255)) (node (lf 8255299691) (lf 990873291412176916) (lf 8255299691) (lf 8255299691))) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1117002668079775816) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 1144046258291196016) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347153) (lf 122059750490206) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120407194837147) (lf 878304192119652376) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 1117024662070427760) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846119067) (lf 8486529217773582450784) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8191201130125690634266) (lf 2056315) (lf 2056315))) (node (node (lf 794653) (lf 1080971123556745246) (lf 794653) (lf 794653)) (node (lf 141300197728433) (lf 9150485866255372320796) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504023779) (lf 135802839924778) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 990900781484572742) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 1360147564766552102) (lf 1116999922052169780) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14027432133) (lf 1008905284121002036) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873125) (lf 891802895702868004) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 83418980840616371656237060) (lf 3162467) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466519) (lf 1117009265149542484) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 9371846811632964010042) (lf 14430134423) (lf 14430134423)) (node (lf 2007219) (lf 8117261028144852451348) (lf 2007219) (lf 2007219))) (node (node (lf 4093878299) (lf 1116999920173121560) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021037) (lf 1116987275789402136) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 9298276032309361573990) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889607277) (lf 1062946280089419812) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10773348927599102173218) (lf 963862688562855976) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 55531042054213) (lf 9298185919634883772444) (lf 55531042054213) (lf 55531042054213)) (node (lf 64328208785445) (lf 129754386006124) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889590849) (lf 8781532987974186729532) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 1116999922454822970) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 1144019870012129344) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 140747018862634) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 3424627) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 1135024763170685014) (lf 3825541145) (lf 3825541145)) (node (lf 16711950549) (lf 9298194946625347829824) (lf 16711950549) (lf 16711950549)) (node (lf 8121131061) (lf 7231970434992514236436) (lf 8121131061) (lf 8121131061))) (node (node (lf 120956816408724) (lf 900827138327379996) (lf 120956816408724) (lf 120956816408724)) (node (lf 9298010295745849426076) (lf 8486258964412544385052) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025195679) (lf 13959807027) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180221) (lf 1071971071530221604) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6641602578041397330052) (lf 98967590363188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 1035922482899238942) (lf 127007083520135) (lf 127007083520135)) (node (lf 6913024039) (lf 114362363600964) (lf 6913024039) (lf 6913024039)) (node (lf 141304358904033) (lf 990906280384888900) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 109962438164612) (lf 3178821) (lf 109962438164612) (lf 109962438164612)) (node (lf 1482931) (lf 1080971125838446656) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 1117010366875762774) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 1071960074937548860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410069) (lf 3506557) (lf 3825410069) (lf 3825410069)) (node (lf 67624059232299) (lf 1035953271707844708) (lf 67624059232299) (lf 67624059232299)) (node (lf 6376104027) (lf 8855464086054305038408) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 1071971070456479764) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552427150) (lf 94568604327966) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114341567) (lf 1144008873822109724) (lf 17114341567) (lf 17114341567)) (node (lf 8657838173) (lf 1112496870032703508) (lf 8657838173) (lf 8657838173)) (node (lf 9335178535360133824700) (lf 130855843250218) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745419399) (lf 136352529481848) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 864785697729937448) (lf 14027399365) (lf 14027399365)) (node (lf 8121016361) (lf 135804451684444) (lf 8121016361) (lf 8121016361)) (node (lf 9482770506746634698944) (lf 1071977671552778332) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 900827139937992756) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 8855464068462118993960) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 1153002877997809684) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161207443) (lf 3490135) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1144024265844047944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 9150422825756193669166) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731837136) (lf 999920073085534300) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6862900449933387776138) (lf 954870333587488792) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311925) (lf 1144046259834699888) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 9298240000213807661152) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 8191237158922709663770) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092313) (lf 1135014319085289502) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 9150539909450900865052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8634112179769926238370) (lf 135802303938620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 129756332163180) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 131404458762415) (lf 1144021519816441908) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480325) (lf 954865387127341114) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823949) (lf 1062939681543258148) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321931657349) (lf 3260781) (lf 86321931657349) (lf 86321931657349)) (node (lf 1368215) (lf 1144030862913814612) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 9298276008120105762874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 936838892378947604) (lf 2023603) (lf 2023603))) (node (node (lf 6241361941) (lf 1144021517937393688) (lf 6241361941) (lf 6241361941)) (node (lf 139101174472885) (lf 9371846792941266337816) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811278492) (lf 9372081032898448162936) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889361469) (lf 9445579732637779984420) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 95119098552483) (lf 1026913083346157608) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747322053) (lf 9298194926834138529820) (lf 117111747322053) (lf 117111747322053)) (node (lf 134706081079493) (lf 114361827221564) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926621089889) (lf 990906279848017980) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766697) (lf 900827140743299136) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040714383) (lf 1026930677746794568) (lf 16040714383) (lf 16040714383)) (node (lf 69826438291503) (lf 13960085646) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 3408249) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 1026943873429831776) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 9298276011418640646208) (lf 16711852185) (lf 16711852185)) (node (lf 7852564565) (lf 9445579723841686962196) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080595991) (lf 1008913529384468508) (lf 2080595991) (lf 2080595991)) (node (lf 4362592303) (lf 9371702679952213475356) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 120958292705372) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719037) (lf 13960085546) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412526040113556504708) (lf 107215270019136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 8855337962174994251806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 1062957276212330564) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224751841) (lf 1153035866970521668) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1171595) (lf 3293509) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 1135014321366990912) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1117015864433901664) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 990899679691243588) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253527) (lf 3408255) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550665754) (lf 1117018065000661092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255168603) (lf 9150620998433449492552) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 936838892781600794) (lf 974951) (lf 974951))) (node (node (lf 4362330141) (lf 878307491057238046) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 7084360458003596869660) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 135803645935642) (lf 15101321425) (lf 15101321425)) (node (lf 115457138711704186634747998) (lf 114361827196988) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1384489) (lf 139651064365182) (lf 1384489) (lf 1384489)) (node (lf 745549) (lf 1035922483570327592) (lf 745549) (lf 745549)) (node (lf 7584129065) (lf 135805525426284) (lf 7584129065) (lf 7584129065)) (node (lf 3326211) (lf 8781713149551467921500) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 11342766245) (lf 1008913530592428078) (lf 11342766245) (lf 11342766245)) (node (lf 12175328519692063703106) (lf 8486313014205142695976) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 8121098281) (lf 738671712278970388) (lf 8121098281) (lf 8121098281))) (node (node (lf 927828394254614662) (lf 3195211) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93091568025198314593337364) (lf 1008916277022687304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 1117018063457157220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8657969261) (lf 114362498007110) (lf 8657969261) (lf 8657969261))) (node (node (lf 32437673631771) (lf 3309953) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 1080990367493259366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 8412724220483030745172) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 990888685380272154) (lf 2023639) (lf 2023639))) (node (node (lf 532511) (lf 963857191004717086) (lf 532511) (lf 532511)) (node (lf 8657575997) (lf 8486367050803601473564) (lf 8657575997) (lf 8657575997)) (node (lf 141302345474257) (lf 1112496871106445348) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887615) (lf 114362364067908) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3293467) (lf 1204363) (lf 1204363)) (node (lf 129754184655012) (lf 1026919680415924276) (lf 129754184655012) (lf 129754184655012)) (node (lf 1679437) (lf 9150666016837537234984) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 990876589947060250) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 3293533) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515699) (lf 1008922877850550356) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 8855301945472603127860) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 1071978766635221086) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 1026904287253135384) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696718364) (lf 1144052853146370172) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 105181121531399715726983196) (lf 8855473108646722584676) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17114816747) (lf 8707854079378573721626) (lf 17114816747) (lf 17114816747))) (node (node (lf 6644129827) (lf 878300894658461736) (lf 6644129827) (lf 6644129827)) (node (lf 581699) (lf 8486511165991677591580) (lf 581699) (lf 581699)) (node (lf 59930162520101) (lf 13960110256) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808609) (lf 1071977669405294684) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1613957) (lf 3457327) (lf 1613957) (lf 1613957)) (node (lf 1071961176731410598) (lf 963877535123947578) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 900825490133680192) (lf 7449731143) (lf 7449731143)) (node (lf 130307497500845) (lf 107761669537834) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 3260783) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 1026938375871692886) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 9371900858127027437632) (lf 15101255881) (lf 15101255881)) (node (lf 1859763) (lf 1062930883167993876) (lf 1859763) (lf 1859763))) (node (node (lf 6241361941) (lf 94568470110236) (lf 6241361941) (lf 6241361941)) (node (lf 139100905971885) (lf 9371657643955939688476) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701911) (lf 12013928590) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672121417788) (lf 8781532974780047196196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413531813) (lf 1080971124227833896) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 8412471989217083588638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 1112519962461585468) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510494949099438144) (lf 8707854098070271393852) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 13490135175) (lf 3309885) (lf 13490135175) (lf 13490135175)) (node (lf 8855301943827497320616) (lf 1008911878976176192) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008921229322191048) (lf 963886880033259604) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192090855) (lf 140749300678784) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429642899) (lf 3539321) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1117015862219309152) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 9371900862525073948744) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114389) (lf 8781532965983954173972) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 1080971123422527516) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 954857689472204828) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 135805524885612) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527037) (lf 1071964470836232234) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6912598055) (lf 125355869429860) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614661) (lf 9150611968144450551838) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121016421) (lf 1153057307447263300) (lf 8121016421) (lf 8121016421)) (node (lf 141303956250849) (lf 8781713136357328388164) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 1080971124630487086) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 8486403086197690269736) (lf 1925325) (lf 1925325)) (node (lf 1925227) (lf 882786900355088404) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1035937878545055816) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 1135033561478299750) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419363537) (lf 1071965572495687750) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10404369013426366930962) (lf 756688309610414104) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 1135033563021803622) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 9372081013107238862932) (lf 16846151899) (lf 16846151899)) (node (lf 16712114361) (lf 7231970438291049119770) (lf 16712114361) (lf 16712114361))) (node (node (lf 4362313753) (lf 1026927928028200990) (lf 4362313753) (lf 4362313753)) (node (lf 141300197744817) (lf 8412616103305648078876) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 1112518861339328548) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 1071964475265761348) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1080962875944468532) (lf 1433647) (lf 1433647)) (node (lf 7315628109) (lf 1144009974407479342) (lf 7315628109) (lf 7315628109)) (node (lf 13429788193594314408012) (lf 96768030261284) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 83418980732527781374738436) (lf 3277151) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023609) (lf 1035944475614822484) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 9371981916323250487348) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056437) (lf 6936669407425293664276) (lf 2056437) (lf 2056437))) (node (node (lf 6241361947) (lf 1080947482781679640) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472891) (lf 810742501127651352) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218709) (lf 9298276031209849946212) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 882802294994272292) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351717) (lf 900827139132686376) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8486529180390187106332) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 135804451422300) (lf 7852564517) (lf 7852564517)) (node (lf 70927023611969) (lf 7305793462074738245692) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3473717) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 1026927929907249210) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 1080969475228827712) (lf 16040730831) (lf 16040730831)) (node (lf 9298240007368015970476) (lf 122055320911914) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 1080981571400237142) (lf 4362543145) (lf 4362543145)) (node (lf 14430052505) (lf 9371954901322555981888) (lf 14430052505) (lf 14430052505)) (node (lf 8389599349) (lf 990888684977618964) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 864776899690758172) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 7822176177757792567324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364418591) (lf 135802840531012) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768221) (lf 990906278237405220) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229502117) (lf 1135014319756378152) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 963864888861179934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008066820014244) (lf 1112497972765573188) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304359002305) (lf 8191246189211708604484) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13490266265) (lf 3440961) (lf 13490266265) (lf 13490266265)) (node (lf 1080969475564863656) (lf 1035933476740448320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898653896) (lf 1135023665873649748) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735727) (lf 990895281644732476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 1144037459983581280) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253129368) (lf 9298167929425630068808) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980549813) (lf 990906277163663380) (lf 16980549813) (lf 16980549813))) (node (node (lf 999886538786652302) (lf 1135014318951071772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575611) (lf 1080958479038808092) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 1112473780288176148) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 120960238452778) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503532199) (lf 131952939196528) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 9372026940224896368670) (lf 14027399367) (lf 14027399367)) (node (lf 7584145481) (lf 1062958375723958342) (lf 7584145481) (lf 7584145481)) (node (lf 9482770506747171700960) (lf 1062963874557165638) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 1138821) (lf 1138821)) (node (lf 1342130966160039970) (lf 878304193998700596) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1925327) (lf 9298113868637915480104) (lf 1925327) (lf 1925327)) (node (lf 7449960491) (lf 999880490666934292) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1117002671837872200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1135043457082949752) (lf 14832803989) (lf 14832803989)) (node (lf 141303419347121) (lf 129756331884652) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120409073885339) (lf 864774700667502616) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860085) (lf 1135039056821846128) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 9150612004428334268512) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 8781496940485470027802) (lf 8523849851) (lf 8523849851))) (node (node (lf 6510092317) (lf 1116979578335592478) (lf 6510092317) (lf 6510092317)) (node (lf 141300197695665) (lf 9371846795140289593372) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 16577593386) (lf 15369789603) (lf 15369789603)) (node (lf 9445881518900173848766) (lf 1153030368070205510) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 97318524477583) (lf 1135006071473012788) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771277) (lf 1135006073687605300) (lf 14832771277) (lf 14832771277)) (node (lf 139104396091627) (lf 114360216305700) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564839) (lf 1117009268907638868) (lf 1564839) (lf 1564839)) (node (lf 14967038151) (lf 9298113878533520130106) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 8707556838504631844884) (lf 2056439) (lf 2056439))) (node (node (lf 6241361947) (lf 1134990678310223896) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021021) (lf 8265006119719660945432) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344076) (lf 9298276037806919712880) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889607261) (lf 1153018272636993572) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10773348921001831055364) (lf 963877533915988008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926090784102505085681668) (lf 9371972895929856196636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681093) (lf 130853897633902) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889525345) (lf 9445615774628938547260) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 106114751783081) (lf 1135014320964337722) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893165199) (lf 954873083708735560) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574823) (lf 103365905334332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838725143) (lf 3539315) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 1135024766928781398) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 9150666030031676768320) (lf 15101239449) (lf 15101239449)) (node (lf 8389566565) (lf 936852086518677524) (lf 8389566565) (lf 8389566565))) (node (node (lf 120958896808090) (lf 954870333855924252) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298023808193998979228) (lf 8855193845887406506012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 13960110222) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 1153035864823037988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412526040113757855906) (lf 107214464712756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 1116987276192055326) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 135803646279748) (lf 7449927751) (lf 7449927751)) (node (lf 141304358904001) (lf 999913479639646276) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 900812294652477572) (lf 3195205) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 1532083) (lf 1116998270033264704) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 1144031964640034902) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 1153024868230365244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261038683667218452) (lf 3539325) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 34638576050203) (lf 1080989264223535204) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869907) (lf 9150611991234194735176) (lf 6241869907) (lf 6241869907)) (node (lf 9298276040562678857908) (lf 8191345242015231868948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 107213927727134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 8486285986010308657180) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 114361222987796) (lf 15101321437) (lf 15101321437)) (node (lf 9445872510601273245884) (lf 140751448047658) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503581351) (lf 138550008963196) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 900814494748966952) (lf 1646789) (lf 1646789)) (node (lf 6912811049) (lf 122059750793310) (lf 6912811049) (lf 6912811049)) (node (lf 9482770504547611443392) (lf 1062971571809648734) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 954870335466537012) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 9150611973642008690728) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 84671925141530) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 3539287) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1144024264971190339) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 9371846805035894243374) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837104) (lf 1062970467868835932) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8043492070650799079562) (lf 963853892469833752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311901) (lf 1135043454868357240) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 9372026976508780085344) (lf 68725718556749) (lf 68725718556749)) (node (lf 17114833147) (lf 936857584479551514) (lf 17114833147) (lf 17114833147))) (node (node (lf 794689) (lf 1144001176099864606) (lf 794689) (lf 794689)) (node (lf 1153027620231151792) (lf 9298113862040845713436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 107764153450564) (lf 1876069) (lf 1876069)) (node (lf 70927023841393) (lf 130855843790958) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 864793392365174842) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611405) (lf 1080966176693944378) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 1071946880798015524) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023591) (lf 1144030866671910996) (lf 2023591) (lf 2023591)) (node (lf 15101255893) (lf 8412616123096857378880) (lf 15101255893) (lf 15101255893)) (node (lf 2056419) (lf 8117306064141126238228) (lf 2056419) (lf 2056419))) (node (node (lf 499741) (lf 711654512359882780) (lf 499741) (lf 499741)) (node (lf 106115557073053) (lf 6198817663272125448220) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 98416223961108) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727329366077) (lf 7305793448880598712356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517145063587) (lf 1026927928699289640) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840344261) (lf 9371981903129110954012) (lf 125907840344261) (lf 125907840344261)) (node (lf 134706081079461) (lf 135803646214204) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 999913479102775356) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 132503030833321) (lf 954868683447631936) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 1035937877001551944) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567834702) (lf 120958091378780) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1035951068926492768) (lf 12416622745) (lf 12416622745)) (node (lf 16711950537) (lf 9372062987713613070400) (lf 16711950537) (lf 16711950537)) (node (lf 7852564533) (lf 7305793440084505690132) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228112411) (lf 1026906486276390940) (lf 4228112411) (lf 4228112411)) (node (lf 4362592287) (lf 810742501396086812) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 135804451143772) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 114361826246698) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526040113757855876) (lf 109964250415176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 9371846796239801221150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108012517094375590) (lf 1112518863486812228) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224751809) (lf 8707854102468317904964) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1269899) (lf 3342661) (lf 1269899) (lf 1269899)) (node (lf 33538930286613) (lf 1144019867797536832) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 1135030262943416416) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 999906878946000964) (lf 1974385) (lf 1974385))) (node (node (lf 12416393365) (lf 3441023) (lf 12416393365) (lf 12416393365)) (node (lf 138001528627387) (lf 1135032459752079460) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376087579) (lf 9371981927318366765128) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 114359544397850) (lf 974935) (lf 974935))) (node (node (lf 6509813789) (lf 900806796221415454) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 8855247889082935050268) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 1112511164086730778) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634747966) (lf 990895283926433852) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2751782949) (lf 878300895061114926) (lf 2751782949) (lf 2751782949)) (node (lf 876621) (lf 1080958479844114472) (lf 876621) (lf 876621)) (node (lf 8121000009) (lf 135805659644014) (lf 8121000009) (lf 8121000009)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 1026916381881040942) (lf 11879653543) (lf 11879653543)) (node (lf 1695949) (lf 9297996775047603634216) (lf 1695949) (lf 1695949)) (node (lf 7583899689) (lf 81373390258196) (lf 7583899689) (lf 7583899689))) (node (node (lf 927837190347636870) (lf 3260747) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568007182266614972436) (lf 1008916280780783688) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308434414017740820) (lf 1144039661221429348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363565) (lf 990900779202871366) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10404224882845128286226) (lf 878287699444989976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1117019160754192486) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846135515) (lf 9298185950421209350228) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 999895884635029530) (lf 2039929) (lf 2039929))) (node (node (lf 794655) (lf 1008893187278503966) (lf 794655) (lf 794655)) (node (lf 11806492703664705601592) (lf 9298023790048298139676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821457) (lf 114361223118884) (lf 17248821457) (lf 17248821457)) (node (lf 141304358756543) (lf 990899681972944964) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335435) (lf 3326235) (lf 1335435) (lf 1335435)) (node (lf 129754989985965) (lf 1026927929504596020) (lf 129754989985965) (lf 129754989985965)) (node (lf 6241755205) (lf 9372026945722454507560) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623630630988) (lf 1062934183985119258) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801155093) (lf 3342685) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 1026937272601968724) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 9371810779537410097204) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007699) (lf 1153043559928037470) (lf 1007699) (lf 1007699))) (node (node (lf 1946378261) (lf 1026927927625547800) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187765) (lf 1144052856904466556) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121531399715726917660) (lf 9150621013826612281444) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114816731) (lf 882795691481841700) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 837761898996252712) (lf 11208532131) (lf 11208532131)) (node (lf 811075) (lf 9150593952646429409308) (lf 811075) (lf 811075)) (node (lf 55531981545509) (lf 13960085623) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023808577) (lf 1153042462698111068) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082833550) (lf 1008908580441292858) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 1008911881190768704) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167116) (lf 108861181181994) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 1035945571368353878) (lf 3825639465) (lf 3825639465)) (node (lf 16711950551) (lf 8855446067257749012544) (lf 16711950551) (lf 16711950551)) (node (lf 1728691) (lf 846773496901500948) (lf 1728691) (lf 1728691))) (node (node (lf 6241624093) (lf 107213927710748) (lf 6241624093) (lf 6241624093)) (node (lf 139100905971869) (lf 774711505353768988) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690001951) (lf 103366106660924) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852565098911132447113276) (lf 936857585150640164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692598437) (lf 1116985075893731368) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 810742501530304542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062975421309026468) (lf 1153024870713393212) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304359002361) (lf 9445723861019995635772) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11342651525) (lf 3350935) (lf 11342651525) (lf 11342651525)) (node (lf 1080961229026328744) (lf 1008913531800387648) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823360118984) (lf 1008922876307046484) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192090799) (lf 882808890587643964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 1117015865977405536) (lf 12416524441) (lf 12416524441)) (node (lf 1008923978503880856) (lf 9371909869724328706120) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114357) (lf 936857584076898324) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 1116978478823964700) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 1008900885000749084) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 130853897355374) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664395965) (lf 114362497417258) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11342766243) (lf 125357413204068) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 9371972897029367824414) (lf 13490512069) (lf 13490512069)) (node (lf 6913040457) (lf 114362498310214) (lf 6913040457) (lf 6913040457)) (node (lf 141303956250817) (lf 9445795923012080205892) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (node (lf 12416589993) (lf 1116999921649516590) (lf 12416589993) (lf 12416589993)) (node (lf 1679499) (lf 8855337967672552390696) (lf 1679499) (lf 1679499)) (node (lf 7449976939) (lf 891794099609845780) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1080973871060746312) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1117024660526923888) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363505) (lf 1153030365788504134) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87421711769747) (lf 878297595049787416) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 1144040762276560998) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 8855446079352376918102) (lf 14967070875) (lf 14967070875)) (node (lf 17249018041) (lf 936852086921330714) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509797401) (lf 1035914785042776094) (lf 6509797401) (lf 6509797401)) (node (lf 106115557171377) (lf 8486403079600620503068) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 12013928490) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099734106334) (lf 1153029268558577732) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 61027123585067) (lf 1080971125033140276) (lf 61027123585067) (lf 61027123585067)) (node (lf 761933) (lf 837768498280611892) (lf 761933) (lf 761933)) (node (lf 13429788191944845590604) (lf 846766899429081124) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 83418980840616371656237074) (lf 3318163) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564851) (lf 1080980468130512980) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 8265006138411358617658) (lf 14967038163) (lf 14967038163)) (node (lf 2007267) (lf 7231817312605183361044) (lf 2007267) (lf 2007267))) (node (node (lf 1946378261) (lf 1080971123154092056) (lf 1946378261) (lf 1946378261)) (node (lf 139100906021045) (lf 900814493675225112) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890928797) (lf 9150666050922397696102) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 114361021792292) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894308389) (lf 954855489308098600) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 8855464061865049227292) (lf 1859779) (lf 1859779)) (node (lf 6778560549) (lf 122057804611678) (lf 6778560549) (lf 6778560549)) (node (lf 70926889590897) (lf 936856487249608764) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764917767) (lf 3506485) (lf 4764917767) (lf 4764917767)) (node (lf 97318524526761) (lf 1080971125435793466) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 1116998272247857216) (lf 14027448463) (lf 14027448463)) (node (lf 9298226494919463764140) (lf 129751902421034) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 1117010364661170262) (lf 4362543129) (lf 4362543129)) (node (lf 16711868569) (lf 8486529200181396406336) (lf 16711868569) (lf 16711868569)) (node (lf 8121131109) (lf 999895884232376340) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730837) (lf 878307490923020316) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697948) (lf 8264898035527627112476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664121374) (lf 108863664799814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768189) (lf 999913477492162596) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905692565637) (lf 1144006673658003496) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1008900885134966814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 114362363183155) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 8707755023276515573828) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 92369178378372) (lf 3522881) (lf 92369178378372) (lf 92369178378372)) (node (lf 434227) (lf 1035935129564659776) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 1144030865128407124) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 999902480899489852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1144037463741677664) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 9371954905720602493000) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443547861) (lf 999913476418420756) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459926) (lf 1144000076588236828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 1116987276057837596) (lf 12953575599) (lf 12953575599)) (node (lf 6510338141) (lf 98418103058452) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345000124) (lf 122059750096938) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745419427) (lf 131954482970736) (lf 11745419427) (lf 11745419427)) (node (lf 1646791) (lf 9372080983420424912926) (lf 1646791) (lf 1646791)) (node (lf 7584145449) (lf 1153030368271532102) (lf 7584145449) (lf 7584145449)) (node (lf 9482770506747171700928) (lf 1071971073811923014) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 1342130966965370923) (lf 864790093830291508) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695883) (lf 8412724196293774934056) (lf 1695883) (lf 1695883)) (node (lf 16040960235) (lf 1062930885450235924) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135017066589290568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 1144050656337707128) (lf 16443416773) (lf 16443416773)) (node (lf 132507057660081) (lf 130855843512430) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008776339) (lf 878307490654584856) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860061) (lf 1135039060579942512) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 9298185957018279116896) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 936856484967907354) (lf 8389615723) (lf 8389615723))) (node (node (lf 532505) (lf 1116999920575774750) (lf 532505) (lf 532505)) (node (lf 869299194305118384) (lf 8412670146501176623132) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772475619) (lf 135804584968234) (lf 15772475619) (lf 15772475619)) (node (lf 9408965512754617893054) (lf 120960239140956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 131403519221927) (lf 1135014320561684532) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 864793394579767354) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873069) (lf 990882087505199140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564823) (lf 1135023663659057236) (lf 1564823) (lf 1564823)) (node (lf 14967038103) (lf 9298167921729048674362) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569883) (lf 1135014318682636312) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138605) (lf 8412580072309605793816) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265136760400524181660) (lf 9372063014101892137072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 7231970443788607258660) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10773348927598900822020) (lf 1008898684836642856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 8855473069064303984668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681061) (lf 140749502283904) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525313) (lf 936857586761252924) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 132503030849705) (lf 1144021520219095098) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040845519) (lf 963880282963492936) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897071) (lf 107763951845444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838659591) (lf 3252619) (lf 5838659591) (lf 5838659591)) (node (lf 8120639513) (lf 1144031962425442390) (lf 8120639513) (lf 8120639513)) (node (lf 16711852233) (lf 9298239982621621616704) (lf 16711852233) (lf 16711852233)) (node (lf 8389566549) (lf 8117414150532183326740) (lf 8389566549) (lf 8389566549))) (node (node (lf 120958896808084) (lf 963877533110681628) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564735) (lf 9150341751067296202780) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 13959807095) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 8707854084876131860516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 107214867365946) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 1144008873956327454) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407143297191) (lf 990899682174271556) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358772929) (lf 1062963874422947908) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 109962438312070) (lf 3227973) (lf 109962438312070) (lf 109962438312070)) (node (lf 1466531) (lf 1116999922857476160) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 1026943871886327904) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762365821102) (lf 891820487888912452) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893333) (lf 3359103) (lf 10268893333) (lf 10268893333)) (node (lf 67623924883483) (lf 1080989267981631588) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869851) (lf 9371972920119112007752) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8707854076080038838292) (lf 991351) (lf 991351))) (node (node (lf 2080612377) (lf 878300893987373086) (lf 2080612377) (lf 2080612377)) (node (lf 12819325087) (lf 9297942725255005323292) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 135803645886484) (lf 123710025212113) (lf 123710025212113)) (node (lf 2089087) (lf 1062970465587003434) (lf 2089087) (lf 2089087))) (node (node (lf 15503515783) (lf 138551552737404) (lf 15503515783) (lf 15503515783)) (node (lf 1712329) (lf 954857690277511208) (lf 1712329) (lf 1712329)) (node (lf 8121098341) (lf 135804585902174) (lf 8121098341) (lf 8121098341)) (node (lf 9482761497348356702400) (lf 1071978771064406110) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 963877534721294388) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 8855473075661373751336) (lf 1794187) (lf 1794187)) (node (lf 16846282987) (lf 96767359172634) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466967) (lf 1144024269602144328) (lf 466967) (lf 466967)) (node (lf 134705007206549) (lf 9298276001523035996206) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919390896) (lf 1071977667123593308) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043618172539944263818) (lf 963877532842246168) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 1135043458626453624) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 9298276029010826690656) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 990906277566316570) (lf 16980599019) (lf 16980599019))) (node (node (lf 1335331) (lf 1144021518340046878) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 8265105201110486532124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693667) (lf 135802840809540) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841377) (lf 140751448440960) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 878307492936286266) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298815684) (lf 1116994973712973882) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104396091565) (lf 1153011674090831908) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 3342701) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023575) (lf 1008923973604081750) (lf 2023575) (lf 2023575)) (node (lf 14430150857) (lf 8486403099391829803072) (lf 14430150857) (lf 14430150857)) (node (lf 2056403) (lf 8707601874500905631764) (lf 2056403) (lf 2056403))) (node (node (lf 761885) (lf 878288799225069596) (lf 761885) (lf 761885)) (node (lf 139101174472877) (lf 7895918118056491204636) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976408625308) (lf 135799619305492) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68726792364093) (lf 936856485638996004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905424130211) (lf 1035920282600914984) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172896167502018) (lf 9150666010240467468316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 1112510066856788028) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926620958785) (lf 1062963873886076988) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 954870336271843392) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1117002670294368328) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 122057603006558) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 3449251) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 1035951072684589152) (lf 16711622837) (lf 16711622837)) (node (lf 15101141145) (lf 9372081002112122585152) (lf 15101141145) (lf 15101141145)) (node (lf 7852433461) (lf 936856484565254164) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375596059) (lf 1026927927893983260) (lf 6375596059) (lf 6375596059)) (node (lf 8523358271) (lf 837764099160358940) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 122057804333150) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653501) (lf 891820483057057834) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 116561320181844) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9298113863140357341214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 1071964475467087940) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304224686305) (lf 8781641078763290329156) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 147339658625028) (lf 3162439) (lf 147339658625028) (lf 147339658625028)) (node (lf 33538661720085) (lf 1144021520621748288) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 1144037462198173792) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211053) (lf 1062957273729302596) (lf 7584211053) (lf 7584211053))) (node (node (lf 1253525) (lf 3473791) (lf 1253525) (lf 1253525)) (node (lf 138001394393243) (lf 1135032463510175844) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 9150666034429723279432) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 846773497304154138) (lf 2040055) (lf 2040055))) (node (node (lf 253977) (lf 900827138461597726) (lf 253977) (lf 253977)) (node (lf 17114325151) (lf 8264979100320919928860) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 98418103189540) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634616894) (lf 999902483181191228) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3825541157) (lf 864786795295408174) (lf 3825541157) (lf 3825541157)) (node (lf 745551) (lf 1135001675372658728) (lf 745551) (lf 745551)) (node (lf 8120999977) (lf 140754065948800) (lf 8120999977) (lf 8120999977)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p34623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d482b90830cd22c1c48e893109b217d4549491d83362b92401c01d002a200c26b84db00e9200e4948803123a128c37f890d083e105c03e807b215a28844e386e30e220a9c15582e5142e26fc3d68ad71471271e4948a21094600a4012841f08f21bfc2108027144a271c38882a5054e0b9450b89bf0f821eb45168a390e3a1b243c886690b35271e37f86ad0dc226fc51a87b50f3e28b451c83730f2219a42f48a2893031bfc3718ac705521c42494c6ff0dce0b7c3884803803a0054849802704f6005437f89810e221b8c0ec86e50dc21b2c356890d123a29745518803156e2a9c3da879f155e2aec1b987910cd217a45554803921a247437f89810e221b2c37186e10dca009c13d801503b22a8c52e840f083e14d435682c7094600944948afd0f6a1e7c57a8b0106e61e4c84c80cb124a200c4e989b384be0e7a494c40f083e14d425186ff0c0224a42718a970f3e2a6c1b990a4925306bc163827b004a00540658803126a26cc1b987910f6a24b42f486691251200e13786fd01a6029c1438ebd108e15b440189c69547103c20f8535005200541e382c704f609bc37e802515462b64574846f035e180454284e30196248405382871d7a3adc42387350b42233a52ec2c704de29748168aa315b22ba40d7831b050621243fe88190c022a14271907901a6029c07a502d94ba1ee457e819b20f2138c3008a9695a723bc40c4a5d881e107c29a8029002a0f1c13d802514ba29945348a79035e145c7a083b314b2138c0659079014e3af2467c803119e1aa24e3c897201d205e836881693032474251841f138e135c26e82eb05ca0aac153890d058e1bfc20b807d00f62b4c4c0907912421eb449c8ad78e3a42543c94981854e0b1c4c080d304de1bf403e846f0dbe029c07a88171032200c3fe88971092223c8078285090a0c2c186856d203a291a569c6fd14ba299448a846f0dbe029c06980f5102e206440187fd112e223c807856d09092b1e2c985dc957f19a42ef4a6191de21224d3c7290f25260615582a700fa01ec0c0816b1301214e40188530545247637f801d002a269c38882eb21221bfc4d3871105d60b9453084cb1239298637f89a70e22271e175907e937f28d43dc8a16934f005400e89a70996133c03a49b392721e7c49a49af804e00743c887930cda19a425b908a934f1b8c37086ad0dfe24345618ad3215a2afc3dc87b50f3e29845658ad706e617a43c88669158d2476530891d03362afa4d1c5c90b8618f40e9490d938e1bfc85689b7134626a483d86e10e220bac0cd890c934742b44db90ab13861bfc03e8027003a0b9438886ad0d661b2c37186e10dca1b9c4dd89cb135e268c3cf826f139e0dcc3c98791061215043368669134e26fc0fc87190df6163416080cf096e26cc237902d201d42be0fa866b0bbd42ae85589b7215b138483850ab8dfe1f043da89a913960b94854c6e10e21429e1b9871d214b42643c950a3803a0054850c4df00e5427e1a08154a13b1b04160509b8e3a1b2284cc41f082e01f403d8029004e007400a856120a605aa84bc6f1053542560b58560a1271384848c4dd00e9423e38e876b043e1dba846ca750f822b92845c1f9058142261e58eea90371ffc40d5087963a419452850858aba05d2841cae5083e105c53a90570f721c0458e871d0f1e1e441bf8560a10309d438087290d9141fe00e801500e9274e4f281af13a541f61398296853709cc14d507b939626a43dc89b6a0f3248449a87b9122941de7c587371f0d41d600e801520e703fc03a42f984e20be2838c01d002a01ba837c4310c2218b2836c8f9112d41ae38e8790849300741f0801500e5091e12382b5049141a605688791023231c40850678a1204723bac27506061ad4160429584e60a523b8c7750d5a1dc2832c2750e460c1a80ec2750601173637587728b8f1c0c0f885990bb50e862e386af0b990e761d082a7073934d6202807f203a220a66accd51a6a1e8469b50638dde170a830cc470f4e31fa82fc7d706e61e4a45ac395071a0b023fcc4b507b1182e43d860b0ff222d282ec8b920b7235c43b5059856a0e62256c6fd0959210e11982a31086237c42b43db87560f6a82bcb2115ca1eb453a4845919a211282ac1ed0bbd414e06e80db0ac2107c018505180f6021a827c1f50b26176a826c07b010a021c039807101d20dec173900ca097239c41a5049885216a4315504785b20e6a822c52720872024820c8c7114540fe1d185b1076d40f61d184290b6200fc1db483d8ff220f281dc617084540e634b8468a06f00fc1d183b7036e40d643d882f915e20ba41bc8e9106d40ce2278466a0630b9c108502f895240b63548899205723bc468487f91ce21fa814c021003201ca813c6110c5540961518847204723e44295021841601ca80fc835203b239c402501b886e1a2480cc44d08cd02ee1bf871d0175405e473881ca02b22f4457880aa027201c416c8d7105911b6227808688d711ac203846ca023145c36b8742a01f11bc25440bb8e0215643e58792816b02d405d8030a01b1c0c0f682c0a0170de43948304a013116c045466f8e0219bc803c1f50bc108c632b81e5046140168018d2f0bf63082801c5e30bd23092800c5e30bce33fa7ffc1ed0bb5038625d80e109dd344637d86fd1a21326e1ac835b19353ff6162830d070d) (ReplayFast.packedGroup 6 0x272c53889a90e3a421a0c7c0f9214641c40528027002a26dc58a8a8515da1e8c570818f0be617fc56e8ad90b261ba431c85c503a60cfc853418fa146029483880f9136e2c545428aed0f462b84171841f081e009c00a82730dda430c4e9833b017a0e7414b8537031e2c9685b81d6950b2acc266860915092c5605290a3136e03e44e58a650e3a1ef458a8ae090630a8c8118830962b1c042f985ff15ba421456c49cba0f242424e3c4cd08c9063e83d90a481f341c44e580a5214603e40c780ff152d24362078029002a130c26683c0831f25643d8896a81f3272c05290a3121a2c941b9870120e20b8c58a89c7081e01f403d8029004e00540aa8153073e0ce419e80bf01f2074c0b589af031e0f1c1e084cd21321e4c3ca86bd0d1617124d7c701083e105c35686b30f2626bc2b049cb814a428c4868b2506e641c4171841f081e14d4248849313960e6a424c37921590a16137807d1092223c1428485061614540aa485181fe054a400c80110a1432e1378284a1931c0438e878ea18f23bc44750a3a14641c2862c07d0672054240dc81b01e9427e298909ea18709cc19d82d90dda0a6284fc07d213d43063028609151d42fe3818ac6a17b01f401280150192032c1a38154927301f40a987a7127206344b750bb80fa01ec0b6894d122a05dc4bc50b980fa054c0bb894ca16f18e43b850b5856e1c743808417003a1e34334858908c21a241ed876b0d621bac25d84ea919b23e446c4833919a20ca859c07d00f642c62ac816ca15b01f4855c2750e520c22853c25f044e009c00a825f0c7a076411150a5964a2bb43d1907915c20cfc84ac63f0ee1424653e87bf15d9422e43688dd91be2372843c7010be617fc5368a69210b19a42c985db056a1e42592cb2515da1e6c5744b258f621e945924b15a10a2b843d88b14a10b1ebc3dd8ae8a1071ba43b7507f95c21e8c576507b8f761e9458c825f13f128d61a083491469238e0c189789037206c471429d84e60a7283cc7a50f4e29924dfc07d04ea26fa83ac71d0ed9238641988cd11c13ab658c8b1d13f1276613982d90531200e4ec8802963b18fc1134b0b82523ab24ecc7bb0f4a1efc53e89d914e21c7431f876c95af18e43b64acf86760d1451ac9d90f7e27824e5c41f081e14ec48689c70672063a4e3c9b70f62272a4d1ca6111b524364018ae90f662992401c7b10f7e29e20c7c6050be617fc0c787b115b22b844d18adc831f2c5457e89a31615029603e8803014a28d40c7890d138e2b9456784950a66054458e87b914ea0cf44f84acf883e103c03e8025002a032c29a902d02a1271e498807d00f615d40b6817f132924360c7807d138e200c4f8818f06620cf44018acf163a28d4052890d081e00a400a8a75069a1ee43db8ae51622160426a84df15260f0456b863d0742086c3514acf9006063c8168ace9d7b03741bf816a959f01f40c789c781fe05420c7c80312ce28d403e807b159e271c572818f02fa0654498899514ea03746e0c37102d5271e00e8015138d2b3e4b3841f081e01f403d85370aea05c60b68179132905b60b682b702e1268e2c989a2946b200c03e8a351577054c4b38a9782722a5a51aca3520e92ace38090a6946b028451a890d1006029451882c704de01f4012801509b212fc49880c7159e0554069830b15660d0458e86d9050a206640c88489567134425f8aba946b243440180a5146a28c41638ab31d7a01f40128015019a05546e08b1d205b0d244f84ebd80fa054c4b380a9152f04fc54b4dc194622acc36f826f00fa009400a8dc102a6055405080cb0616137c266828515ca2b3c427851708de1ffc4498484946b200c052807d146a2c746e0907502a537065598a31004a00544b380cd0152147c54b49a3804e00544d14a35921a200c5498015081e00a41e08ad70dd228d26cbc6e90c72170c35e876a95af180457c4abb95ca29d4846905721061ee45888669163a2c1c38e86eb0ed618e42f48af894430dfc5104aab92ce28c403e8aab063e0c4c8434aab92ce28c403e8025002a24c406380a3123b3ab409a8ed6814b247440180a512ce01f40a8834313e120663fe881901e92a8e57282d907360dc40c18994923b200c0528967017a41c2437c80110dd029648e8025002a0494052824981fe0322052c12510060924549891d1566107c2078aa30a6e14f426f8931014a04a403e818d027a29d419d8eac952f01f454b4aa390060924549891d156604fc03e819315ca137c49880a5152f04a47594a5d87c201ca51cc5810a6928d630385f516222c1c31c8a298b26170a48ec01d002a24744e3c4d509a201d24dfc36d06012476379827310062434572891d159e1c1425f8471152626fc53a90570f722c7438e86c90bea1804583859315f126fe40189bf16222b944e98b1d0f3e2c841b989c6944301f403d80e92109274e16c86f304e6009c00a89d2923b200c4df8b1115ca09cc20f841700fa128c48e82b90d6a1c04184855f1642415c528879f0a8a2c746cb8d7d06760bc46e049bf95ca1bcc13987b50f52423458e8b2105b20cec38e8299092a1dba48ec80315ca1bcc139890d004e005448e82d9137e2c843cf8b1d13a70cec14b8299092a1dc431c863f03ad26fe4df9070938f0b641cd833713e126fe1b984a309b2426454987950cd217d4583491d8946)) (q (ReplayFast.packedGroup 6 0x540b887010e3a0dcc82f85750736200e19f833b019a2a5c4a24171814a12fc170824d213e108420b840f0052009400e801515c205c413986ed0676430c44b82970192071426f84c90c960f641ce839b0eda080c15c86bd0bba27e43d1880282e3427c498807d00f625bc2ba816d02e21e8c0bc899c82e301f403d817092df009400a909f019a2a5c498c9670f4625ba44bc6e905c209cc19d81c9052d15860948eae897f12fc12680a515c229d43d18a7d0ac21ba42fb8a689087035423784aa8ac302ec4bc871d0e022b8453a8561054e0b9c3c989150aea42e430190bd09a229622b0cae114ea15843018a588ac3134426f89150ac215d485e90b88ac313440148025083e131423c84df0e3a1c04210840f0f26158415782b50d92164c44b8531217512fe12680a50f7a12fc380871d15ae210c26884df126224343c9837f03022652486c07d0aea42f455d48978e3a1dbc44b876a90871c0456b880303da210a44bc64b0442423c108484390062a4c380841700520074859899510860f6426481811261210e56385f915f1200e54985ed160d158638e87010842105c4e744bf8f561ef40528ae116410936052824d097e2b8454244bf849a029417085610dd226bc25f8b111006270a25fc0a505c2158437489af049a200c4e184be9007108420b807b00520074380871d06e61e4c83587110cea07b456383ef0ff11c460f4825504851586388824d014a0cfc17089ed0ac2166e37f90a88ac327c43dd85f715b112fe59087a915c90936388824d06760cfc052826105c229440138015097e18e40ed821103da27942f289e8897f093405282610d4612d620b840f06970fdc232424d94a2029457087110842105c2078029004e007400a88970e021c74424824d055e0ad415b837f159e12d425f878d0ac20d2c559863f04ba089475686eb0ed6071c1ed83c31006166c51e45618e2229445678349121912fe052871114a22b8444b8849159e210c31f825d0d3912d6380841f082e19a455f90c9096a1582126c0a515c2225c380871d0f261e4420f841714421584257824d004e00a4207841f084202943888ae1112e1c7438087910cd21e4c20b8a210ac212bc4f0890d0c7e0d243518ab3097e11924f0c71d0e0209cc37689ff0d9218e42cd490d814a2b8444b884914a21c44421ca35069509360528ae1112e19a4329884913c201ec1268a510e22108420f840f0052009c34589ff1086243456e820b074127fe38e870104e61bb41a386c90ed6166c29b849103920e82421cb1514da27fc0f28842962b1efc50bc9210302261a421c2710dee285c4ff891512f20b2c1b080d110852b7656e87bf14d217945364add95b2179456e4a21814a2b8444b871d0e021e44424871100fa01ec510816b05560aec06e84ed09d21bac7568b150d161dac24a85330696082c14d4b15814a3ab45288711004e005410883f70d461da431c81db068e0a3c54b89590f7e2532528c0a515c201f403d8a51112e2c544ca8a2106fe05ac06e84ed13e23ab631f825d07ee1a8a58ac0a515c22b94528818914e92bb624486c895471ba431c876a94a302945708711067e27c2401c41f081e200a51ec6c909761d5427684e501fe1282401c4890a6d09361be866d03d20932388c71112522a8c052871104e60b6c3768297038a2bb44e9880293c3294451e87bf148d200e4f0880313e12bb638880a504e60b6c3768297038a27e44f887a513c12a8e052871104e60b6c37682970392071414c8421083e103c32587710eda125438e8537138602f44948a85154624c2388c0a50e222b8637f8ad785d242a24e7c793219226a61be86748e2302943888a8505c22b5c4d48ae50f52273c59049a9814a1c4454282e113512b5e0528711150a0b8458889a993860dcc1cc825b13512a165428ae116221efc5384a85a11a2a143dd8a6493531c444d489f0950b1ef43df8ae093971ba456b4711814a1c444e589d3150a2ace20f840f004a005429b80cd152e25644a687bf12cd2a1603e8025002a0544518c0ff0195274e170837304c20e624e5c0a5112e2336130839c912f272c82b4711814a009c00a86eb112e14cc3b787710d6a1c7438888cd13960b844e186390c7e09840ed8399056a08424e1d07f0f761e9458c47118e220292466cae516421ea45188b10912f1bac03e9065014a225c466871d0eda270c4e98a318c7e27c24e9cb11211a0b844e7c3730732096c4f849c38e021c42466c0a5119a415c4dbc6ff0e230ba438848cd814a0b8446689af8dfe1c42466c2e1083e105c03e8ae514a228c44b38b2106261ea4588826107320dc44ca85650a92041478948978dd6233405289af0ede1dc438e8896935f029437588cd135e1c743a889b715da1e8c5708261044e27824dbc7bb0f4a2c64130822713f126be37588cd014a1db44d78897912e1eec3d28b1904c23ab244bcaed0f46225a4d7c0a505c21c041b9879107321a2c12d89a993da1eec4f048cd93961c743b6880314ca1ef444bcae10c7e27820c7c0c30a6d03e64668896814b02940c787bf0f4a1eec07c90a320e2107c20b807d00f626a44db89af139e182454d84cd0abe05b40c3899c935f0b8c1b989af06820e6a4dbc9c3163243042668ab2935f0b8c20f840f0e022acc1b9871d098628843c8839f135e14dc345876a9353) (ReplayFast.packedGroup 6 0x269e38287010abd26765e483d117a5266615886c50bb5182e30583b69047231c411498f8d1e19da3a7c74f0eb61b224c3c56711492616204840f12f309e413b803092e7405431648bd915e22f4316496b886200d403f90150c55159e45788bc8ac7159c209856292b31c041bc89a68f271c043c9494d808a0fd41e2493d8e2a1be43ce86590ef924c613980bd05ba0a62496c07d060309d418049218d1a11a2145c28b01fa031a445c88b08090c061bb8300922b01ec38847fd8d2611a2275c24303ea19c225ac4e100e10a162078417096a0a143fe8915124213ac4cc84b7132227844ff8468924324841428341125a0e72490c9150ffa0a14490892d129a261c0c9893c925b2454142840f082e1f844bc4921922a12d420f840f139e25aa48ac7fd050a12d448a84eb133226442bf894c922b1ff414287e3129a0e7419f89728ffb24540bc87fc922b263c14284b5122a12dc49083410f9a0e72490c18715d1245614284b5213e26442bf839d067a27d23fec285096a25ac0c389590fc61ff41ce44eb896a01f403d816d12610a16490841f00fa01ec275816d050a105c496855f081e29944c8819908ca133448a492180fa01ec275816d083e0a1420b892d0abe103c4c889c7124125e62348990925b26444e184eb896a13ac4848985121212d40c28171133113ae142841f082e26742b2898f125a25e2142c991050a42cc25a84eb0f9615fc498c98f13310a1614289e913210a1625a807d00f613ac3e487d314f22ba40c482851d7a2662275c909126242cc50b838509d612d40c289990a6225cc1a489f0942f242425a89849263242425a8931130b05c453c44b59322261425a48e380fa01ec1b880e902d50a5e14b8a1714c90a5e47182971229238e0cd88e2896f107c03e841700f615942af84b71b8127fe1b987d5073d27a6207841708d1273e29d89fe930b26144f4898e930b273c510898512f20e744c88973067a24f42c089fe946b0b840374a2d85520e7a510c9cf130a01f44c8857f0b0a263c4ff8979127a055419e897293ff01f44fcc129027e3c124f8c07d02aa3bfc094893c85f709c408282fa93db09c417d49e98af626424f0c07d00f60aac153816a929b01f403d894c930b26144e7c991138701f403d857b02d926164ce81850e6226124cec587132126560e3822491ef23e447b499180f6396a4c7c07b1cbe01f403d815f1c3d261648487b70f42264425f899c92fb0adc1cf496f8122042243ac8e910e925361b8839f055605aa4a2c1091273405c4024935901a219c43e44bf897e0294484c07b1cc912fe014801d082e24c4859890909be132427083d9097e06144cc898512fa263c4ca83cb0f663e52498c07d0052009c00a801d082e01ec496816d0aba0dfc0b590531243065c0ce8920925b06140ce8986921306140cb8908921b03fc038484b91be212a42ec0a721951dbe47c885c852f0624484428595d2066c49a424d83b608420b8c297050a05c412680a5121a16042bd8461125a296484f82610ede2542496c07d00f605b40c2897c921b0a5c14280a502e22b84126892d1272243449884df030a296249cc07d00f605b42c4853109d524c603e8575121a42f40ac815309d524b620f8417213e0b84130839f125a0dcc1b885890ede15a42628950921b15d403e893109be42f40a9890c92632964549897d0f4e02ec54d490d8aea42f44868a97129a24f405d8938852f05c412680a500fa01ec14b85810aea14c40b6892d09d713ac4a68185127924b6130839d0ed21a8a428c25d04491ffe0e289e4852f0a14052817115c2093414b87ff14ea21440c8896690a301f4816815490073b8409a8eae8fff2b8484f826112ce1dbe0128015073a2a5c19d80cc852f0a140b8824d014a009400a829709921dbc84f826101920e7454b87fd867e25123b7c24d052e13243828285014a05c4570807d217a2a5c0a9894d12721c742aa8793216a4322275c179032225e214bc3e1050a029457084eb00fa2144052828502e2009400a829704c2200c1ce429787c2105c00e802907b20a140528171002a103c1e0876f052e1c0c0f68ac70bfa29a23b7c3e1082e007401483d9050a02940b887a7002a103c01483e107821dbc25f82979b2e0a5a3b7c015081e00a41f083c11b2e17f458044bf8e0219a482a42978be217f45784285849a134426a801d002a01c20bdc1ed0bb905c612680a502e20a5c538817b09a61354588892d0f4e2c6405d8181132105ee0b880a5049a0a5c538807d00f60a142ba853102da05ec4b1428580fa12fc0a984bf02e20294126829714e20284557807d02aa42f4185834709c2137c2648a2d16222a3c56582c50dbe432c37b87a708de0a144278b190ffa1ffc05d88991126264442183e3090d12fe0b880a5049a0a5c5388025002a258c54b80c909c22c443d38b19017605ee0bd8990852f0a5c1ce825b13d90a5e19f89ec82e309340528421082e103c03d8029004a007400a84bf213e05c426986eb09aa14b426884bd07b225bc498876f0ee21afc3608297018e270a388c36f0e210a5e1708897052e071432549c3a13e14b4375840f0052005486184a115560f0c3d1864313f124c684f8931004a005419d80c7152d25be380871d06e61dbc3b5871120d60cfc325867503da2b1a0b8c0a5097e0b84126909f004a))) (q (q (ReplayFast.packedGroup 6 0x4456024843b09320f02889c0fd2055444601081d89b830eac6e048e981fe23a2839c04120e5443e0218070a21b0184160510b812202b2884c0950082092624a8248a20f10f43b1849f0a79434e2df90d2a20b07a41224dc18c2e3702881c2e1042144060de8030a1ff2034801490588b624121e6c4450baa0f3287ec935076d43ee30d90f98c321b22876c43d21d943de0e981d70b7a0a6287ac6950eba1932879c5070d92186c21150f18bfa2d5a42cc859115543be1d4843b084543b6325864f0eba1a8285ec445217943ae2588478a1c310ec87050e98056075a816d02d0531439e21e85bd0b6e439a58ac7630ea2141c58a86c8a1cf141c29d85370ea22bb2869c617043a434a86ec42721b9439622a9050a1c70f8c86f50b7808a42da53cc44514f10f3e1fa8070801300241e750e18b7e41aa86fc5af076d437624083b4a1b70de43948796a1b3164c2ed50d7880e105432550d58c2e434e345864aa1a3208c20250cf8c361864866c48b092e1b22860c4f30a4542f62d783e3076e1754439887f079d41a683483b4a1770fbc039509f808a126484f50b98876012c2df83f5078542de1f490b580ae01c2859c09102620422857c2c101c6039c01850ad8e6218ba854c6ef0941429e00f8070a14b068410a50a388f6427e1fa83c0a133015c018509189860f62847c4f709e63c3c4388fbc8023222c41f8011042a01341168082a11b227c291508788f60f02842d02b00dd4136279888aa01f069c0185003828a00d403f45b98b721704364500189020ee27fec5930b892aae464865e801b405c27b8109001a215253cc5d5079d2516021894494e3082c1364945841601ba490c0950239127621c8049093a0f1a482c23d20a123e627e88d491df114c1ec48ed88aa017404548e9812a0322473c207041e0b0246fc45500ba0212305c3a30c15235e028904c81c31c1407048d5806a25123c2c45b0f09234e22b89209087115c53c47f98dfa210a228c4510ff10ed61d183b487730e8c1dc43b787460eda254c6fd0951234637e900e8e131bdc38444ab8dfa12aa3bfc6f90efd1dee37c877a8efb1be43be43cd874a0f321e7c3a5079d22ce2f2900291631794800428384de0a0a143c26f050d22be1ac8ffc912309d4538487188b22aaa431c87110c5220e46f8882902b237c40a486791be2242008c867002120fe433883e904f219c413481390ce204a42cc8e910b120ae474882a913722c444d48939162224a454c8ef11a1222647788ec90bf23bc42f484191f22102443c8af12092196457886481b3235c06c488191ae22022c8c8e70b2121564738854910b239c45446a991aa1aa2441c8d30d5116464598590880b221c2024859910a101242bc88908092156441840485472164151481590ae0a8a3fdc8550545036640a80d880231fec008507f80fa01ec0b6506b808a0f0a4a6c3a9129924f61b4893c82f71c0c0bd50678e0241aa82fc703215d274e3ea89d2a0ab1c0482f504f80fa419a804c703209d401e3819054823f01f408f411b80fa046a090c07d0241048e03e812287bf0eac1ef43d787560f5a041c07b01053ffe03d9008811701ec045478f8e021e3a184c27506110c1e13a83068f2f1c043cb47918e021e4208ec07d023911e61d6847887830ea41e047958e021e5204fc279013d0a6613982988bbb1c0c2ee4d118e06401a2f0c7030bc1176638185d893331c0c7ff45db8e06176a2efc7030bbd0f761d583dc87b30eac1ec43bf87520efa1e3c3a9078d0f161d483c487870ea41e141ab84ee06aa042c07b010911b603d846c89771c1425d408788b6021a35dc6bb1331273e22789ce918f1f6457041718f3205c2052c7990149231637b8d108cc31984456c54f118a231c4564945825e02444a2807e9b83114c21145078a0e370283dc407082614da83cc2350581232645788c8a0e318444b550578ef2198255dc04508720ea42488abaa0a718447ae502d808e075a815c05300aa0b0243bc87711ae201c03f5023803e01ba03cd05d0c5501de03b801300f1402e21a858508d13ec639f852683bb0a8c354902b10a907560ee801903a9021e03d805b047e021a789c2d905c6031a756c1610581370628286c8950b2a1422184451fed2f4e41e882490b70a8c438885a94eb1fcc53a87f4903f23a440f4b21875210cc1e04aab80f6143c0b28aaa963304a409f8f10952710cc5494b15875a108a588cfb10e6e3ed2583c27520152ba65338a7f0f4a29da451c8a3118e21e2572c03900fd2aae555811c95bb1c9c3c94a9387e2119241aca9310692b5e028804100dd1e163c282410ced2b4e2b98526860b09d41824acf892a14d2181c27506052b2e13d80ca958f0b8c0374abf841a03f403748d191a21aa255dc3f507812ace23d8a30955f00840eb4aab803e0212490c57f12412a6e80a807e952f1fcc3f682e5072d203e46b880e903b2074549c8e710e52a3e02890508c3b187c30e86c8811301ec0444a859fde111c7f5488f95a6223a53ec02d084529e634687830ced29d6370877294e31c8c1814a6d893e123c532c42314b30ebc3644a5187ee01ca51ec2e3072d28862b6852693e310044f84a17a09622da4fac57f08d12036433880c93e30bc410b49e98a0615924f0c07d012a419a4e7c07b00a202124e3c7050e0215a24e1c40b080e) (ReplayFast.packedGroup 6 0x1cc0f49030a36301c403981e9226d46be820852aa35b04848b1811ca357113c23251a98ef2153a8d3c80d119525ce218897300fd469602283e911ad42ce27b90b2a3470fdc80d51a1914614a28cfc3ed08c94676402807ea3370fdc03b519982c207ba8cbc611043146562c08464a32701c403980dd11cd464602889049033206414346519252074a324c649081a19428c7c66b03ea176a8c6c1e904211c86287811e8e3f1c7c3908422a3170da43be5189875210e421151878e3a1f2c3b551858e3627b2182c36d0609460e36b851f0e85460619c839aa1cb0174872517f8e2a1df28bec6d7059e0c6c42e517b80ae0f642648070a2f31f241be866d20cd45de3348794a2eb10cc8355173868e24c28b8c6ed126145be8b78c11181a1794605516fa2de17fc2f98cf0a2df33ec2f48cf4a2db185c326516b8e3a1e4a8b4c43708c528862798a20a2cf140c22b8422a2cb0dfc3cb515b8b06456a6ddcdbb1241458e1bb8890a2c3107429b515f8912124c87d45218a120482202c4052082148287cc6510c961c7c87c515da186075224dc21d04d9123630d861909361234364515b8eba14d28acc1a10369455e2bc853aa2ab00fc41a903ea2a70b6c03b51518a1e05ca81fc429207d45262788120a25b44b42114fbd8c2e19da555c6f11f79215e5558856a28708b410b5129845a44a289fc723060944ce07f8ad6a06b40d40da5131a0f243760b38084a14714342858248a09f00fc2d883b89f83184442a4fbf89720f627dec1cd20f93eee30882149f6f0fbc46b4f0f884e3c3c1da48d788aa015c46b4faf80ae0eac1f784509ef7002c10a4f39884e120469a8f0f9146430276ac7370ae614aa735c091224136f639483790f2136ee1bb81209a6b00f486e45118cfe18aa24ec3e114f10f9e2898511049316d42dd86c8847b0f9c1e040ad9b7636f473580ad08aa092411e8125025204fc7878fbb012a413c0b0816303de3dea124ced5027208f673580ad08aa08f48988fae847b39ac056845500a236ec02283e911ad07be028907911ce428a056c0ad02723b5402081291e1e025409f8fbb024a0922056cf39035a39ac028807b1b7636f405680411a6a08f4218842b085e3efc7d78fbb075212742dd85b50a0e43bc87d8097006206ac0f79050847b34d411e4f5d8aea14d269ac0ad080e34d4215909f1f5d34d6735845b1f8211647de84411f6e0e9479c8f5d1f7613cc69a4f5d815a01047db8f5d1e1e02540a582489ebb39ac22d8fc108b23ef422083a51e7213f469acf5d006e185469a5087a10e4302851c0fd15ad02b685180ad226310ac11ecf7b1e7208f40d08f5c847b3ce401b8e6b00a2414403f901f047902b67d78045214602b47358dbb1b7a0fd487f8f7aa19b01141d4843b20d60f042da90cf2262433287fc051010a01cc0b0816311cd428e76a8e6b08b23ef489f8fbb085e13cc2b790a31f5e120429190ff114d428e73584591f7a3eec2b784f3085e101c02290a30a46229c4069132a27f2aec7d7842b1f6e3ce443bc03710ed44de08080fb058144ce79c9053806e01fa3a8c6950c9902b676a8f39006e3c3c0a88091015a44cc7d7842b0ea23eec27b848100fe23544038809101e41048a14751885629947de8e6b00f636ec6de90530ea23efa532c4fd02be23523a8c503087a15d429b853b092612243a890fb14c9414e21580911e7200dc2d8807f101620144038567202e416c89083b91f7a11ec28185750a721cc4829862ea2672aec8998fbaa11b13dc890856f202e4232899c42f015a3ce401b807f22662012056cfb7226e024473584591f7a13f40af91211042203c0568faf08562352056ce6b080e3ce401b8051008a0f0423d80ad01de01c289bd13707ea3eba89bcf39223f00dc215887790ee438a873c80d00fd423e2de90faa0d3111c42a48d787b2235c1ed4f399e7239ac7bd913b01fe41a283cc085226e4142834ce6b1ef644d41f08ed5006a04e483490e71f5e10ac83c8fbb02ae12048478871076a3ef443c856f2082148a83cd0691cd644ec89a820b008636ec6de8509223e3efc21e821d20f2136408084cd09be44fc87b85350b6e16f4015875108f21b2288fc5091f5e10ac76a80351cd644d41f0913b1b7636f42d4907909b20edc43d8567223d439e73591471ef541a676a8139006a39ac89d80ef226a0f84787809122923ebc21590e71f76120483450e79f5e054476a8e6b226a0f8489d820b1b7636f426c810109be453c7df843d043a439c29f81d50ec60a628a7c42b027200d48a6c5a9229743f403f51499cd6451e1fa9134a23f39ac203845b223d4516015808d03b209ec05551438a46060c0565141891e43ea83cc0512276021482880fb0202058c83c513f88b6105421e864f21da1d8c105913b03aa44f60808298a27701444a2513982ce05a4160513786f641e289ac04300a24082899d01709ee39ac02890b302b20212860c56f218144c62898422a25f052c04a8120a25b04843958302a257140c29a512982b2022a893c1c3006144964f688630d51447e88f8fc0a2470a9c0b7512182be13f4084511f886204e4307896b0c5e1a043988fc3223b160c29a511b8482022211ec22d047a3f047ae91198c2a0852869c45b0109431e21d90d29d5b058c75644a988de12a424290c71131445e1bc87290605)) (q (ReplayFast.packedGroup 6 0x5c40528421081e274c3238830860f08cc0b88afd014a1e743d08af5119a29a2119c90913ca01ec119821b1cea2794119821b00fa49e44208a4b24b248dc80e8307125a2bf453482a70d5a262c18e829912ba02f40c089249083394c178884084672794119830b045238a453488e3144a48fc4dd90c514960c4457e863f24f62bd2862c07d247938a64f282331ca601f403d926f14960bc4714423393ca08cc534825b04be26ec862821f24d14316056927d218a2be2937c329137d08ce119835906be49ba119c9e500f608cc512819112ba0d0c73a484180fa01ec714423380fa01ec1198e2885ef136c063423382520b141c3886b111221b44258e5300f6257411981fb1cea2794198834914962bf417b86d905061d048658743006e10c4801901322b108ce4ae82c5070e21ac4448869108221b442583831ca6279403d89bb0466281c1298af50c0a2be493e80ad043e0cc41a48a4b15fa3aac17b86d908620a0c86587430342400c80f8fbaa4fb103c20b846709ba11a2119c9bb045a0784135867d12ba394c4f2807b1cea08cc10f83490c2a3aac57e896b24e949ee302892915f1394e03d8e52a4f3009c00a8a2503b2238c12d8a68a4ef1dbc423508b8da6422a471c30d11c549d636c90caa4e70d24298927180fa05544ae830f163149be5258849160149b63698282a4d70b6490ac6ed20f943163028af491c70c6c525925915f920c64f2825b044d0b4e05e8150819f26ec03e8027002a01ec93481ad03b20cdc91b8227149609441388a0703c20d84862898b11c60dc40b58ac3019e037437e892505a620c490a50c582fe05e48628924a4d308941148389067a25749348179131549a603e807b02d603740c58924a18b257405e90c4a4cf13dc46a510d8da64432932c20b03ad498e38c89eca4c30df43ca525f8f42497638a877ea4b70d3c1ba8308a117422c886525980fa0ccc832525790d223dc3be525582ea262a109d04b202e085c1098403001604324b0c5f312c1494e80981b6a4a30df48b5524f80fa01ec0b6841f082e238c3f187cd0abd493620f840f00fa05440aa80c50a69492e38d877e986f1a2c61b524985b61bc40e4829aa48f1c6c2a4877ea48b0dc41cd4297a0fe0a5a921c2df0531490616f86e720f948fe210840f05b60714111822920fa097437886ed0c8d48f680e8307054e1ab483e523b845a09aa91cc6f3018a276291bc327137d48d634a875f0c9948ce03e8150a4631da4326522f886201fa914c3eb08d546c61bd91b0921b010448648cb91963e2a913c2e7058146de19e839ca0bf010c144820d03a53f9e3b386c89fc301740184ddb883619ea674c3ab236d0a5616e8294907f18540d0865f107e0852190c1810641232e4658fd6997f03fc03b4aaf80262aba465c3f7244e1a447f2922f2452376c6ee8077119603ec0808cbf20be112402b90791cfd32fe3838ce9197e45ba674c6090bfa306465fcfe10741232e9148077244e094c12c86911fca48bc34c8101119632fc6748c8a9fc344d473f4ce9935e1b8c5fd8601190132fe67d8cbf09c2067467448cb82023f947f3905f231e112402b8faf0d5e1af41ec8fe10f1e26bc26485710ef2348241fc83f119548be2e785d51f9e48b622483ed00ae0f6a915c5930bb1467e224919ea4533f5c12b92279cfe4896028846ca44720f410c413785e204dc086522185b60a5290fc28f03a5487610281a703a5486e04980f7019547ce30a91f2a43316f42db86c88cc302148288159045a198290bc045078948561698200a42709c41b1885a94fb01f428982ff14f948460eb81d503520a44364503f807e40fc43d883d0ace16c421481a10c2240dc8cb862f04f60bbc3988352a3cf15ec8f34fb1828215bc279842d1f61483e21a858108c5483621e841d0c6a14f2905c4490b02467a904c57708c9481e43d85670c4d48162c3846aa40712f423252018d5e12828ffd02522f90f9621983e5078147f62058464a36746cc03f51fb8ebe19228adc43d22b547e606a88d0a3ef1c543bd510d85961c2202fc05f221947d61c28f80a3e71de432e51f187ee03fc27751ef88de12128f6c37323d116362c681dca3d7017422a83d8a3d30b8c1cd4a7d94fa0482888c0132221479e22584649347268c14351e588720f1a8f1c43923c301141e351df8ed21d9c2e151dd8da21c228edc52d0dd61daa8ecc55923af0dfc3ca51cfa39e38c42d48e3aa39f16bc2d58e7e988316e402583c6986f08748b64c358856374249cc091006a043449c807e985f30bc6288c35061a3102617cc2f186e0c546184c2f86220c6c61744a98a8e12a2318c0c3239d036e06f80db006118a631483fd0c614756343916ca3a71c1437f84e8a3a3039401851cf8de60a6a8e6c0e30061472e38a917f0e86222447d51c990021aa2612c54511a1303e6128c0ea38f2db45b4862516e1471620e840b0d0e191a8e1c80111e947062f98bb6a37f1dbc47551bd8e061c0433851bb808e031a67fc5a90b563602612ccff184a181c2fc8c1c984b33fc61286011a5133fe30186090bfa306a608d02b00e9303e6078c1119e617fc67f4c118bf6181467a4c0f981e30442fb8c0a931f1e0c4c751b982ca273a8dbc05d08a146d609a84f7021146ce82185228a7f13dc29345398a72102c29f40e781ce0374038503180e2) (q (ReplayFast.packedGroup 6 0x20620cac6df032945c622391f2927304bc49c510b87de45ea85ec03f21794236096908c826f13dc09b428b80820a2a805c6992015438e16c91808b2300fc87143a7874e1642800c03d200143161b891e8a113010490d507f859649b2839c0432439413e1b2924aa07310a4827503586ca4612801c42f200501e62148079076d40b619c9238a0430cec935463185ba18c280cc6ed22e5404637189b6a01f10543264fc78c2a08627e1c43d24613ee681681d49f6b0f8c1db4f5d87c629e279dc05707da289279cc80b0c2a488a76dc14b22113af62c0846a9ceb112c4964e6b87da119a729c36f049538a63b48a689b9311241f688309b8f15b48d44b198de2170a228c3ab08a126a64d486709603010c93249998b26266257ec3ef20e52be6023921e95eb10ec84f49e182962782578c3e920d52b961f9917495b310d42c091aa958710f43b48a6902de2a9e2818f5c94d314240a6853c949704ec79c498b9b8e37247e1898b1f6a01141f984eb1ce9262e73a898b085600e47e18dc91b8e01444e792252362010c0208f3b1db616bc5258fb914d2201c82d90011f8e2a2621a920a94d301444c58dc71b923f0c4e792252362010476d813914b310ac5724a4b80a2262c6e38dc91f86273c91291b100823b6c09c8043223e3cea418c437106128960219020940f273c91289e586f609124ddd13700e9182e2ea860a93170fdc7e1495d88920f6249ec4130109215e2238856925b10dc81c4925816e00c248ac4f30a4d242646788eb0e85238e1d68a58919b049c735486b824e442a434c691203121261d284f308862152420c5590f2520c634b8466847b011411e47ffa06a0eda33cc4f320d1144630785108ce71a441f98433203113ae02889cf2362489225fc679082a19ca25bc09502350da61d58061201d0c7638c8742860f1b74865429f80fa0a1609e8b188467151c8fc4195815214648f741758de6030c89e40a5817a48ca00ec01d13c9009616b91dc803b0294185802515fa00743cc817514d21f843ee8af515f2065447e88dd0c0a26ec91f910d1449065603e802515fa029418590650466292a0bac07d004a2bf4052830b20ca292c187830d12ba28948b8892502ea066c56c417580fa009457e80a506164194525830f24e62572052c0a5032a05d453440a5832a29a4052886911ee21b446e807d004a2bf48328a4b06b200743cc92710eb2160c56c828516021f1c3e48af915ea0b4438486d30da218145128aa713760b6c14bc49505310a1600e8799249615042a4907f131506560128afd003a01ec3f187cd15b22c040ca924f096e262c2a48e6e832b009457e833f13c905d60ba8ad9004a2bf40ca895d06922792052c07d004a2bf48328a4b003a1e641ac838702ea0b3416882cf13762be449288c7014908ce0128afd003a1e643f187cd249e2b64580898b02e30d949234025803a1e64012817114d21f443ea8af915ea1b34142823311e2237438482d705aa180c49289bb00da2a22142c731004a00740b88a690fae2124525830b062a0c5c512924d12b908ce012801d02e229a43e88af90d9a1f5c56c884914961c643cc807d0e86145428d895d13ca0cf40aa417182ea2b640b8819b124905c60ba8ad9004a01f403d81891d7a262a067c3e31fd10296207841709c6118c0564025819e281c0528a690e62007411987f30fe21c3c0b882c5059a28944dd81e904ae00920b8c171046702945348175850a0072067c0a514d20074067817504660a162be907f030a262a0bac17513c908ce00e80a50e621fc456c8a6916021c543cc8171053e0b3c49284db099e2a9c5619011184a41b4475417586160c6c91f8a2482e3007405287310fe22b645808a6906be1e640b88aa704660e1c0c4817484672c040528a6906be1c5400e879910d221ac47b888924be40442a4817586160c444c5892d149505c620f84170982136c0b840cf814a107c20b80cf0d9a1b5c57c8aa70982136c26981718abe0a5a067c9bb02ea25740528a69059a033c57c8b0106be1cc400e879900fa01ec0b8830b070e21a447b893d24be2bd42a087e502da2b642a4898a82eb029453482cd019e2be4580835f0e2a00743cc831d070e21a443588f7111224f43a18af50a361f9456c4171883e103c03e815502a2160c56740cf96020294534835f0e6200743cc807d0e0e1c243f888e50b0621bc1c3830b063a05544ae40a5819e029450340cf96021c5400e879900fa01ec48a836f1376033c3f3825915f2091c12186cd05aa194c15d870911b223dc3be877b06d6150492a40cf86de033c12889e4819f108420b807b09d6091a052cb010e62108420780a50c8e033c25f8284819f033c4f240a586d21c5400e879900fa01ec3f587e715b22be436680a513760b5438488d911ee1dfc2a085490a8a262c561837101d205d2052c261050900963ff8210803b108400a801d082e009403d8233014a05c457e830716021e843cd879f14d22be456c871105c224a427084dd09a6131c5038a25135e24945448aa701962b0c1ec86af014e05ec578867b0cb64222183c233014a0c1c1708373073e08cc0528307097f096c4f2430790920c1c119817115fa029453487b70f662bd457c84bf125209741a64307846605c457e80a5060e2c044188a690f6e2bd425f825d13c920c61838b010466) (ReplayFast.packedGroup 6 0x4ca609281209dfb3dcc3078efca64f086c57c532585e2465c0058106a6470e4c1325321872609a250bd2b1142e4bf298fc60f0b5219fc03c531da0d2051c8ce4835906a446298dc3f7226924d62159003126a4002202c44708094b1639b92c4a63324a40ec5317843609921eec05707b9101639b860f08560e8c2b684f30cf2101445b83b32629390e342862b0c52184439c8e42a62b183c3408626a6270fdc62d53018c224c0433e8078a05f0a3c817531180560064066530f8826102c233502fa05e2be2985c6810c1e4c2a986c82f107a4c06958930122b14c2e39c814312e54b1634092c4a2f71a048bd5309843645ca983c6ff0e021fd2982cff324e63bca981c59d0c5d084e178813304264672980c1fb24754bfe208840908d12bb62498aeca5f701741ec4f69827e2b4a7a4cf6925623d22569c73715a54be601c85350a7611ec092927ca5d314240a6853aa5c70104275529f851e4a7a952c14b254944ae21a8577225543f603f859d21f94abe097911ba5c6467248ac56f122940f697d903d1d9601046d28fb6a07b00e4215813900fe201480b92fb00ba201c82d8f9b255e3cbc81e83e108a23e644668f030b6240047cb903908f6202c2b392ff08aa01741ed81391b5236947cd85d722364ba48388f5aa5d3115402e83d91b52369433e86851f3e4ba497c52af807210ac09c807f100a405c40585671b523ebc7cc88cd1e064abc97fcf9d25fb183c33f9048a5f73e4497d8f9a8c1716a430552fba5f64b2e215803925954bee0928139025204fc7658f0322123e5a965c07f100e416c7dac42b007216a47da460b885600e433f83e30c153dbe77792e31d613bf67b792e31df9024e04992caa5f3160c27752f7828a4bd639b8972a4d7110c93552f3875e06a401852f184e6032a6facdf71bea44da7f7cec325623aea309c3e31fdd13ee30984fb10a94bbe2848122a5db1ba42e5447188e212ea176c28905d94bae07f849509dd4ba625884b908aa0174265870f0e160f6c30e85d70f0a0b02973c2d905811ffe2d787fea5cb416c55f485789fa215a897c05d08aa0f6c87281f5225d4b8e223926aa5c3014404152df930e18a296ecd35114604c627b84810262148a7d2cf930baa3e92833c7cd20cd4b6e3768538a5b30dbc1cc505d88520edc82e862ea5af024c01851bb8c1e19e2817c02b237511fe307844510a911f623f847d205d4b563f5839ca5a7160c29d52d186e61e528d7cd35090204ec8d78878a59f14d426087ec825704ac966c2f124bd4b2e04a816ea593484c44e51578a06455a963c83d21494b16307862ca57744dc0375155a2aa4ac207ec0fd25754b0e1a181d8a583067c7dd4099813200c295fc27304ee076286fc4df09b214d255fc03f21bd129e13982770d661b142e181d881b3010407b80930191023e10682050581013e047804f01e2129c06c48ed829204820b3c167157e23b295ec0dd05814aee14691baa57321fc53c52b7a45633e295ac28f21114ace4788742a5631844852517b8c1e01e2476d17b02dd0dd61ba824482cf010c028816711d92afe0218051157e3ab2957c45500a20fbc1ed85d707b212e41d592990086446c03a820d201a3ab412052ad8aba1fc2951c043041a4a8a955c02b03a523b655f82c08483090447643df88aa0f7a954c3e31bd1491e22c8165248e048a4b7c12712dd4a9e147834c9fff002c0584169848205a47ff524b88b2014492552a58a1214f288dc101226e3ab488d52a3851a074a950c4fd21a223323fdc85f0ff54a7609d929ca53f02540a491baa53b1204860529b8a12047a897c8df13ca4392794c509225d164679485911ecd4a6603d8051008625e294bc413080e14f4268853aa52b04e4094813f1d65449e0e89126a5270754861826ca1d3005c8744f6d9ede3b0c5258f6ca52309cc13b81da961704f409c8b0aa51f16bc75d523382ae48cc0aa5289885600e409a9289251b410c03f50dd80b24372945cf4d14963d3a944c4f7026a149a943c5af1df54a162d78f52a5073d347f991191ed94a06205841d0c9949fe02d907887bf1c0c382805d07bd483621e8649241a193a93ec07f126a0ed279cc42b007204cc1788f3900fd49ee0358076903b34d440e90b2a4f3087c3b48648a4e734d449a9002a39b06843ff4ad780d6439411c823511be11541d5805100f601048bd8ad712f203f40f7921b11af1c0c1ef406ba1ca08e446f84552322014410788d700d60f6c1ec86bb01d2403246bc20f21ca08e411a88df08aa0eac8c8805100f625e446b921b07be1c0c2e391cca4e3087c7e1511983424462879c43d21e549be09f90c0a4db10f4323841d0a69403e203900ea4d713f442a506989e618548345269a2760404898526581fe2b5c107913188b20144898525f89fa057c085525984f209d4090525581c603748dd524f810a058483c524d88b2492e0b28084a48f007c042523f841a01ba91ec0950292011c14780cca473102c20e864ea46f006c01781d2a46702540915231880e105432752238de241f290fc6ad0d7a172290ec4890a79486e38280e905810d561a6811106a9415e2239056a41747a413651f38baa1a0c3bc8d30a39b014403d88e700d647328d4c6e90b9146161fb8830a30303fc89d517b81ee2b5a8bac5d522e145ce14781d48fff00fc3ff48198592))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac10f8cbd00a24144872842b007201fc403905b076e116494784131e91407e10f93329ff30dc47fac0dd02dd3fc62a583cc9e434b944034d878e0642726bac695267d20d641a8abe965f3c8411c8235226a184c028890d1aea01dc1278255165e065c6224d75885600e46ba813900fe201c82d8abf1b12361c89b4d759aee35d489b4ee99ff23d4477488351ee11ffe3ff8f509e4343948c88f21040e083c0fd8051121a414422c8083226a184c7b7c42b1ed63b0c75d928f23993dae2158039074604e403f880720b60edc2c892850c2a2afc6c48d871e9e3ab495792869ecf1da49744f2180a201cc00b890d20a2116420991350c2646447908f4b885600e41d18ebb1d863bcc55f81a10c2a21ec439887d1ede20f44068fc700fe0bbc9944f219e42014482884590826439489a8613232204e47a4c039085601fc403905b076a11ec1db880b119249cc9428591157e3d347a38f4f22b617547aa868322e13c8689a8051121a184c775c079085600e4778813900fe201c82d8ee9957e3d42760c07f027235d275cc05120a211646fc8083020246447568ff91ee23fd47908615255d285e09c896a8c270f843099225047208d4116844f106244d4028919115b2243450b83df24f642749164a1787c63d247748eeb1d82285c75c4f49885600e409c807f101620f47a48f4b1ed644647f84f498b5224d47a44613a62608e411a822d07c60f8489a80512322243487e842b0072184c7a38f67203e3b9a989c3e307c244d42158039074601448c8905121ca020c22c86131e8e3fac48685af1dce04e48958fed1ece18540d0893500fe4abc7f4880b100e3c74417905b02c605840db83b904fe11ec56180aca257183c33f896aa03f04e403f901f223143f61ef845524f60f6c84ec6bb226d3f9e3b092e88eab1d547f35037865a04827bbc139027e3bb27abc6b52139188635786209d8b2e445c785eb1725042e09f813d1cd9041e083810b00163afe201821895fb015c57e42ff9d7e49cc7ab404d85fe01e42158039076239c4989804d1d3a49cc0a38e1700fe201c82d83b71c4f444c8e7404da62601e417f8e71085600e41d884351c4e385c0a1807f100a201c1fb8a8910fe416c4348e8b076e3aa48e78a79009a4ce2713d31300f20bfc738842b007204f403f880b100a201c432901720b60ed423d8e4f086a39c409e8e27259a0bc4751844b2256402c3988eab06470e141914e27a2c6389a17fc2ff043601e42158039041643f470b813900fe201c82d83b70b3a2abc99c8e949c7745440904d658686032a536cec524e63dda17fc3b1074201e421580391ac6359471d91cf157e007443d887d107a203403f8125262604e4094813f1c2e389c74e8041012a3ca428484351c9e0bbc17f81a1043240dc7e3860d04f63aa4066844d14d94c4e03c8e9484132d345cc85f31735080e104820305813f1609e813f1f8939d62bd8e74a527082c949495d80ae0fb44ae53018d2e118a978d13700ed118e1fb8ebc88931124231527983423ce2906c42b007246660a3928d0e7628828bdc15f1c4545362bb8e74a20f087c8fd505d883a14f2792c22d21493c5639d852a9db31da493c92712502186488385c89ce704a47924e4381ee42126e2c769087a193a6e1c769241901e6215803900f241747219191244a273c22782390b524c7c1db887d101a01fc09c8129027a3b6478a8dc31b8a4662721d05d00f210ac01c85a9263e0edc43d887d0ace203403f813f027a39cc736844d2016390c4c55113841632fa82ec079085600e4056813d229940fe0208073222601da7bad33d04ce09b41b788b523d138761608c0904d633461b98676999f04e409e8e0a997b04f40564c09846e4cd259bc27925e101e6311842b007238748c88079226a082c87e85a9076e21f4406807f02720fdc98f8ef280f338748c88623085600e41d883a100f2489411a85a9076e21f4406807f03224c4c129824f04a232f46688c0907da177c2f78cce80f300e42158e1d0c460ec41d0830b0b520edc43e880d00fe049409c81290316064403c8f752266096c65e806d166d01e62d4862307620e848c88c5b166201b489980789eeb3aec82e8ec280f33aec779903f0c1e45ec03c867d04da0e4c7ba527788d6138403b4e1d8c46387410590fd043610ac01c927726020edc43e880d00fe04e409f8e071c264c7c3088e1900f21134342900b1c354c06021859d155e294293bc42b007238442d48139229543f610d842b00720ec49959309024a43f28aac13900fd38761858e1d0c4610ac01c83b1239e0edc43e880d00fe04e40948e0520ba381a884c3f708cd38ae0a489209c3b028431183b126020c2c2158039239e0edc43e880d00fe0494094813f1c56417470e91091c9541761db887b107a20bc82e4e2b8c460ec48e78e2b1c6e4c7c3088e3d00f21134342900b1c7d41768aa86110342456482e9037232e1b6416390cb0e320d8493b89eca6830e248155301885600e42d48e351c920edc308887b00f220bc41e868526020e4c74c533f872609b299ec27304ee074a99dc699240932fe1fb8cbea6730fdc512533787ee479a99ac23b05814cce1c78262a6631604234532f916a09aa996c57b08d5458e4f08f2922c64a92231c3eb08c54b9e13992e6a657011c147930915f200ac0d490630199) (ReplayFast.packedGroup 6 0x8b411a82391ec2177c30a9119107220f441b882d1102202c46090030cbe198c7e9867d0d063f6c59783cd17a63f5422c90dd249a239c43e4bd38eee15142c1889704a231e2597c5f90c0e4562007cb2f001e06d602283f309d5003e59791a5008a0144007867f0c1e3aec7a38431006a04e403f896b101620142ce88c910fe19fc30783a5088a175423f865f0cba08b4828840708b20f0c7a783e11fe1003e2d5867f23222cbc6c3820f2262081c0fd860f00a22f4c0418ead006e10c431588b7117220b48ac81b5001e3bf25e9c22d17a5362e89b80709b0f011402883f500e52f4e2d5867f0c1e00dc218862b116e22fc825880d22aa3fba597c0090c460e846c3806b165e48941168257049e2f4c33f85ab1905361e0048b2f244a08d411c8d7587ee4bc25e9cb0b0c1e3adc79e867f086204e422285d500fe469c32f4b3793aa06bc4f34b358b5644aa597cf3f1dbe16ac09c912a965309fc0db4ac396163cfc76f8f61158602b2585c037006a3ada561c1a1150b050c13f925300fd29e61f18f4690eb2304461887511020edc0008a7894db0f8c7f64a6988b243724f8c3af0812106c32691a90c9524f6021933c923b1a0c82b48b3903e22ac2a7487d887a22cc3ae815122ad20d682d83b885ff44d489d84d909be0874105843d082641ec86f915b0ed240640ea863905fe482a3ffc96f17a64292309c29500ed0bfe028823901060dc413541ef99022fe42f98c8481cf04bc78840098012014499c861300f21ffc43e8009244a039c8dc8835089e437417f8239085600e40f7428b87ee4b8a073c009139e489411c82ff0126184c03c887d00821ffc227842b0072039c0b0828b03df01fc7908d8b1b1a07ba145c051024a3f1409f828b1c02380c83c40e782de0fdc0734835827e39ca2cac44500190bfe3ff8009244a08b43098079085601448c8887d267229b42ca883505fd21f60048857889e46123ffc0090f2f0fdc56c45959df249cc7fd4263923a04cc0a38eb28013165489d800904c608e411a861300f237e46fd91368b2b0024131822d0c2601e48c8842b1dd1164609481391d690c9610780ff0082014403d843d092a215c8b18b371bea165484480850f2e05ba10ac769087a29a2004c263047208d459780512322002489d804304160874899933d042a1164042816524d2137c2718d87134e140c0a99295168e2dbc2f98b6a842b0024105821d00864cf41319133227608e411a8b2f0c2644dc08086ab042a24f41924215885600e414c81d50b3a0edc43e880d197a01fa004c263045a2cbc309842b007201448c8821508b202140ac816507de00246ba87ff00fe202c4028807107a405c82d9283076e164494292870c2a3dec8da47ff825204fc78f400984c6464459783ef042a014422c808502ca437411c8613001203fc899824f04aa1e5c142815516c2065c594479781fe01042818575092a269c59b88e6801308b42158039161601fc4058807107a416c01c842b076e02b4004859113e24a1a10ac263047208d41168b2f0c2610ac01c83b1074601448c88215043e0fbc3ff80ff2266095c12a879710ae162459a880b100a201c41e905b25060edc2c89285223241a47a74857843e3ae23ffc42b00721ffc9828f6d1eee01fc405883d22324a2c75d47ff887a1da43ff867d150a021442b8a6994d213447b3485788560e8c0b782ab1ed63bbc7738ec31de63ac430a85d510ad2a1684e92308fff1da43ff900f250213440428ac30556038c7b58f4a842b098c1168b2f0c2646441f78a85001310ac01c8cbd00fe202c4028807107a21fc82d83b70b222afc9428615042a3d1c2ea80088f2f1d7c883921f0f2e1fcc26e87ee9d73053c76c45958822435c80786e90b921adc2ca92d7058137d691192150c9124f63b4843d00a203ec26c90df158624f26bac42b087a140c3b4857525f122ce10f8d74912f160c3ae87f28103104c04081228fff10ac21e876925024be2192cd771bea292c6f9426380a24144208861300f210ac01c83a300f60c9489d8043041603bc13191331de204e403f8807101e416c1db859d228a00c40d38dfb1d71098e028832520a2082c20a8407165e184c10e826704c644cc84e915d0c9d0c963098079085622cc0fd83251ee23d440d087fe864b439459788b300da081c107805100f641442088325008225e422c80830c2610ac01c83a323223bec775889704c223b42c48b35100a201c82d8abf0b223d4c7a790691e992cd603f81930322062c59a48ed829e1da494b4897843e104c44b8269201e025419688ec9df710ac01c80ad027a01fc4028807202e416c55f85911b123d3c75692cd1df5225e10f826921ae403c1b88341112e05bc07180c69dd7087c34a9320965712548ad48b3a2660c96028905108b2020c872861323220c940fd820f040e3dba192c05120a2116420a8413080e439430991911dd63d24080806f002e3d2c80f82a90bbe10ac01c8cbd00fe202c40388c910ca416c1db83b50b224a14192867d0d2a2afc7a38f4f22ea3d52192c59d015a32f4135864707060b943988325014e401445985ff16553d26597861300a241447758415080e020c7a4826704c61a541b8839b213a193c6e283410b363ddc5a38b690bfe2dba84ec0390856167431c83b710fa203403f8125252e3dda7a4d1910c26)) (q (ReplayFast.packedGroup 6 0x165c2ed47c38de21b22331c73b070a1f0a000d31f25fa000495c88b68cbf401c91585c703ad16b6209853c8b2313f4868925e8a9705940454543906a201a252c04b08720f0a212c69507bf160c3ae843d24da457c3234323887a3d9a11cc769154d08d60af88cd09fa22ca084c7390645024e21692c480d71cdc98a400fa0d2227c48a4009812601ac007800900a2464499c8fd880d7003c8a3806b001204246ea4167a1f63712035c00f226a0fd4035800f0416010c89d8009084a48944e78f3b045a08d411c80dd1b963d7c0b382c11dba215c16e803502720f7c7e74425801e44d400483ef1f910f7e917867f20e2202c2ce883d25820762035c06b0127451c007406b80d6042404942ffa67a08742534109a636003a049c00f001237449348fd480d7003c89a806b086210bc1fa800f227600240289339020203ec6e88fd71fa60bfc83c406b801e44d41fa800f2276002402891812672040407d8edf1ba241e40088009001e014499c8f610c2a44d42ea8445074a0f844058805119221fc42a8679079a152c7e9865d05fe19fc7eb4011806a4552007c00f002246440048de1012637f2008c00f00d6024c6c4804507521adc15e805100f600dc0088df708b2493454780851af606ac6ca822d02b204a40189119011a20ec41e8823101604241fd807e8023003c1ef806b012637a4008842f0849024e00786b70d56113c1f98ae510621712008c541088a0e94035804500a20ea400786b7057a0ae403d8d89006e06ac6ca80310c2a068404684a51aee024c04a801109fa35ea252c037074a04e403f880520d2109655d8df287fb0fd483541ff8ef22ef2035c00f00123754007800907be3734912844f1b2608b46c285d5088a20fc33f86831bba37942c3892c801f0024028919100f6003c03581fd1bbd01ae028806b036a020400791911ea6003c8c881ff1de601448c8842507f60ff47fb8459249a2a3c0428f231ee608b40ac87fe884b04e401b805123223fdc22c924d151e02147918f73045a056403f88d51016100c96341ff801e4644779800f00d646440ff842f15763fca0ffd191027200dc022807f100a202480b9041119a3c8c1fa8abb21fe3fcc203908680d7003c004919100d63b948c880090082013c7ec406ba32200240078f4500d6464400481ff085e1e5c7ef41ff8272464400492251eca08b4227803b00fe202c41e92b1230a3f92035d19100123f64007c00900a2464403d800f03fa36040358dcb0756439456b89791b2208b40199119107a202c0ff83258d7648b20ffcc351d8101ae004807b00a207f436282b123220f242f0806b008225e42088a8f1b021b1435982730b9217544f58a2b15e6093c0d789c083fb0ea4022897880d701ac0048dd080d700246b88d81001248946c8822d223220f440590030f2e375a007c00f15ae0024028806b121a0fdc1fa8fc880d7003c028806b01030fd4486406b801e0a2c007800900a201ac218842f1fae3d847e98edb1e2e04a4486926522663f542ea808120a2104c4768b2b015a3f6c966868322e223244124081840e08e41278257064901ae007800924ca44cc0358f611faa18541d28f3f1e2e00dc094926b233901ae103820f0082014403d80951d5a493c04184110826020411c8031124206ac0a486bd0605013e1fb84ea801f002402781b5089e003c03591851e8501ae0279225045a06d4227800f001207f4035883107da3d7c76e8615223220f441b880b1182400c7e5900b229a3f4448e8fcc80d700242279225047208d44e788cb07423f3c03583ed25f649ec60782eb243507f60279225047208d4227800f00a246441e485df0f2e35d41fb820f049e20c4927859102a617545b5404f809e4694022805103fa4144041845902b207fc7738feb07ea2aec8c98fe902c610bc47c8f1c83ff013c2ea81fd00a241442038083234a01148c883f515760f0c8c9807107823ddc915816306e213540a98ba5033a2e120fec051046a08e40eec04507ea362a027c0091e7e0024585800f00a2464403d8fd71dbe04e402783ab08aa237c8728f6102b208b411a9119107620f4411880b200601fc7e983fb084a25bc78b8509084618642ed83ef07b5013e0048edf0272003c7eb8b0b00a246447e485d50cbe414404184070826105422c804f0cfa1a0c7ed8eeb015a09fc0ee83fd085e3f4c3ae8f610c8e06842ce922b243e06dc8b288292096429432c8cad177a456c816889683bb002476f80ad04fe2c2c03f880b105e3d8456181a1036317ec0d8404f8012014482884591faa020c0ac8413080e175422281391072150c1fd83fd085e3f4c7b0887d0baa11146e78dd3043e02b4027865d0cc645c43bb8fdb0d2a1d748ad858309ae1fb2027c27f03422304461882b106e220402781b7036242947e383cd0b5a168c0ff81fd045e0bcc25281dc8a8700242ea8445074a150c7b048398012014482884591faa020c0ac8413080e175422283a502723d842a183fb085e3f4c41c887d90fa3f6c2b88779115a45c243ec415080e43d241cc1a107c2087c056827f0cc6230441581b70c0206c2331c6150cba45c43bb8fdb0d2a1d748ad8583112e1fb412d84db00ed150e30a807f10162014464885520d219748b8854b1fa61ddc2a18fdb0b061a543ae92cf1a1d197e0048fc90baa111476f80512322) (q (ReplayFast.packedGroup 6 0x2e862ff85f713892e7e4e48b130bf62bea08bc2dd06da045c759907c9683306c8028d29183e349a4dfc51f0a362a92490c1f71249045e1b682dd04e60c0c35a902b022d1dd639f80ac86d30da43ba85ef0c0e33c23bac369181617b460c43698bc617ec2fc8c0c822f2e7c4df82dd06da0c0c7ab83971682248480e81170d5a0a64060836904e61ad4101872b0d7a445c8f48775124a07e42088ba10cee17625d0c25f0d1e48ac7dc4b9f85ba0db41818f570d5a0a6413983970d6a080c39586bd11221dd44df825103e609647dc8925075210245a2c64d0b852d06759893092430b741b68303203a1ab44908298967f04fc09e8dbe924324842098419081636e22a3cb3f0a8e2e7c2a68baa8a8f15242a38ba0967f2d0459f854516893ae639183049d671ab41814b6596ce2dc428b8b649cab13341ed84ba9b370b7414c86f116011dd60d3877495b3449c9114925818224920f3c1eb03cd1ff621b87fc836b02b475a81b51efa2b6472a4d99885a3b520dac1b51ca922861f18a4a836b3acc75a842f165602b46cd8d99036a13ac9718f790066010c7638f2b09022ca4450905b0b5e0ee275ac3f70159187e30f84229d673ad47598f789d6b02b46cd8d991d6a10bc0568d9b1b320f844e791b925c6056477f92671d8d3ad64e791b90516056477f881d1d8d3ace0568d9b1bf5288639b8a20951310dc99b43b788560eda3a4c45b00a2021c038807311da037c9134725838a1d220f3c1e700611126392878e8803053c6e143ff8d2611221fcc3a3084e41a21f2c3f707ca0fe44b78e5c87f311041f2857b07ee3ebc72c84451cc60ffc1fc8e731cc2119423584330d1a395c02e8fb511463da21f2c3f71cbe111c73183e51cae10042c08e5d1512382459488a120b6406c6fa85a91cc12a2672f84431cb2015c1fb890c8803397c2218e59088e398c22083f71ce6398475a8eb30cfa1a3402e840115123972200c40107fe0fe439b8627117641047b443e58886396402b83f708820f64022843324060f9275ac59d0b522b9472b4eb3888648a472c4e738d1245a2252ce911cf2129471a4e71807210c454d92fc9ccb01ec22d903a9be710348b040e392b20dfc0b6817315ba038c09041b98a620d043b841b3837200140d94cab99560c346654bef8d5a1af42e54bd997d62f6432c8bee983f17bc60e4c1b9be6399460d85e5183d39962ff85f31a4937ce30285eb0bee30626dcd01d060602542898df29b6f185c22b90ee80bb3e7c02e8ed11b6e36e41458e6499d70fc48f3405d80ba3e3c6db8db91cca06d47cf4469886e11a202ec03d027233ac7d384811ce23ea402e8f0e9ce333ac7d3805d1f3e39944e791b902b2207478548df87ee25ba02ec05d1f523ebc46f405d80ba237e1f18f9480bb3e7c1f08db71b7239c47d38b291142399482d805d1bea11b446f91b1008616bc79a4e7195123e7a675cf9f0f2e3992656c07700e6015489b423f847e3ab263ac7190e8246fc4f6474985b648523a2c1e919591a963a286a50e910a5e16f829698e30dc40b94bcf8f8e43225e6cbcd18e22f3c2a68c7e979b31d45e6854517ad31d62a3854918e933566878cd519d633624fac69313e939be02283e900ae01d2717c13f02723b5a687c7771a1d31e63d38c788a8710ac2a14837862a20da234c44d08d109de13b8fb680d710b4035400187c600024f8c3a913e1380e1d2926a8263109c0984e01884e4b726fec42f24dd2476172891c9b7702546dd42878dbe0a1a17cc36505f125be21a896e9bf720e40da4df9907246926fbc695220d37d621390008cc3111c3304df380fa44b26f2d2bf2421377e00b91449bbb39c40048f809baf1c942114dd587c601322b4c4c90ad135261f7890c88ff0e9423f4d4787d633a24c7c457131d16e67178d491a8e16e26e9c23d07d2114c84890b69b9f0fdc6e548b3a0d601142ce83c10c5e11ec4594dcb8d26161c8b44b2b9efe0024737404980922caa6cac69700990f3e02283ce9b27005c8534d91828a41148014d8d9f161a147c74147828e414a6c5d2c303ad3626336837d0f21361e00b801f00e535ee6758cd51a7333ac69c4d0f9af633546758d0e9af71e8c3d5879d19b535d61bd824a9a731edc69d4ceb8f7a1e9c6754d0f8f461e6c66b4ceb8f6634e2656c37b243531e63cd87a5199530d612a82e125b12f4e3d187ab189d150e01c854300fd2ef66408c5b0be232125c2c25723192cae1f8849916412ca6213929c961712542c08509029614da56bc75d25a52b0e9198720951f487c323448d891a46224bcc07d219925be2259208927b05942b2492d8ebe4752234c68908d116660f885990bb924763f389ae850f0b240538286922b011c14781da81bf037406f808491db41441bd808485f31c6c17c40998086075c16d808f2056026246ac43d0eba475223acceb17b6152468040e588ea039404f48c9889e11a213bc07b04ee09e41d58fe09187185c21e91669183002481e483980f620e245bc221069922ce2018528915b068401d8b28912f0abc159827504f2046c8a892589103087443ec20b1279215e21e8dc0907f09dc13c83ab213120ee2879246907301440fe4835829a20d241bc6d9063920d62849258826f00e4215807f1e7220140059017026d20ae217842b1fa520a62ce90ad0a691ffe10d92a68b2f) (ReplayFast.packedGroup 6 0x2e0c5d846658cca2d442f28b528ccb17cc2ff8bac87a30384169893102ea1fb41498d0519ea0ae4052811705ba2e7c1e8866500ca0b74378922303a205d41398ad925e6106420d84cd174119964b3896112810f4e2088dda87a31bc413990bf0b2643641d583d307a2199456c841f17412e7e16e86f1244607445558015126203841698d0502ea0f0420e8a2921b247541ce47ed81c20b4c1498d0519ea0ae4679817505ba1fb4378861d24451fb66078931014a005426f87ed07391876052827303922ee485f85930c3a176a5adc65923152d0e5ad854916791176373845c93d31b4436b8bc0933b0b548ee493181fe430a21fc2090e4110765e2843e8413082430090f084132ec43048b5081c333d41b88015022e05d4070840d083a047c80c839d223a2e7a070ccf506e2029400a811702ea0824203840b023e048c49880bd003e02741ce86e70de20a544a681570b06456c21a89e9044e43a403684e501c239542e782271f0a3e6c2d4899d030e31da25bc17b19e1082600a84b7041126765e58bd10766267225bc39d096e160c5cf44b7a03205d425b8b9e8a27177460c44b78a1214d2104cd0519ea0dc415c8015022e05d416e8273096e046c08f82950532430c00b801f013a104c2898c410de2341c10492d508ca3e1403981c50c9e3e6c2d48b688e4330745c642099a0e33cc08b8cf506e2047c209811b003e022c16e84b705321bc437386af02ea0a5428490c30e4234140528015099a305c32781c5073a1fac8e283ef0a8e178474d8b430412145c5a74b439752061c5a14b4f974e2e8c2ff8b4e982f045c67a8371002a0b7425b82990de201b41138c169a0f33cc08b8cf506e2047c209811b003e0b7425b82990de21b9c35790c3014a005433b839d0fda137c26483d90bc233c64588cf09a0b005468245ad880e16b2682c13d036933ee67d85190a36341a67dcd050a3e345a67cc4070816159267ac2dd002a0e5a679c01505ba0dbc1cb4cb98486434c1224c8986e205ba0f9c36f03e64b9a149c2dd016e0a4a60fc009021d305e25b811b21d20a525f2c1a703ad098e20484190a6d039e6798263028a039a5dbc7e712512c46206905c92c715348fc492191ce40fa1eac6ff0e021fb214fc29f1622377214fc73b0e723f72101c3d51741005608b817505ba09cc60f80150dfe1b9c49484e309c20a64498838d116a1f9c3ee8539016e080c14f8921050a0484605841324fd24864b18b911696254c2f78921171d258e4b1896516aa24842fa8bb692c7181c2f6894312422d4a14fc29f12c62544303894097732ee45f28b530bd62d525f2c60523812ee65ab8bbf0bde2ee2087c371021d2f165e285f10c122d4a5e2cb4b0be62e3a00ac0150de20b7422e4ba188f21cbc36441cb8752070631c85c2814b1c041b992e6802b029412f8c1f17422abc51280a504be307c5d0801516020fbc2cc81ee814b2f940528ba1002a307c0d682dd04ce07040e681cb003a303c5a08c8903be0ad40fb8cf5124a0a6486186cb0d5e33e465c8b9f23d2160c3cc88e1178a061c60b4cf9a18a137c1f780090fda17643c18172997300545d080a5183e2f9413381cd05ba2d040e081cb003a303c64481f719ea249465c829899eb26f43028af69973307c3658015174202945f28267039a32e40e081cb003a303c5a08c89056a077c0d691e90f3223840bc8bc491c30b5410088e10e1132e65d7860516a1322660f82dd00ca322414c86af07de1772644c0b725e624945fec3ab0bb92f960528ba104a209645c08be50c0a17cc6444be597fa17ac5fd4b8186de1c0c0fa92e6821f302c0b540a585ba0054052810f190a1bc422ec0ff053110fe5c98b570bea2ee21dec63b077a117421f410f9742005460f81c1039a097c00e8afb1762303c5c08015022e32e48618d2d062e3ad2052cba1002a307c49880bd014a1bc457d8043190a070412f8151181e137c0328d150062043c0c38be4802b00545d0c20b183d18762298677083a43ac30e48b1916234bc67d85f719f100562ce8175129a00525cfc0bd02ad2e060328924967f16745d08b9e802b005467a83f7183e08741f080090033013473c4015983e005400c80471b35005667a84df183e16740eb81a721d233d400a8117167e43148f482b906e60dbc7ba8b81017a30360ab92ef02a12e062ce8aaf010643a497981d702ea09cc08d8b81181a4b6c6924b8187c2171c266868b1702158c5e6813d16552e062b18547165601347f18f6317023c6a692cc0d20f637cc2838537087a19ec21a869a981b0a146064b8185e22e0259fc59d02ea09cc45a87030d562d0449887e10a722cfc6064cf58b3a307c607825f155e2892679c14304c530860d38b00983b2d2c2ff8b92983330648b7429385321ac404f40158b3a307c0ba8015004e103c20f80a5183a075c10e825f16820a4c861853d053d0a4e38180a50842107c2078417183e05d416e827305260a7c29b853d0fc647a43b682b50d7a38742ed4c1d92ce17fc4a04c199832179c30085fd1841306660c85f10bea307260ccc190c12349a678ccf119e634943018d2699e717c42f68d2899e333d467885eb19e534be2fc85fd1a5d307e07f82949837473c6428bf90c12316a606cb6f0bca2daa5c1cbb90bd22d5a5c0cb7f17021e945c14c0b9c76046a490c1f11241)))) (q (q (ReplayFast.packedGroup 6 0x15a21f2c719041246fc0ba43dd8dce1bfc1e88015066e0b741398929071603fc14d808f0ad10f4600a833b0672137c1e8833702d50f461e883e1013201a44a68009009a39ea1eccc2b1702322a1e8c4df013207ac00a8339066e0cec0b541eb87ee3e5a041c39f06e20dbc0418e5c82d72d940f5816b18f907ae28f851b18cd05ae28c8c6c822f107c20c803081cb0dc40f5816a813f01441b7808a8133005419b809909aa0cec19c85ad00d20c9c16e80e5002e007c01580b709c2132426f85830b0215d41ec811705f6047c04f86b10d860a6c58081d70d4612da17dc37118e207ae004839e822f1424282809e81cb0264264801506760ce404c84d507a2045c0f5840901c907ae00a833b0132135419c811707a214f420c80e58dfe1adc35582bd0e060b7407f84df05360f740728512822f005404c811706e60b743eb839f07ca09cc473833705ba03fc26f81ea822f005404c84d523c601a416e81170dce0a4417d43e5802a0a4416e8069013213548f186e705f7137c2c18581066e09cc17d83890012239c60d42fb873e1a8c15a8211181d045e00a833b0672026426a8b11066e0c9c16e827305f6045c07f829a87a3103c1e841178d7a0ebc36180431bca045c07283d1883e14f217dc5071741026600a8339067614e43188337008602640d5c20517c9026600a8339067614e431880c3066e122426c8099083e1064284809f01ca15a204cc01506720cec29c80c309b2122424884c3014a18c40348337064e09cc29d8407081e102421a855f0356048408f802b06e205cc5808099207a367a0d5c015066e027c2b481178812103c072c04300c64402067c28f03562492034c27305ba005419d8339066e033c05292392462192403487eb09aa370c072811706e244dc07f84df05a61aac13081eb8ad20a6a072c01506760cdc324869705ba005419d83370c9201a4169837124620dbc0448339064e48e408f84e1019e2b94344843708c2193c30686190b2e48b4072828f0b024cdc70f8e571cba382472f83e50746109c95040e585ba0844289406981fe0b7400a80cf06760cdc05282fb06e248c41b7838907a2185c6e2867b01ca01b403483ef0b3217740eb86af0535039600a833b066e19245db83270672033c91c811f03d6038421080430ad2018c0de803101ca027c23984e48ad3010c22ecaaf00e5108616e821107790f4600a833b066e48c416e80cf063a0bec1c4838b0d42192218ec43706950bee19c80a506760cdc91c92310c920c9c97389a705f605cc0048051073e4144343824485f71c1408f82fb063a151c6d8431d8e0a2f340948d7c85f71c141308bcd0dfe1c0c6be81290cc9045e2b48588819f005419b8117184209cc16e801506760cdc91881170c920c741938339176e033c15a86311b860bec00b80c1181601a41ded295087d0c7615e927e85f7033c15a82bd05ba09cc815807301fe0ad416e82bd04e640ac08b8009002a0cdc19c86311b860cec3248bb704b21a2c1c980cf247248c4193829b09be0fbc26686ad0d5e17643c881f90cca157c015817302364a5208bc0cf002a0cdc08b8631034e010c0eb4117802a0cec19b864905ba0ad408b8687073d07ae20784210c9d045e00a83370676192416e82b5022e1a4c1cf4117802a0cdc19c8dc3056a0b7415e827320560cec3248bb705a6033c91883270d4207ac81f8d8718322e04828810f18164a5408b41eb802a0cec19b86490672370c16e8bb7019e01a45f280ff07de0a6c35785d91f2e04fc33240e18812106c32740cf80ce033c1028630819f005419d83370c92098491882b503d60ce416e82d303da370c07080cf040a01b41e283db073e1a1c7c381931f4a3cc42d78d12819f01b407082b503da07ac1e2801506760cdc91883db0c922edc19c8dc304c20bec3498f85019e2e4c5c785e517190c5e5d38ba30bfa2e2a17dc2dd073d038600a833706720b7419d8649056a098416981ed00da2edc1e282fb01c10b4e3f5839e81c3038416942fb83d607b400a833b066e48c403683db0c922edc1028261056a0b741cf87eb0d2633ec7c285af14f20bec676851f19c10bee28d85191a16179468442d397662e5c28b8ba281c303841698517174e17945d242d3973617945cc40e1977617945e0401585ba005407082b5072d0a4e081903484130d8c17d42038a920dac92e4175862e0c7208bc2090e422d3c29c896112822d445ac8b4d0bee145c5aa87d5099a2d0c2b18e9a81c30b7422e80e105a60a4c6828cf506e233cc052801502ea0b7449887ed07a2101c2078409081a045c56c808b0cca080c33b92d50a722d3c67c896112822d645a68b430a2e3a6a101c2dd0bb6171c35789250531045e16e8175022e029467a82b91a0a038414982d3126200543f683d1081e1024205840d04060ef40328720877b0b740ba8117014a33d415c8d0501c20a4c1698931002a1fb41e8840f0812102c206820319e61bc49118aab16c6137c29c83bd0c39080e13983e1041210743788ad9217e164c10147ed85ba0844033806300da07240de87ed12a217f44b48967006125464af801d00611fb64a8895300610f4649880e105a6341467a837119e600540ba87ed25aa14e41e88209169e1c84032808312c225040c38b3c928317fc5d98941172d25865cd8bc11283145c72e46658cca) (ReplayFast.packedGroup 6 0xc9c19d8273073e02dc605801f2672033e09c8e10816f4a5429c84d902f232b2052c2dd002a0d8c00981d10b5a018c19c832704e602dc26184d9018201cc6c3810f00aa02942b185471cbe0e246b08cac816f0b7400a85ad01320ce4067801506c606b42d68063013202da060c00908e60e7a05bc33706720cec5b780b716ce0f4419c833b16ee2d2406083c487a32d1c5b881e1078b1ec4470436380260b7407f909686c3020c4ff869d0d46113433d42fb8e5e238a031c0130a26018a0f3c44b08cd05e609481391ad903961d484090c9a172a067cb8101062ee2060c33b06722ddc0ef81e3014a2dd45bc87030f360f1497340b793d21b345ce4063802a0ce419b8063013202dc26f8b62816f2dbc3048b4681070dbc12c839e80c7005419b833b00c62ffc00a833b066e026464a84df083d018e04c8015066e02dc0418063099231ca031c099002a0cdc16e8063064e30fc38c80e5192e1be4138851f00260c2c0608179019e40d20bcc46f0dae1bc4430886310ce220c47a84830b161d1c1d886230b8503960f380c182f22f52041c015066e0c9c0418bf10c12137c61c4083816e1b5c28f808300c6005419b832706160b7438c80c101ca30043cd83d1230623ac3b788f7084103960f381791785030638c82710dee1b5c28f8015066e0c2c16a80c106c60824430886311ea05d43cd860901ca029426481df102a035426f8c5681cb005419b84df18c5030638c86d70a3e018c26a8015066e0cec18582dd05f60d8406080e486c3218c47a81750f36137c3048c6285f7018c00a833705ba079c30484df179103961858c9317ae0dc41cf8259185a0d844f680cf82060392060c7190f3603048c140b789aa026400a8337064e0cec1858bf718d630ec16a871905f631bc3cd80cf0b2e02dc43042fb89aa00541938337187609c404c8c6b0dee018c18582dd014a13240f381df18ca2f2c1b1820901aa1fea067c4d5002a0c9c19b8c3b013231ac366833b02ea030647880b791ba13aa041c4d50132005419b80b705ba00541858327066e026426a8063019e030436b808303ce0bec3d7860507a32fc41f28bc285f71b5c04c8015066e0c9c1858c3f0e322f54104886311ea05d4342874683cf156417d40838dae026400a8337064e0c2c0418c3f192e1e741b291cb0cb219541ec40838f5e020c475876f11ee18146008bf10e2a10841048bc2819f026400a833706762ffc3028c948183147c05b40638b5a0f4425b80630a3e141c00a84d501320cdc05bcbf70c0a31aa031c01507161354009833b08ba2adc55c83dd182a492406080b703ce4b9c35b8063019d0f7600a830b067613543cc84b708ba0c9c65a87d71a1a0f7446c809909d6342a22ec507002a0264193833b08ba32ec2d68605180d16b6009851381fe492222ec7d708ba005419d83371931117628384b707a21f5c3f5801507161e6418583650e36117446c85130efa23ec42f8597826a40d2289c099002a0cec32c86550a26267464f8b811a65144e00a833706760b74646827317024034601445d8ede23dc22e4507896e0f443f5801509aa0cdc19d8c690a3e3242275c2d509be1c2436886cd0c12338a25bc7eb002a0cdc19c8b6d04e60b7400a8339066e02641c587eb16de18145a3900d09be180c762445d802a0cec18583650e36082481a904f0efa040c2a08c8917b22fac5c0865517d10f7638d876f11ee082481a904f07ba2f7a210d035209e0f76081854119110f463eb87eb002a1e6426a809900260cdc19c832706760c2c07f924909be160c1e8929502060f745fb8bff17e2108460043dd87ba31ac3028c6887bb4a5408183dd187a32446498421810646fc81a43dda52a040c210808307ba181461f4421992a107e3048c6081071b5c04143dd91d61dbc3029035192d0f465b78b6d0c0a2d1a04cc0ff01310c5e1b987928133004c271801505ba026484b40c386e61f441cf409983a2492437f8273195a0e2c49440138026136c0098631002a0cdc04c80430416136422e4099802a0cdc00986310356030c3798099062e4b9c35c84a115ca36a218bc015066e004c31881ab014a0f7419c80c306e20e2c26184d509b201741e8813b0ae60c5a1eec015066e004c3188099035636b497384731cb906ae02181aa87a3158c767813f0a8d0f161c4805c877b1fac351408382ea460c38a8c4280d304fc09c8ee08027004c21083dd07a202640348015066e0ce4193833b05ba09cc07f83bd002e019c1e283890012020a1e2c3c508e60b4c60743bd85ba01a400a833706720cec139841f078a0144039847305a60ef2239c37106de4b821e2c3c5027e398402e873716e1107e19b82730712107c14d86ab11ce32b21e2c38b0fd6303c1ded00d19e1004e1e8809900d20054139801301820a3c1e283bd1f0e3974028903d206211b21dec38900123574490401387a210841ee8099002a0cdc19c832705ba09cc239829b0d56004c1c488e70012361c041cc0b0779004e7cb80831cba004c2754473883e15a403180839f2e161c0414421802a0ce419b842118ee064c5b44421802a0ce419b833b02d60f741e8832706160b74139842118b22d8c61c8c5518c2317c38c86db0f621d0c47888eb11ba1dbc4ce82090bca2fd45e48c5d06e24032210c01506720cdc1ee85fd16de064c63d441f8416)) (q (ReplayFast.packedGroup 6 0x404432449538dc624724a8c6e50609250637e82a3113612b2498c2c924e9158609c8560924b1bec0f2801e922b0b6419b839892031c0c0fa82c091d719c40fa867691c310ec1e0482d8b3217741d78030852b15cc78a403f9fba16ac7a0400191960004346867d07ee00fc8e78051244a1e5c4869031006610c4034807f1016159c02e8f5920ee41ba01fc00107420fdc72b92250cd62e1417482251779000601f8e57007e398433e869d0b0e00fc1d081fb0002473c9168faf044a07b463b82110202205c598818317a100fe91281e9140d00064708611209222e4416803f1c66000471e403f807e0a52470ce4700023942454c0451641228621a911c8e431d0c3904897882647f2445c1e90a0d220e110864882cf08840b3487d9a32346c3d98cc690cf10d405b43d78e0a1c0c1eb48639a42348c3d98ccc90bf1a2c8b6481785560a9c0b947fb8152432a3f6c7b10a2e20da3a3c2e705d213b23a1c74318a21e6c62747438f4e1e8464a47219932314c3d98c968e2f359406446dba14636da363c397147a28d2362c4090822442235ec61d0c991aee00d802300e51ade30e822101c11ac611089148d4f1d2c3ab88e28ccb137452d46318bfe29da30ec7530eca238a2edc6890c99175e3768298852b16bc8ac40bd817a0a522c7c6d50e2e163c354425384a641422e2c42d0e6e4b7c51045b98fa21e422d6c7190411123e19e839a808f025c023814f051e123c066459791da09121edc8ed02dd018603085d707b5162e02b8d488ac7015c1f78a248a9b46c404245478a360c7e18f80a907b914e63f491e881f31b444b180f90e110c1617289ae822b1cb408a8304823f0e6c922836d023d147e368846f1151144e1bd90ae8a0f0dec95e44eb8db20c6c14144c988de029c24344b78a5e1622253c54d06d6258c92e845d91362402210c6e724850c06088830085371b9c16f829a81d703ac8e840db81b6004a20fc0bd06721b9c89e441d84b646da07ac0d301e90f96069846f014e12ac40b80f4866b0cd489f43dd8dae432c4278801112623d424286a70e850f6622490c90c990d8e32987990d061de48648d011a6217c42fa8d37136e309a192c647043a172217fc615088a222a0b5c2ff07ee0c94329811b0d761b14359816b06c6172415283d9135e33c21ecc11b24090c96192811b05fe0f461fb932c85ff0bfc06043c588f6150a192c0c100120c946af436382d60304440820b0086129a192c2b301820024157817302d6046c13a82791aaa352c6b3846307ee48146ad930f203635a42b781231ac61cdc9448d4082d703040b5804905ff00246aa416b80123554004811b086619cc1f98467261e11ac220844b0ad6118c902816b1ad234f444b8d671abe05e46a041d189ae13443fb41798ef208d20b5c2af056609d413c804902e6048c0a940c19b4a03042278d448183030408d9108818303046bf840925323512060c0c102d60c946d2416b9b4a05e406081ad1a8a113c0e883f705fd03066d2811b089a05ac21b80c108cd0bfe08d86c50d660ac415282110b920d8c60740c18c2e10dc22681ad02361b1435982b1054a03041f682110bba0bfc323416b82d606b411243699a1e35ec66f43638d660a946e589ae85ff046c35982a5168219c43e389ae82d705ac6d985ab035a1acc36285c5054a0ac4108811b1b4a0bfc2ee83ed19062fe43038c5a85ff1acc15281ad05620844362816b0b8a046c6d985ab07ee0da4641416b835a046c36286b31b4a10dc0b5922d02f217246ce864b0b5e185c1b18c8082f320e46a2416b9b4a10dc08d86c505621aec2ee844d1cd5046e1e2800907a20f1408d86c50d821acc15782a51aaa1a5c34c86bb0f2226bc916816b10fa1714572817905fe33fc6408c87190a196c3d38c2904b231220bccded1baa232a0b5cd55078a1a5c6b183c51aaa046c35d922d0d661a5c1e886c502d61714572817885ff37bc0008de282d70f1412e825f1aaa046c35d82a50d661a644d786970d8206b4021821b02d60bfc3b683f31ad20f6439c83851982336c2f88cd287b31b0436385b887a3046c1e280091acd0f1608d8da5055e3514158824524490d8e6da85d51b4107466da8d9d1b6600046d041799a9600046a7416b80864afa08dc11b02d61a446d9816b0d2235140b5869102f248943358d7f245a20e40288043130a4cdc3cb83f7121a36746d08daf1b5622846b74179854a1acc0b5868d135e1a4408d867d0d8a06b42e28ae5086208940d68cff1b1e184415282b1035a08443158c8517f222e482d8d9d0c122afa0b5c11b025f02646aa411b8d161a246d2410f94d629dc067c5e514dd02de1fb9194814b17c457d4099918220e46e840638aba0dfc07487930d7e12ea00fc36701a2214a00ac6750f21004e00a83390676018c00980a5066e0e4c26c853902d607aa009c01306c6007c0e881c900e501960328b571726181c5df406580ca2d2c3018b5480cb18243028b90803f0b7400a8363051e004c0e881c9014a0e2c031809906720c9c19d8273003e0194028902b18161c0c05b841c81830fcc2e440a5814a0b7400a8363051e16b40318013066e0ce4193833b0182043c1b883730712033c00f811b252a14e42618563179a3c1c0978ece819f074403983f7019d043e16e80c1002a0ce41b180a5051e004c0e885ad00c6) (q (ReplayFast.packedGroup 6 0x2c4c3d98a729687008c208825120a12d0659d8ae715d61ebc5714b3d92da25943d7896896772cec58b87bb163d2cee3da87b116252cc65438a990f6a2a42590ca230f5a28ea588c9fb13de1e8c4f94abf957e1eac3de8b2295b32b643d587b7164d2b6658d87a1162d2afe53f87a314ed29465288a7b0f5e29da528c7bd0f6e2c7a4d9c7bd15cd24964f8871d24311b161d589250d8a01740048a508d8b26cc1fb86c507c627722edc41b081218742ed4ab785e2041a0bac2e102e904c6098818390d6060c8594a9d8036008c0384a5187523a0a4f4c3af075229444e085fb0c0a2bcc4f48b0894a30ebc1d485eb0bde178c4e489e9137928862f585ef1391284633e841b082219d4584824f140f18144e049e98dc6153a362c05d0d8a26cc1d4825d04a627a474149ed89be24ba362c6c5136527a66ca801b00462972492c9251d1d17860f685e084a7008c2088252936701740048e98933b1bcc14e497d94320c5451f49638046006c528493d95ee26f43028afa9263276c18689d48d7b106c204821f0d792496004805c923b185470149098dd2170a30fc45900f6143430f481b81a60b5c40d870891eb0aac4be48f38286414a42bc07d0a12215a062c535018a14ea13cc3ef221d027613c809d2431223e154829920e5200e09c8802906f20dc2ec488b884e46ba42cc13d1c5d20de22687f991d642fc33847e9884e46846fa450b8a16486238bc6ff09c91b6e26584788d4b0ad42ee89a88b471b6c21d83c28b1f032c38b92408a9f172410e85c28a73096c03b451d85ce222a273c71d0dc21f1c3b642a18a8a23dc836925d05423092267c371072d12a60538930890f0b8413089fe883f1e6c38a918287bb0cec3f082d904b24b6219cc7230ee50c7e37185c2860328443d98a0e85bb4a8c01580fc84fb0834021807720520b740e941df8a1e116449e419587d2177204fc371013d03d623780f5111e121a08ac189022a0c120bac36f13d904560ca87e70fd2258c08a8ca9066e318a08ac11516760b240ba41958616045413e87dd1a06065465483151966318c1b6851b00ed065613e87e71a020c2c9208c63039a071428e8cf682fb0ce44ec411589c233bc08a8ca9083e004c5ca80dd02fa2f7208ac4e119de04540ef8c13058e06543ee81751a061b643cc82c7099e136c6738ce508de145c24283dd063e223418a8b9520da32cc1198300832b12a40ef8c13058e04542708cef05ca136c1cd84cf19ca0c2c67386df2196213c449819523de2e5428b83411a0512a60ef8c13058e1384677836f06e20db464e8bdd1966078426d84cf140e339467382330dfa4b220efc1df04fb062418241df831212ac08a84e10fba340c25489630fba340c36c879909c233bc26784db19ce33942378517090a224c479883703be32ca08ac4db031204540e7c7dd0609045667280a9172a13846818115058e09f46098189039e12ae3f389b6822b33940548b95031213842558cf7123a045413f81cf92c60cf463141158312247468084e119de1ed467285170dbe0454141880111ea20dc659832b12c504560c4891d1a02339417286ff06160c542548c631966304c13a836d022a0e6c29c8cef08d6145c0e784e70c4617bc7fe8cfc89cf073c7a6915b1ea1073e0e78cac8957339436f8189060a1e643f387e902ea340467786250a2e12ac27384a90a3b17ec60944e78d4a470c14144ab84fe258a254c30b062a318c659825b06da28f21bbc8590a9d077e1948c6283131b9c65486e519ca1b84681870b0e1a06241bb8cc303be0c2c18a8cb306da0e6a1bbc6e71952062459d82c90dca3394053826f0dc633dc3708d0303020c6c8be8847109e200483688930956131c67785170f720f720c4c4e119de0ddc5ee84a90312330a254c6e519ca1b9c654837717ba1b84681870b09c233bc28b84cf19ce1b2c50384a901522e54119889b0dfa09bc4f48c9d06ce139c1518c6303c2107460944e7858e304c20e8c6286ef1c2c38686e319ee1b9c65486e519ca1b2c35980dd06ee139c6618371218a0e7c185851d058e304c806826119fa178c680451d8ff6318c2478b9489cf1b946728377099e339c23786fd0dc2340c38584e119de145c3738ca904de1b8c67b86cb058a0c6c4ce84eb0ff6262c6318b95066232cc38c85a312110dde2678ce708de1b8468184e119de145c3738ca90d96213c400889311ea06542418b9509ce1c2c3738ca90dc2340c1b88377198632cc4ce883689cf1c3438586e319ee1b9c65486e11a06139c661831b133a16a435244e7891e318a0efc9e9193a1b9c654826f0dc633dc68186d705ca2cec05382c92196211c427880120da224c0ef8bdd06e212ac2638cef0a2e0f743da8d011366318a255cb3b0dae11ec54e8ce709ce1bf423780d311a212ac8f7856b0b1e110c279854f0a3a21620efd06d0dce32a4164826f0d5e24940c18cfd19de131c67386fd0ff2007c1e481df0bb9281e06880d51676133c67349e986de0b9418286af0dc627a460989ed84aa0e7a4f4ccf70bf617a4680918f19f9267617584e10b3633bc3dc8d0286030c045ee433582220ddc19a4725868a1c924b3d07f035a084228dc2e104b60e5a0bac7990fd21f746778d0318c61b64185833d06522e54659851b02ea23c442592750ff6028c59d84db19c9258e23580ac92c3) (ReplayFast.packedGroup 6 0xaa4334870303f6046c362801b0c122e2c49289af09be42124d7cc7910c62c9c3dc8a7e924b0ad4516470d83f61b1400d802316122e4c586418981ea0c9400a81810d8a06245848b4f161a27043cd82e113fe2c3a0c4c3af075606242ec45b9875e0eac579817b137906261d783ab02f619a44e489cd0f36274207ac32503021b141d783ab01ea17640bd85dd0cd2260415482b50b3626bc0c4839f0b711a2600d802d019a0ea4401895e8b7329ec4d58a6b14fe18043cf8a5b09ba299a0c4c929003600bc0ec86c5075216e40c48aff1e5a06bc51b41898d8a1ee43d08aef1606137430081888b7327343d089d081eb0c9400a80f50c7e27aa07ac929002a28ac3628b0d0db216e4587879f15be138426984c712562ab407a8ac88b730054586832503020ea43868a6f060a0dcc35685b90d123e12386c92914561b141d4801b005a1ee456f84e109a624ac0658aad0bb7029c7644325802a0604362841b075e0ea420883ab17060c943418d9d1f1a176c5a482a905ca1c342ee88e30ce229bc38e87b71619176e1d481810d8a0c946ce8b83002a0ebc1d585db14a22afc30e89c7140e05ec59f892514d5281e58485f715e5176e0c083a90d8a0c943418f8d0d4a00541d783ab0bb60aa417085dd140e2c22352c41b075e10441d586a48bb706041cf4325802a06041d783ab160a05ec2ee82a9056a2d2459f8925073e29ca00acb9b16aa2edc5d986c517362e0c5aa8bb710be173c0c0841b0752104400a85eb1b3a0c947c28a7715f626a433a82e1073207a42ed81c7042100565cd8b55176e217c2e7818115ee2c4c53982e114421b1420d8409075210443268b17038e1e6c90f821116360ad40f480149707106c20891bd1705288632189ee90bf288442f8b12976f2d245db82e514e617bc4d54b5597361b145dc86ff125228445a48bb70e1a2d545dd8bbd0bde1edc4de864313992ef65dd8af7138a190c2fa8b1715221ee426e8ae29777178c2f489c497732e6c4928bb38bca178c5894925870606043628bb312492ede1748b48924b0ea41d68b1314a22bec55f86431b3a367c4924bb387061b141d483ad0e0e1ef43df87a714a22bdc5718b1b0c861c0438e89f124320abc6e8857b0f252eb6380871d11c52ea653b85e514d513ae16284ea93a730d44e983d2974f2bfc2f38a98974727cc2f289e693d3106c208848705c2020c33d40a593d2029454549e98bce27a25cdc18117361a241924ba19502179c5544b9f944e2aa44938ac501eb0b2407a4b9d814e3ada07ac0a701e92d5e5ab89dc97370ea47c24b8b952a2a643cd8a9e94030c04500432587520eac7c685d51f05060619281810d2e2d645c54b9996a227325cbc3a907563eb42ea8fb2971706045c586390c7a0eac1d783250bb22e5c362901104c22d3a5cbcb0d0d8a006c01189c1171e2c245c9c6090f622a3456f8b9189be01ba5c7c3af075200bc00d86510dc617225c5c18107560ebc19285d90d8a2e2c5798b8f04be097431f8a6f13822d3c58686010f722a3426e8ade971f0eac1d783250bb227ac5c5c1810d2e0c945ac4b778036008c2f385e50bd226b44e48b6f89c601ba4f4c5e515290606192816b07560ebc2ec841b08120604325864716de27a457b85e50bd22c4c57089c493d3178c4f485eb15c22bea5b7c41b08120c940b581810c96191c1d783ab0bb22c1457989e90bee2b84584418188361024362832516de19345c18181138e2dda5c1c3ab075e17641d48dcd1bc217543418b0496ef1b141928b6f13e22ddc5c0c02f003624a45bcd01103a52dde362832516de2c425bac5eb16452dbe1d583af0bb20ea42a786430dc6294412d8b6793d22d965898b0510bf17cc4e2432590be104420d868b237a10241d783a9075624a45088b4905520ba438685dd11c62d54338871d06492d5620483af07520eb491b85c921f12d2620d84090b3626bc371864694230a9435989ae90bf104420d868b10be173c33a8a110bde17ac4e4824f13e52846208868b10be173c20d8675162617cc4e2824f13dd217e208841b0d1646f40c086c5075e0eac42f8b0502f6177459f82b116a9217e0c0816b0822106c34591bd0d8a0ebc1d5885f02f6177459f82a9056a23ac5b28b4915f5217e208841b0d1646f420486711422217c4e390d496cb1b143d78605137a271c4e64b5585520ad44758af71693271c1cd8a50938f106c20483af0052104458a871d21050606362841b075210440c089c71bc21a2c8de49c787520eac6e687010dfe0afc3818419082200b42ea8b09161e1e6c3d38779161a29bc6ec832d0682307c4e34181843e1b1420d8409075e0ea41d58b4902361a5c345861d0bb2193c0c085c90dc62d541308b4f16b30ea41d58b590baa3f225acc3a91fb12d3e5a78b0c96af27cc2f889ea96ab087c20d84091692046c30e864f07520ebc2e486e307561a2c2ec828993e627ac2f989a08303087c5a4811b0c3a1a2c017801b041619440e98289004606045a9c3e114492d464d587b313912d3e58487b314dd06061d583af0bb206045868389963e17cc4e6418187560ebc2ec86c5169e2a541c48a770f721e845738b2323b2137c4cb818112652d3e36287b3071229bc2f989aa8713046c017802301060e240fc8b4da26e25125a5ca5b152a1ecc54c4b4982d61af2528ca51162e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae42c78b9c8b970ebc1d485ca899300541d783a9063e06b4017801b15fe24a451b81d90dba176c57584d31572138449b8287109e224c26384c915a9176e36283af07561f0458b89b702f609743728b0d0bb6138c5d345db957228dc1d4801b005a24dc06585da8c5b24a40ed45cb8dc6172a29fc9f70a4f0be400a86c50ee21b843b587230692149c36f88bd13ce0d1c1a489d50f560d1c1a4802f00361b8436f81db06160ea416286dd129227bc4eb88c713422cdc7a08f27050610b430888470c5a1dbc45d9035208214fa4a4c3a9119627ba45ec2f9002a1dc41a486e10ed61c744fd46df875e0ea42e145278dc200543b5877106921c7436287ad13f50be614480150d8a253c5aa8beb12d20be43dc87ad12da25c4370871d0ed50be65f5896905f224a44a442f992b62fac4b48b550512253c00a86c5083610241d4801b075a1044016827b058a2fd448380c717ee25b43b886e1061612843b5918712aa29f439189710dbe029c42e894b0f563b8c7708eaf108e10b427b876f0a4e0be4452861111792fde13d8beb12d22d54144894f002a1b141d783a9075a1cc43db87a1053e25944b8834f1196420439b86e51dc2029c4aa4bf597d613844b44beb96aa0a244a780150d8a10641d4801b0046104401687b30f7e1e9c3de896d12b625c44b2918722f202ec46586eb0dda022c08e80cd075210c47108e7b1c1a13dc6c84b558512253c3628419075e0ea41d68023082200b45f58b5512d21efc3d387bd12b625c44b2870122f202ec38e811b011604743aa88e3160e1bb44a58949061a399a5aac289129e2fac00a86c5075e0eb437f8b5512b61f043d6896512e22fc608d875509cd2d56144894f17d61b8437f83af0752006c1d6802d0a5a13840648955120e16046e8875511c61084391894916aa252a5f5c6c50832102429d896d0a7a1ecc269896897d32c4c58d879b162d2f963d28b1297bf1ed44ad4bd99ae21d525eac33b208d2f1600d802300dd2eee12d8bc49687106c20889d386de33424e3c62513cd254e0a4814b073649141b692328d4b27cc3d789ee8b5b097c1ce439992da25a43d8895a860f1ec44f14289802a0c1c1cc82890b5a097c1308bc913e626842ff89e68b5b005418386a302360ea400d8d9f009e395a183c30713de005436283a90046363434286831fca241473f45618ab22562183c39905120c2c00a86c508320ebc1d4801b005a0cdc19e8329067e048459e85610142031c06682e320c60c1c6c6825b12790c1e3628b41145e2c5c5898a4f15ee1e6c16583071636211c1b9876f073e16b45a190b1132515861d485608d13006c01680c709aa03321ccc289002a1b1420c84090752006c0168929060a0b942cd86e50d4a0cf4194853d0242033440183990ca22f344b2439985ca166c14486a5067a0ea418286e50812106429e802d0652048400d8929019a200c4b686e30d1200541d7802f0756097c1cc869d03b205ec4f446518812104432846a592520c14371802f0036076c172859b002a1b1420483a9082227dc4f3839913de2f34328d2ff09ba119a1ccc3050dca0b942cd80150d8a106420483a90036008c4658737007e14d427084dd00e10a2600a86c5075200bc00d86a51196274c1cc825f13420a2449482e512a6166c3288b3713ee1ce479b42898d4a0e6412f801513a627cc14489c713f60f761d783ab07b9271e00a86a513a60e6412f83a913421b141d7879b13ee17fc48489e68733005435289d30036008c1cc8ac725b10e661d783ab138e177435280150d3a274c20d801b0046104433d8373158e0e624e9c3af075605ec4e982610d391a9600a86c508120ebc1d4841107560e745dd8bcd25fe119c352817b04b613744f985eb13d51a96362801507522eec00d80230d0a1a0c7f286a5178b47a40374bbb873a27bc128825b075e0eac5dd8b05178a17625e8c6e912792eee5dd885f15ee1b8c1824bc588360ebc20883ab0d4a19d45e2839a979b1a147eb4bcb939a2a643008afe927b2cfc49e4bc9875e0ea4017801b0742170c14881d296cb0ebc1d582a905c217745b24bc5855217725e1cbc3178a2bbc3cd8aea978b1e943d88b2697872c7c591879f15cd2f061718074977f1bac2504bbd956a2ac43d18abc8cd70ebc1d5866b1a212ee60828f0c976f29ec36283ab14a229cc4c087b514de299c1e584c714c52ece5cd8b270f5a2baa5cdc7b90f422bba5c9c37921552e0e3dc87bf163d06060c08b1f0f7e2baa5aac30d1693029c7694a2d89a22ac2386cb230f422c7a35bc6c503021ecc3d091d916450f4e1c28f78864b27141708a7283131ec453341818f661ee457340f58e5e486435b401583020ebc1d58015064a03d40c4863f13e61c341e985ff0bfa2886546817b13590f4e19281890c7e00540c083af07561c342ff83d313d60f7633485d887a718e431f811b0d8a26bc3d387a5124a28844e08adf07ba11841e986a087bb0b84017801b07ba076c5c24a21875e0eac38185dd0c3a271e1549058935f0ebc1d58b0f02f62742492c3af075629bc0bd89aa8e1b18e408d86c5075e0eac57987030bb21774334861d05520ad458183990f4e29aa0c4c32507560ebc0c0801501ea062438685d90cd2177436289af163e2c8c3d0892514ed26be1d583af0302005419280f503121c342ec85dd056a) (ReplayFast.packedGroup 6 0xebc1d6811b0eaa233c3df8a33129606bc2cf852713e5252e1d483851e6d233e57388cf0bfe26e2467c3af075605ec44ac5e515bd16962d28aef0f4e2b9a2d2c7bf0f5a2c8a2cfc9b90f7e2722273c001007e0be400a86c50b3e14c437085a50d82139c4db888d93721eb44e8473385f200fc29880010d8a2b84399480196361eb45714733938a1f044dc46c18dfe00fc1d783ad0c5b28443aa45a58b3e1b8417c803f0a62033c2ce8001002a1b141d485a50d8236043b68349166d169637086ff075e0ea41d6875511c6139c3918b21035e3cdc1868a490f5a295a2cfc0cf0b3a167c2d28bcb0c5a00fa2d2c03f0832102426b84dd0a69167e0678001007e0be400a86c5083210242d2859f0e662e6c29a85e90c020f7426b8a8c8e6707ec4a5463183f61aea2cfc6d50f721edc1d48a2f15c6131c13781af0a5e2b347a18d8309d62ac42378733108e167c46745a5819e1b5400086c50f721edc01f851505f216945178ae3098e14bc5668ab108de120c44a880122fa138449745a5819e1b5400086c50f7200fc28a82f9002a0ea446587330c5a26944dc826f0a5e131c4d889b50dfa11bc241888d112a233c40085a509d518b620c8409136e1b9429a829789ba08a62708a9c819f000401f82f9002a1b1406783af075214c411492ed05232b6c3df8afa84530ebc1d686ff0b962b6c3e087ad15ee2fc458140cf800200fc17c86c5019e2bfc51387b30f721b6457d8adb0a5e131c2708b9e819f00541d483a0800300541d480cf07420a241d783ab14d60a440008a7b045226ac0bd88c7021d08a61448a6b000229ec1d482910236033c01f82f9075e0eb4114834912ea1d5459b8d8484530a2431883a9019e0a240008a7b05f200fc2988a67052e28640d78f37002a1b843b68723147e08a449842978512005436286ed24821db453b871d016f1e9453f400185220a244ed80b714ee13040678000816f0a2400a83a90522232c4ed86c50e72033c01f82f90812104414b89ab04ba02dc3514297852e0ea479b9241035e286214bc3a913b618b471882531e590a4601f82f9051200543628a73052229ec52882890d8a29cc3da8a67002a0ea420884dd241e2f32148c53114ce1ea43dd8a7f14ee0a7c27340cf85f200bc00d8291052e033c4b683470692076a067c2f9005e0a4400d82971b160a2401f8015083210244ba81db0692086c0678a7713ab26dc35186e5147125d61a189da852f0a241488a6b13b60a5c53b80cf038a13062ff89aa819f29ac1d7802f00360eac0ec817b019d0a5e2608291007e1064204802f003625d429a86e5052e26dc0ec497587521b1414484c114f600544b688cb0e7200fc17c801b005a14bc52f892909c2286448b80cb169125b61448a7b007e1b1453987b514ce005436283a90b022f32260c291007e0be414480150d8a14c453384c114e61ea43dd8a7f09ce29da260c28914d600bc00d84c114ee2b8498c44c185121b143d28a7f07ba033a148c03f002a0ebc1d4829112120a2400a86c5075e0ea4260831f14a1130614480150d8a29ec1d488cb0e72106420483af20c614d42c080ac852300fc17c8289002a106420483af07520a441a4821b038e26ac26085c320c61a8c371853508c229dc3048a5a89830a2400a83a91b1a29ca148c2f9007e05341448015075e0ea4260896d0522170a4b6ca7b0d8a00bc00d834d03a6404453b879b172629fa260c3af0752477a01fc2f909820a2401f8a7b002a1dc414fc34913b500fe14480150d8a0ea414f83a114d600fc39b88cb14e6178c2fd89248c5b06bc4ed834314310a7e14f86c5002a1cc41448a5114ee1ec4533879b14fe0f7453785f30be22e6452d820b08c21a8a14fc3a9002a0ebc18f86c5002a0ea4316829f12520a24017801b14d6362c0ed81fb04ba249435185e707ee296a316c6c5002a0ea414f8929051229cc00a83a9005e006c6c6821b1702076a260c2f9002a1b141d484c1053e18b41a1897512da086c83b49758c5a0ea436280150e620a2452888cb0e6e41dc1298e7a92db0ea4362801513ae25d43dc87b7075e0eac2e5896d15c62bdc51784c7159a06bc4e284dd152205ec4ea49d79e861cdc7a049d587962c124bac3a907563f3c39b8fca92db00542e586c50f720ea44658737000200fc56d894b8036008c8494001802a0ea412e80010d4518b636287b7002a0ea4316894b0b9627bc46587371e8216ac4f3462d87521b1400a829f005e006c3168bc91b1518b6017801b12964044316494b8d8a22ee3d989f289830be426088bb002a1dc41a486c513e61efc3d389e313f602ec0c289749177130445d494995fe17945a748bd802a0ebc1d4802f0036075c58c81d2917727dc362828914a2176c58f87a7164e2e0c575825d07521b7c72b45db8d8a2c7c3d38b2717062bac1448a510bb624dc36f818513360dfc40cc0dd0ab205ca36fc02308220214828866d23b1176e0778bc48a7f29441a180bd178a0d0c293c25d0455130617c85270a7e13242608343248113062648a37098226dc00a85cb15fe0ea400d802d0dca2ae436f89370bb6163c05385ab1dc51b7e1d783ab09c605ec54c85e71619130651b80150b962bfc36e83a9139a06bc7a084c10d8a13842b98aea89830ea41d689370bb6130437284a115aa028406988188bb724dc1d4801b005a)) (q (ReplayFast.packedGroup 6 0x4092801508320ea4016876d0e46048409c8ed302663aba148c03f0dc208040008125002a106c20483a908221dc43b58a7d1005080605b803f0002049400d802d05ee03320d7c1af007e1b840edc16b175906be01f8001024a1064204801b005a02dc0d784db0a7a033424141af8002049401f80b7003600b40638483017b1064204853b09a614f205bc929007d01a60348b170f822baa034c7b70f722b8a01fc001032200fc0168001024a106403481210512005436283af075229dc05b8a5114f6232c1ee87370f622d3c533859f12f60dfc2ac87930d5a170c5d440b7851229dc01f816b175a1ba453585ff0bca249201fc02d0002049420c806902420a2436283a9007e29dc53f879b14f602f40d780b7100506be144803f017a286453b86c514fe1e6c53d81890002049400d802d0a5a033429f40bd8d8a0a2401f8a7714fe1e6c0ed8a7a807f1b141448189157e00b40008125083201a409080150752008c1a2803f0f4e295c58d811b017a06bc273899f0aea1604351869b120a05b20d7c3af07520eb43aa91df0e062c0c2f28b0e817b076c05b8346807f1b141a2828903122afc000806914a62c4c187811b017a08040d7812507520eb401f86eb0d121282100c001024a0ebc1d4801b075a00b4100852d0eaa28cc0668ab5015235ca05ec001024a00541d4801b005a1dc4100852d1466033455a80a91da501a600081250512005436283a9003600b403481890a6e0d14391829123b603341a38ab5146602a418c80bd05f23b4a29bc6c5051201a40c48001024a005400d802d14ee29fc3cd8a7b0e460a448ed8a19019a14fc3b8833313b506262d28ae880d30a2436283af075a42042ed8069030229dc0c48a7a80d300040928015083210241d4801b005a0a4437580cd0a6e01a22edc001024a04745c9459f947e049420c84090752041478c853d02ee135448b411d883200b4090856102390d1638687b30f4e2c9a0edc0150522000414486c5005a049420c81210b3e076c1a289da83b704f41d481da8b3f09cc3768bad005a049420c812107521e9c52b830f03b609cc3768bad068a27ea05bc001024a006c01680cd0dd60a2400a86c50ed61a2438e85a5016e299a29fc6c5051200040b583a90a7e29fc3d28a670a5a297c05482f9027a3b4a29fc71d0e02049420c8409075e0ea41d6802d0eaa238c3758a5f0a6e02a405d8ed3023a0c4c5838a3e868f1b141d783a9075a1efc3d387bd068e1bac250852d0b4a2b8c380871d02362bb21a3c34709070ea40348000868f000409286c5083210241d48537068e120c1c28ed28907049420c83a9005a0c0405d811d160e120c2738a150152290a273c30f1771120e4bb80a913050d1e20c8409024a14dc1d783a9075a00b43b382f906021c0405d90810eaa047408d8d79132604145274301957a02a451d42f9875e0ea41d68d7317b10806000828914ee005410082918dda1c8c197876c8403049420c83a9005a0484529830f035e076e0948f0c835f0d144f9403f824a006c01680cd007d02f600a87710002049400d802d0ed61bb4066803f066627ca01fc3a9024a10640168121100500060d78347017a06b40008289002a1b141d783a9007e170c35686e914a2076c5198b1f0e1a0b1427583dd1b1221345a78301106608045cc81c713e508060f2820083b700541d486c5068e0a2401f83af0b861ba45288001017a1ecc3d389f7164e071c1ee8b990be62d3a01fc1af068e02f4000803f05f20a2436283af005e006c1d581d902f6076c3d989490f7e0ebc1d5817b0a62225414841db835e02f4017801b03b607641a38001007e0be400a86c5090614c41a48ae7119e09741134483875e0eac05e801b035e00bc0ec817b068e2c240ed8001051200543628a51030209743518461014906be1a38001007e0be414480150d8a06bc52884831732139c3d9870d07ba2d3c29385e915f5149e1d783a91631139e36283470512005417c803f000206bc2418b99017a2c7c45e81cd099317fc57f4483802a1b141a382f9007e00040d780bd038a22ec4fb4347817a0054017801b068e4c6418fc3af07520c7a1e9c8010f821eac577434792521b141e9800103f61ccc80880bd035a00fc28a82f9019e13243db87b9068d0f4e24180bd00021b141d48929019e09741e9448389060be405e8015075e0ea4017801b063e362a241c0bd1252033c10d86c1007e005420c840913aa404400086c505f21b0405e8929019e13243dc87b7035a00fc28a8347945e2b8c57b86dd09d614bc263884f15622b34449846f0905033e017801b16f2076a05ec03f05f2033c05e9241029e0a6a05ec0cf000200fc17c8289002a1b1405e87b3035e14fc4fb41af8d8a14c41a384e6817b033c000803f05f2005436281af017a14c4273c6ed20ea16920d7c34313e502f636282890002033c17c80bd178a0ea452883d304ba27ca067c0010512005436280cf09ce167c52881810a4e2c7c519870d13e61b7c1d4885116a206bc718452789ce033c2ce859f05f200fc3628001030214bc37a828914a200541d783ad0f661e9c51b8b27210229541868527069a21442ed452787523cdc0d789cd0a4e27da2cfc4e7000200fc17c86c50a62167c4a5c8cf13662b8a467c7c10f7e2c4a2cfc6c50002139c17c803f0a62169438080cf002a) (ReplayFast.packedGroup 6 0xf745d48b4e83371c0413988e314a229dc1ee8b4f17520ea490f81c90be62e620c0c3dd033504161a38a6b0002136c52f83b309c6296a07ac9e30f6a27ba051cb1b0f6a2bba034c01b00460984037401f80c61b143bb8069178606045f480f50f3629dc1ae86c50f360d1400f839d065227ca00fc6c50f3628cc38a86f908320ebc01683ab14a60d941a2839d06c20cf44b48121003e2724170817b13d2020c1cf8b09141e0dc432d8997020a3c2200fc8f5062a1b6413782c703c6283c0f0801f073e0dc44cb820910c2212c40a81770ff603544998ab509862b4200fc26f054e0b8c49980a324ea211c00f838910a5078e163831504de0dbc335808316120b8c0f18933014649d4423876f10a608241c4c0d3132e2b442ab816e86c31b143cd89f286bb01a403186c501ea1e6c53b877703022fa4362879b06ba0cdc4f9435d873a0d1612f89f286030b641b6832707350be620d841905720db417d42d389a20b2600d8023050f135403840f5850e018c53d86c500d21ddc0c08be917860b4c16480f485a70a1c5868069071103d60318a7b0d8a01a43bb818117d2046c20d8419075a0b84130821106c20e7c1ce82b906da03d2164c2a9056a0b24130839e85930ad4154802f004607e412c82d2850f01a458f86c50eee2f0c1d7801b00460eac0bd89cd0c122e4454c41818f461e7458f40698eee1b140c08069050e134c1a2830106ba28dc00083ab098e13742708ad5153224dc1d982c915fe260417c8b0c8603134c139830086bb1b143ce8069050e134c1a28001075628bc26384dd09c22b34548892f007e0b244c082f916090d1655c879d15610a1e143879d0f3e2b8a143cb170f522baa034c7770d8a1064204801b082200b4143806909c6137426b893709962bac4948ab90a6a2b542af8a370196151405385731de901a61a3828700d22a62143c347023606043bb86c50f3e0a1c56d84d3060213841a38a2709ba134c554892705922a2c2638ac5068a16e417cc3cb07c90a1e38a86c50f3e1be400086d505f2138c26e84d71246132c4948aa515820a1c51142f98d8a1e7c0c0801b00460be41148aa509b61b941adc4ab00e90d1600d802303f601d217cc7150d8a1e7c37c800107660be454343018dfe106c20c801b005a138437388e30e5e0db419390e30192108217cc00107661b542708929098e246450d8a83050f11bc0d7c26f0b5e16848e4828683031ddc03180010d8a29ec17c879d09a629cc52f80bd868e137453583b314b5018e00086c50706018c3bb87a105f20d1456c84dd09a60d1c54c8ab907662bfa031c383017a018c0c081af0d7509c652881e303c22d3c3358a00835f2c7c3628b4b075e0eac0bd819b8be22d3a0c0c063017a1b140c080d189be065c49b40bd80c60eac05e901113020d1c4e68b0d0bde2c5a05ec06315fe000405e8aeb09ba2a641d984d3157102f603180691532138c0cd893680d32bfc00083e107662ae437289b71795018e36287b9035e018c05e8bb300d2362435689b709cd02f603181af0002134c05e80d109ba19ac19884c706fa19b46c491d90f2a1ab438987290a8213844db835b06020d7424189b1155a246c55082711485120e1d989bd15e6249c5628a4d04e30b340f180d3079609c44a0435b935a2a0454589191506290454682cd03c61b5c06986fd08de09c41ac858c81a302f436287b7000200fc24140bd8d8a1edc1d783ad07564044371898109c20d1c56c8ab1138a24bc58284c721021b5c16686fb03c62b3452780d304e20d641888853108e21744948a2e80c706bc362800101a2018c26980bd06b62b6426e834706610d6e36287b70002106c20883ab23b213741ad8981068e19d21adc35b152226b454586690bd22a321adc03f0cd20d6c1d98537937a17d4579435b97422ab205ec0012022137419880bd0d5a26da198ca9f16060ecc55e40638d8a1ee400083af07562ecc502806306b62b0437e8331202224a44db817b15b6288c3728adf04de0b1455281e507662a1c271892301a647fa198c6c500d2139c5d940d1835e1b143dc8331176601a4502898901a2139e29b8adb068f0d1c273453793720f742f48ade81a30d6c36287b900020ebc1d59011125226dc0bd8adb14461b9456f826f058a2a9437d81e507662a1c271892322fa034481244e7a0222e3a241c4dd15210cc60d784dd06610d1e31e831e8663008c00d82cf00e6000480884d306330614180c98d0766260a167c18512fd0a461d783ab144108061989116835f06bc36287b304010a260428246840306144cb41af8d8a0d140c0838314a21ecc1d5837f0d6e15842ac806322ee19b45298ad1169e23145008c9b04e20c440f281af12660b3c069881510c2498c08186df02d906be362838314a206041a2855906fe037436f8172817b0dfc42040b787662b6a01fcaf707662ac200acab1015228ba000c6c5075200541448001024a00fc0d780b704020a4405e82f906322b644658347164e1cdc77084d306010d1e3628291063200043d08347031a24da1a3c03f0d8a06bc148828909c20be218cc001024a00fc1488201017a02dc0d78289002a1b141d48a7f14f628643ce8a7311961cdc77080a30152245c26d8a5e85f32ecc53f8a7b0f3e299a17bc3d314fe1ea45394291852200fc37f83af075a18b401f86e10402))) (q (q (ReplayFast.packedGroup 6 0xeac34785d9151a2dbc5844069875e0eac4e682a315fe17a42fd8b0d162e1764347806885470a8c58f841b08120ebc1d486e305ee153c2e1875117010bde1518b1f058f1b8c1d783a90b910a8e4e682a305ee0b1c1d5868f24560be217bc01f164e273417b83dd05f317cc58642f7939a0b1e3028b16854713244e642a180762a12138c37305f109be2b582f684b31e7c1504229843e48d2104c3a505fd080e21b83fe81eb1eac07a41f9806a4c2a0f2c039076d078e3cf820281870b9406141e1889a39ca0dcc7e30371073e2198cea835f1b840e7419b87e622a2030c45300c106061b99066807f1cc401f417d8a0a48720bbc42f263904de01a92f6822b0fd44bc40f58cfa34e2071c133026d038622384fa816f10b47b440a3885a2b4a034c03f00c629ec00f8b2702d601a407089cd016e2c5c05180e281c300fc4e6806314f6007c593816b00d22c5c20d840908220eac070864d0c8e094433a898101c7181458f40e18046241474a803f00c629ec00f8b2702d601a458b86850d89035635d83e1009902de01f806314f602dc12889f6816f00fc0318a7b003e2c9c0b580690d8a00fc5758b3b0836104433a80cf016e2c5a067c3af075605ea05bc03f0756260457f85fb139901a61b98701005e008c12c82610cd207e400d8023257500fe3628069016e0c1c01f89f3016f0354362803f00d22f0c1b98b410832102400d802d04be46dc48a89ff073a0e6429d82e30652031c041c121252901a604184df016e035400f80cf01c224ec03489fb236e05dc4b840cf816e035400d8023019e020c05b846101aa007c49d899f00d20dc41de801f01c6062c4b840e3803e03541cf82e113a20aa401f8b23083610241d591b70c9e42fc2f98b0e81c302dc06a801b0046033e243806e816f020c01f80d5003e1b1401180b706e6033c3d780e101ea28bc8718b3d09be24bc0bb899323b2156448280e281eb033c04186c50f5e27b406780830d8a007c01f80b7098a1ebc56680e10e0200040b580d506e604541cd86bd06161b3437b83af0752034c07a8847109e41b444984d1156211bc05388d1090a150439a8317035e1ab42e18af6822b033c362803f0f5e2d9406a40f5895228b2070c6c50f5e035400f803f016e0dcc5b2839e819f0354362801f007e02dc1b980cf073e0aa417083af0756217c2ee8b08819f05ac362803f01aa007c05b83730e02106c204801b0046033c32686bd1775033e04183e10002008c067841103c1033e01f86c5003e02dc06a83af075619bc58480cf04aa217a067c03f01aa1b1400f80b706e60e7c1d583af0cde2c24170885e810700fc06a801f0d8a006c0118083016e0dcc067839f05c22f02067c03f0106033c06a86c50c6203844e440cf8106006c011807301aa1b1401f87af1522033c070c25b0d49033e36287af01aa007c01f80b706e6018c1cf8609064902de59187af1635020e01f80d5003e1b141d783ab0d76121c0bd8b23171617c4587403f807e137404140a3860a1ab42bd9054810708a401fc0d512a21b1404180e116620354172801f0146030c37f8373073605ac35e8419081200bc29a803f0b96086c8088af9019e1b8c20c83af075a00b4840817d02424a545ef8964807f0004362803f0f6a02dc55240e189c6135c362808301c224a451187b5145d038613d80d505ca1b1400f80830146030c37f8373073605ac35e830b0832102400d802d0a6a032c0708aa512462b8c0538115137e256c24780f4822b1a1477b40e18db21ed4558892f0a2e12a4053884f1126132c8f78acc8107035400f86c50832102400d8411005a0604041827b01c22bbc08a84e309ae24ec2658535157a032c053855f0a2e15c477a40e18036008c24380730036008c5b74083830203541728083068e00040118411033627fc12f80e103c34144026419b803e24a451d418181aa006c01183e10302066c243807283370d1c08d86ff01aa007c000841b08320cc451d86e506020bea0c0c3e101aa0d1c00f8001030211ec1d98331090e0f7429b418187c203541a3801f0002060426d83311552121c1ee89b10bd22ab20c0c0d5003e060413d83e1068e0b94000802f00360eac35686e506620dcc4ff84870f22097c34881d913622cdc53c418187c2035400d802306b5035603180d50d8a060453387b514e604140cc891683030354031819b1432199403180bd098e298c2698a5f00020ecc5359011176e26ac27082c707ca245a05ec4d314be02f400040d580c629dc362801f14fe066c50c86d914a20b2c3d88a6701aa256451f831503c206045a541e188c213142c48a630a2a137c268891714be029c42e91ef1126213a06ac0630d8a29dc3d88a670336286416586d904de007c53f85410aaa1564531897b01aa078c51f8719062a078448b81e5169609c4468820884e3018c53b82cb1132298442e820989a2297a0f2c06314ee09bc16581e3147e035437b86c503ca227490982710be224920f2c0d500020f8c25641e381aa018c53b86f70d8a294400f8a7f075e0eb439490811b7a36243348a01169e0d9c0f282a3113617944688a6b0dde297a0f0c063003e29fc3628a770f62299c2aa8a630ab225ec06a85410336286416586f714a209bc26a8a5f11a2226444e851f24260f742e98b4e833724a403186c514a2007c53f819b0de2) (ReplayFast.packedGroup 6 0x131426882d70522298a16bc715007e1e641d783ab02f60d7c0cb8185125624cc48582d10d9a1c2446c88f7067a45fc487865303d22792148c03f0f3207ec4928a77122e297c366881b0142029c50c924917510a260f1806d014a0c5a0f1c0691b52078a125c54d20a1078e08d831f03f601a4011841103160a440f186530cb6280c54e851d0511078e00d802300e20c7c0528069075e0eac0bd818b14b60d7c01f879922fe1ddc20d80230822078c828867b1cc5078e17388fb14c22e140d684eb143607144ee418b8752062c1d58f9083170f8c7c240a58316006c011806900e2046c20880a50e2202146d4851c814b01a418f8777075e0eac0bd8411083619ec34f818b007e1f9c0fd80a50c7a2d5a052c0a50b722a342fe8b0883170eac036803f0fd61f9c17083af02f6046c03480230822078c828808511da2e143a281ad09d2062c1a3806905c200fc3f387eb00da008c20881e311da046c82880850e8a2e140d684e903160c0403482e1007e1f9c3f5806d004610440f188ed023641440428745170a06b4274818b063e07a43cc8199123e151412588d9221a179448881c9124d092e01f879911ee413c8fb89130ca60dd20c5c03f0f322b9c49186cd05ae1c2446d8a6103160e5c4ad830b205a0a0c51141e387520eac036803f0fd61f9c170831f0e2a1e641d7817b023601a40f18adf15ce248c36682d70e12236447b833d140a07a41b7824b0ca61a1c8bf836b0bca262456d874520c613a20f1c3ab00da0ebc0bd81e3068f066449541e380da0c7c08d806903c601b401f87e70603066449941e385c2066401f8799075e0ea40f188fd11ba44342f28911124e072437885c883c71c5401f879903c6242c19e890f06021d14329891f0a8a1dea19ec65b23150c7e01f833d0fce1fac3ea8b2315de07ec4d78199063e24ea19ec03f075e0eac0bd81fb067a1f3c3e9831700da0d1c4928a770be2296a1a3c19d15be2b9c2f88a86867b07ec53f89af033a065c577893b0fca2c8c18fc5f100da2a7a18bc317032e06645334317922e067449143078b2e091a180c1e91ae90b1e03183ad075603a425d857d2559093e2cb905080d301a4105824e80c7018c01f8a7a84af00fc00f8b26849f01a4127825d04ae10440119051075e0eac0bd830116ae106c20482c70c9e279c1d491ce8603106c12e840907520c04163864f239e279a180c25d04c20ebc1d5817b075227ac1808a7b163e018c2f2869507422bfa180c3e1007e1a3c34a8699009a2d62127c06903f6106c20483af07520eac0bd8317049e082c183830100da0cf4503831f12550cf620d8409075217ac2f1893315f60e84326825b032e29da127c069041601a4192824f062e106c204864707560ebc0bd81fb060e0cf218bc24f07560ebc034817b08361024582831716260c943238af70bce0cf6004804c864b106c20483af07520b1c37181c716890c5e1d583af00d205ec582841b08120ea42f885e515222bdc1058316849f0eac1d7806902f6106c20483a90416093c5828325162617c42f28a9115ee0c5e03683a1125e0c5c326432587560ebc034817b049e2c1410582c715ee179c548806d125e27bc18bc25b032e29ca127c00900d2082c1d583af02f607ec20d840907520c1c180806d062e17ac2f18325058e135c323824f05f239fa127caa9124e106c1d4801b082200b4127858f0cea282414d8657144e029c772432580020eac1d7817b083610241d48411163e2bec1d085c904521934378825b049e28cc53b867506362e5a18bc06907560ebc0bd820b03f60c1c180806d083610241d4892b062e281c18fc3a10c9a096c0cb8a6e862f01a41d583af02f6082c0fd8b0d0002106c20482c70c8e16e431282fb07523f5a183c5ed0c0617e458482c70b710c0654685eb0bc62a541638a8a85f327dc4e389ee8563006c0118b6f00e5094600d81d7804642845e240d584a22812062c31b06222852034c069007e1064204801b0046075c0628695001201cc03784df09b2437c4dc89b10a2e0352129c9a5063626aa062c1d700d200fc20c84090036008c004807300de258c07d84e309be136407f90df0fee26e44d883930026145c4d280ad1dda09fc4d080c51e99075e20d8409005e006c158825305f2075c0e9864d0a4d0be61298069007e0be417dc58725fd0be612982b10012031610e821b00d200fc1d483ab018a03543ba83011cfd03561d480d4818b106420483af075200bc00d858305f614ec83181d9018a40b421087f684a70ac4034803f075e0ea434a869905f2149c83192370436094c17d83070eea035606a8e7a860f0ea41d588cb060329b402642fb8832102488e42f985f20eac1d78069007e1a3c2ec82fb05ff2bcc2f98afa85f701a4151803e85f301a401f86950fca1f9c18f82a315b6067453542b180d200fc1d783a90036008c1d582a305621a3c34a85d907422bcc2f985f515f62dbc54542b180d200fc151841b08120ea415882f907420b1c5b3864c85f32bdc2f78af2856301a401f841b083210241d783ad08220eac38185dd0bb20aec15882b503ea021c33b898f02e609ac3eb878107261f4497f86c9127a1bbc29a9117015a48cc09e82f792d218144b242a388360ebc20883ab0bfe17a430085fb05462cfc58285dd0bb207d433b87d104d50a8e1d7801b0046)) (q (ReplayFast.packedGroup 6 0x2b5200ac01500c6007c00d802300e601bc158818c802b005403482d9007e4bfc06183730fae0e7a061c03f05f6095a01fc41b002a00fc19b8327083201a4061872f0812106c3268f9b1b520b9c17c40c3802a00fc03480c3003e0cdc4f789a10c0a27ca01fc01505b201a41cb82b70026033a012c03922950056012801f127a0714034816b004a007c20d83af00360eb4208802d0756034410087030bba176404388eb048e2c5c01f87810d921bbc06680151c11091e123841b075e0eac00f802501a2177420885d911d6021c38181c5040201a40b5801b075a00b430289cd134a00fc3c086c90dde03344d880a91c11091e20d83af0756007c01280d10bba10442ec88eb010e1c0c0e28201003605ac1d6802d163e28cc01f87810d921bbc0668ab505f602a4708420185ee250a0e2c59d004a049400f83af075603442ee85d9010e007c03483a91cae006c011842b007201fc403905b14ba07920c6c4df0fed039612989cc81a3217c4e08b050c0a2c22067c01f178901b620d801b0052008c208802d075623ac4168670804b0ac400fc0690836104400f806d03d2034401f81c504020dbc01281c701ca033c3e88671048903961d783ab01a703940bd80d281cb0ebc1d58b1301bf05ec118402580da08041b782e1038a06b4072818d0c460cf4068803f0f3207a400f806908360ebc1d4841107560be4192824704e20b1c5178b1320fe29842e190630ff2236c35586b31562023c729802501be24ba163c41b08220eac33f87f91f3909c61858396848f0ebc1d5824684030634068803f00da007c1d783ab04020be419287ef048f19bc4f589ef0bd627ca100c1c500da07a400f8069083610440e380cf040219c403680d1007e07a403482010f02007c03680d1031a0d9c01f83610c460cf41d783ad0e1604bc36442018046104418341c5803e06343118069075208941d082f881cb063403681e9003e01a416d80e5038a0842072c41b075e0be40e486f101c9063600f841b08120d74323864d031a080416d8aaa8403102400f841b06ba034401f836b0c8e0c943f7818d222e03140c6806903690636036801f01a200fc1b5841b08120d7432383250fde0df41d583af0cde1fdc3268361048e1e640f48069075a008c65c9105058e1e0410082e705120d3c13a908106b61bbc138834705ae24cc0c6896885cf0ebc1d682730f8508062ac820104220d0c144830b007e1e641d783ad05560a94173816f0d92040c377834706b2065c489435986b231d21a3c917143229dc531834714bd0316062897c86d7091c03681e900d2440a123c409003e106c12381c70c9a0d7619e80691f35091e00f841b0812191c19e806d03d201a42088247019e26a41ae824286cf00fc1d783ab0fde19bc0f143618dfe1c043f74247848e0d761d4903d1f150d6e0f4841b0046104465c9105237a147219ec0d1007e007c17d42d78bd62b245158aad068e24aa138cb13159a24bc51783471561078e06981e28463034c19e8b0483c70d6c58240d385ae281a068c0d1003e01b40f4841b075e10441d580d30bba19c2069c3ab075e01b43378b0d003e104420d80d1237a2c5c069816b075e0eb43c086c90e16078a0bac3af17f9034e0ba806281a301b41d783ab1a222c3400f8b1701a20c940f140d180da0ebc1d58d11161a007c1188b1680db007c20d841100da19dc0c580d1064a034c13840d180da095c00f8411083619dc0c5806908121fbc068864704e20d7458d8b0f14262c0c32b836086bb1044011905106ba28345058a090caa1894754435d86ba2c14579865906c318947d5435d85ae0d6e589833d8bca2bda16bc5e30bd62bea138cb17161a08c62f18afe81a3007c208841b00da19dc0c580d1162e2c340f1c5eb163d0346036801f0f32104420d86770316008c828806903c60abc15a835704e20db41c586f106b6034458d8b75161d03460c5823101a22c12118c71505c2196c19e88fb11fe298442282311626293c517831512cd08c617082d70bd608c40da8f0905e2294a0f1c7990822106c33b818b06b6104420d86770316008c82881e3160a2c4c58d86cd0e2a0cf447d888905c20e5c18587410c4626544f741e38316078c58780d18cb2398a036c06d06e6018c00f80d086b7283450785eb1415078e32b8e6283170ebc1d585e081a71044011905100d2007c01f82fb1cb501b600f806d007e034603482fb0822008c8288e5a814b05ec33a406d8822008c828806d14f606144cd8197033a24dc40c8aea80db007c208802320a201a403687d725fe396a036c2e100d20e7a00fc0a5031601b4052801f032e29ea00fc487014a078c56a818b02360ebc1d68b27003e1e641ad8a7b06be034458f86ff09ba135c271870b15d62ae449b86c90a8a034c38988d108ba1dfa068ca7b164e007c38380d10fe10d6e0528b27003e062c3f58aeb033201b6036893683c7062c05284cd098a24dc0cc8aea8317029454c8069081210440f184650315078e0528a99075e0eac0bd8b0d0036008c03884e10be22c7a052c03f014a161c0f1434b94ce06144c44347814e206a18fc38b044d0c0616589a3221903a61d683ab01d212ea16bc419005a133c0914291875e0ea436586cd0daa170c57d42898db21b3451941e3814a1024208834a814b078c03680a5063e00fc03482890fca) (q (ReplayFast.packedGroup 6 0xe341b987710a662af20aac1af003d034605281af002a0d0401f839b0fc21f343ee8abd164614cc0ba85cc814b06bc0c58015068207142998155014a1f843ee80d10e9605cc4f981758752006c011806f128a081c0ba8bef046105ce00a81c5068214cc20c81d724660dc40d7801b004628d41cb40d1802a071429983410832075c91983710dd6055405287e10fba17340688397055a0a9435340d186e215ac20c83af075a008c208816b0d921c0c15f89a702e6414412a80d083af00540e283410a66055405287e10dd60eb40d7818b075e008c13a872306da0ce436482ad072e25144f840a58dd602941a084190d8a0e744a987a90f4a0b941a28b12838b00fc0c589de835f00541a0803f203202fc50e81d7157a08cc3cc87dd156a44340e288d911ee06ba119d0c50389075e3e691ec831700541a0803f03ae08cc123824d0fba02fc1288ab0817f02fc0c542519362181455a424d848e00541a0803f083243148f4836d246614cc0e24247802a2f14119c341083a096c28d820185720abc353831e83af1f842d641c5830e260a0d7c3351486413c2a0854501d22a820c5c6eb0149032646382b0814b0ea41d68533094100fe01f81fb0036008c05280150192406403740c9802a0294861847b003600b406480f7002502960d7847b002a106400d802d0316098c06680a5038a4a5481b8858838b1f840e2833f128d071600a9095128d02960c581af014a25940c98ae2831707140c580150fc206bc97f87dd068200fc0fd81570eba04bc062418b838a00541a0802d03160b8c862839b06da30320c5c18b007d071600d802d156506be00d803f03f6075a0c5c1fb178906063aa929482231f8c5ea40c5875e0eb4068893d0e0601b4374909a814b029401f867d02d607ec00a80c517a22eb2062c0a5007e19f40fd80c500db0ebc1d5806d0bb1031633e80d0814b00fc034c1fb056100fe20d83af08220eac01f879900d20314088818104aa02920c0cb4305c20e7a088c799022206bc383818b002a0604588833f044e190c11841af8e0e00540c0825b1621044600a811104b62b844f94111802a044419f89f315c20052088c18b002a0604170802308224b648288ae116262c2459186551cc5031603483af075605ec01f879913d2005401f806904c20b843cc802f003606bc08880c506760cfc15e824c835f18e434e40c5807e01a43cc80c5022309843cc839c818b098408d80150c3a1a72061cba313d501a601f801500d227440c08251018626e44e287bb05622722061c71d0e020ebc1d6811b0cd21b244e086e90dc226f42f289c880d3005401f806904a226e2034c7a5035e2722031cadb15ce288c3678300807f005436287e10fba1f341d783a9075601b42ec803f07260e34031851b0416078c4f8890880c70eac1d7806d0bb2034201fc6c507560ebc00a87e10f9a01b42ec87e325fe1f741d483ad01a2078c17086e90b8617243a5875f1b5248641578396803f0b845e240158036008c00f801500e601bc0318799007e137c26c84e301f613340628069136a26e44e489b1048e1e643f883dd1382030c31e89a080d3005400f801b004601bc03984df09c6018c03487f107ba04440e2819d0be629ba088c069003e006c011806f00e6138c26f80e595ce067453b4069803e006c011806f00e6133407d810109c6137c01f80630f32005403487d500260a2410080e5083210442af82d50e12236446d876f111204441198a1f04b228ea088c4190822157c5608aef094e26241b88ff9072e040c1859035083e2924088895a8467151c3f68233148a255c1b6832b147908ce836823304b2267c52b897102223fe2100c01f0036008c037807309be10642668063002a1f5407d80130202138c26c8409223a0fdc01f879900d22a945508ab5157a28742a2910d11b223dc92e904f06ae290c1cb832b1f2e26fc4aa40c5803e006c011806f00e6138c26c80c513622aa42ff8ab4818b007c00d802300de01cc26680fb09c6137c01f80630f32005406289b5137227244de8201048f1f5400989d1134a096446c910c8403007c00d802300de01cc26f84e300c600543f883dd031b2ddc4e040c5803e006c011806f01f601cc271806309be005406280130fe20f740c641c5802a007c00d802300de01cc26f84e300c61fc41ee85f315bd063600f801b004601cc03784e305fe17fc5bb8b08818b00fc36b801f0036008c0378073099a138c03184df0f32005406280cf0faa039416a85ff0e122b6c5628b0304b22362072c01f0036008c037807309be106427184d900c6102488e83f7007e01a457385171f2d033e53b85ff14d5031600f801b004601cc03784e309b21bd426f83f7007e018c3cc8015023601a41d783ad07060b343f8870107ba420436480c50e261e0434f86230e8223c446e870916122ddc57d403f803e006c011806f00e6137c575803f033a29ea01fcaeb003e018c3cc801b004601bc00a80690faa1f9c1718b27163e00fc067839701ca03740098a37221a236447b904f14aa0ca44fb40e595d6061c4cd40cf95d6018c00a87d5164e00fc03484190046104447683710aca397a031c01f0036008c037801500d2018c12b82e313fd030e4d589cd0752272414882d10bca1c244de88db0742149c53081ad134a0394141403f8a8215242a2899b01d2) (ReplayFast.packedGroup 6 0xc5a034c015005a1d343ac8761075e0eb413986c9055a175c034849523a501a620c84092032063a01fc71b06ca1ddc0b8877f01ce25ea016c015014202a401686e90dc2007c0ce80ce805b02a4016811b007e00545d680c3003e1b140348188818700540fd83af07520eac34786950fb2170c2ec82a305fd02a6016811b007e007c00a83af07520eac0548bad018626ac44686c50d1e1a542e185d9031a26f2061c11b002a2eb400f83af07520eac12e88c702f6062436286950b86030a054c01f002a0ebc1d586e90dc202a44d580e582f6043a054c19d014300b400f8015075e0eac53380a1062e06444ad83352032292451180c91372231c0bd8ae701ca2b7c37480a8819300540fd80c90562039600f8a6715ce055484588ae81931ba437080c915b5033612e89e2819317fc57340a98bca2b6a050c01f069500b600a816b00c61b1400f80c9005a1fd437080a114e60ebc1d4806d0b8629bc2f18a6a814300b40b580630d8a007c06483ad002a0ebc983874f14ea1c8c0ce80a0814b0ebc1d58b5b0efa27f432986551a2228aa050c01525fe05ac03186c5003e0eb41d793070e9e292400f8a67002a0c5c0c8895b203202b41868a22805b00540b58bad0dda1ba41d680630d8a0ebc00f93070e9e032438e85cd0f8e006c01680a9003600b4066885912ca25a42fb895e80c7007c00a80a1014a018a064c01f002a4c1c35340639296299c53b87bb14e500fe00f801500c600fc072811b175a03240c440e98036008c082806e81cb007c00a816b175a028613783d314cd00fe050801f002a0ebc1d686c5007e1d7c072930701a21d3a072c0150fb2039201fc6c50142005401f87d9163a27ca01fc03f00c60284074816b0222067400f89da8223007c3629307002a1a9c11340e9803e00541d7801b075a008c5338ae70dfe05ac0da86c90e4629241868a2313c64064392806e8143018c05f80a10d89039e2a080e9018d02fe383801f002a06240aa8bad0f761efc07340a1802a00fc00f8317017e40643cc8111033a297c50c81870da20b2c886897b11b60cd45308a3f023a055c0508301219606b41118930823b007c14f80148223005400f83172032299c5118185221a2624472833510de22bc5244063807e007c00a86cb0dd21b8437680e502221e643ad875702ae028408e819d00c606b411589e2823b286418081ad0456276a072c01f01c9044600a801f0d8a000437486eb007e04445338385036a0d244f14111803e1efc2b98a5f14d60ecc0f58a5a815328c40ab403f803e0c5c00f8015007e0474375875b0dc21bb4362812f0222006c01680cd0f7e2ad44b48a330a3202a4766412f803e299c0c8895a823b00fc08e812f0d8a00040aa84db09c62a9454383b315b640441584155803e299c00a818915ce2eb43de811b15c504be00a83af07520eb43af80d10e9e1c0c37f8adf15ce17942e18ada823b007c0ce81118326253a073c11b14e5035637f87010311034608d92ff025d00fe01f802d002a10648d640c794c6151453f403f803e0a144a7802f833a256a00fc03f003e03440178015073a1f8c10089470326278a01fc0d1055e0ae400d801f007e00541d783a9075a00b419d833f0eaa277c37584a101fe031a068c02f003e005420c83af075a00b406a832d067e0484073839f055a0a940688755252a251a073c0d5005e00541d783ad0fc21f8c97f8da91b4a1d3a06ac02f0036008c36340d1803600b4789402f802a00bc3f087e30fba0e4c1c680d50a36039c0c980d081cf2b8c57386051371035600a802f0fc61f8497f8393003e32f44a340d1807e007c4aa802f072600543f187cd083210440168199030e241c49f84c30abe46b47fc402f802a05ac06886eb175a035412f89fb005e035413086c50f4a0ac41a280d4805f035412f802f13c5035601786c501ce035408887a90f462b9a088cbe515c50356068801b00460352073c02f02d6005406886eb175a1b1400d802315de2c6c3dd8b2301ab136c26b807081a300bc0b586c5007e005455280d115621ea43dd8abd156a02963708bac805f05ac00d801f007e00541d783ad005a00bc05282d3157a2554380837322d6047408880cd143a060475c80e7148615dc18980ac805f007c00a83a9005e006c1d6825f04c2034429686eb09421a2419d8b252041034612f803f13bd02963bb816b0d8a006c00f803f002a10641d783ad005a03443d180a506760cb419f812101aa1d540aa84d309c22554065929482ab25a4344929481ab1ddc37f8b10814b1b1401f801507520eb401180d5052e02945de40d5803e00fc00a852d156a25543288cbc81a300fc00a83a9075a008c558852d014b1bac25084d11219007e00a801b00460d04052816b003e06e40aa91e901a1007e052816b003e00541a0803f0036008c5528533017e1dc40aa80d1946a0e6a052c0a5003e00541a0803f0f321f843e687e30fba0e345718aef154a2b9c8168a23221a236447b80d111222922068c71b16b603544f140a5803e00541a0803f0036008c1ce87e3154a02fc491817f131228d4267401f802a0d040c580a5003e0e743e689fa803f007c05281af002a1f340cc893a803f00540b580d102aa06bc1a0801f073505561a0841b083210241d7802908220ae41b68371162a48ca068c0a5002a0d0401f815501a2))))) (q (q (q (ReplayFast.packedGroup 6 0xee01d8e5b0d160874440820b04ce09b411d82371ab203ae105804302ea2d3201dce5b0076185c3459271015a38d409e80eb223e39e2075cabb007700ec71a8e91085e04fc07588771cf103ae6ac8e5b02d6087c3458617087603ac325824904a301141fa848b11c100ee01d80ad1c6a39e41f1813d049900ee72d843b213e392434580ad1c22055c42c82511c6a00ec417880b20063a4201dc27f00762df205ecf851e063e64765842b11f1026e815809b006100ee0d0827f007602f2128c43b053a1bcc2dd91e0814b09fc47982a1014a201a123c5af0856091a126c5af004b10ac0124135885e13dc09a91b2848f0684150423385e23afc49c4231887a142406f422b85c601da103c0411c85080601b80351d7502be2cc80ae83ef1afc35684a083e724b487b41f18cea26a4121400181be000428541ed856a42fc4d441eb8eaa1b2416082fd06a5078e347816b0416010c10d8393262e08b411b823b1f76067c89b905f1821076e17e872e8383086c0e041d78ed2220a0e5c43d1c51071624f914083832be40a7828f262106e624c894c831f08840c741b18a0612320c0c61b030106be09684f7014500b6016882c832b09241df419388760ff20c7c68723f506360048e36831709fc0a1806c831300b40ca41818a1a03220bfc4590a9505ee110917282eb008402981f303a505ce0cf803082e313e489241558eba0f541ef412f80ba0e140da411d8a061164064411ba2be14d2088c0510495043e27a9124820b050414a40e987ea011407440eb8d1603aa07cc21b264503ae10f875322d903a624c80ff129a01dc6c981c901950006000861e81cf000428940db8002036a072c00101d5037e0008e6481ab000446140d38002449a068c0012531033e00090f2819b000438f40c98002108a05ac001016900c60008030818f004c83940c5808223a2061c5ff191502fe9108612817b06c445640bb8902148a059c477243102be3588af9015307b485f40a5901e3ffa050c95d245a2b940cd8999098639ba036c0b3000602ba034c43d22c61da495240639cb600fe4608f84805f0ecc03c402d800207c40fb80308053000456e8dd70f25008e2188510803f156c56e401b8e0a1c5a00ac427001d000600f802d0d8a00a400a800100361374268803e803700a400d8023096a000400f802d0d8a00a400a802f007f2ad43d38abd017606144c1402f859200a2000c47b003e00b400086c5005200bc03184e1007e01a419887a7152a0ecc57d4069805e0054014801f01760b3c0148015017611ec0168001007e0c6400f403f802a1ba401f4063953a00be01484dd09be007c00a8063005e1ba40cb8926805f007c017802d0d8a00541d783a900d21e9c0e08afa80d300bc08d8015175a00fc5814063875e006c01183ab00de05ec00f80690bca018a034c01f032e24aa031c1971265007e017801f005a00a405e8015075e0ea403186e90381018e53b8ba914d617fc492403f805e00541d781ca805f007c01f8a73002a00bc01f8b1300c600b436287a703b62c6a031c3af07561acc37480df018900fe017802d0d8a007c00a83af07562afc0b58bad018a1ba4069402f852e00a2016c01500521f7c3ed802f005a1bb42e783af0752217c0f181c90b9100b601f802f005200543e587df005a17ac58d402d80c600b401480150fbe01a45278191030a259419a899280d300fc2f5802e80c700b41af803f005e173c01480150fb61f7c3cc871b00d228bc03180a480d30ebc1d4830d115e21b40f1884b0dd217240d6907e80c7240c43788af0bd628ba01fc02f005a00a400a87cb0fb61f7c3cc8b13164619541af803f1466018c529871b24ae22ba031c029002a1f6c01787df0b9e0ebc1d682750e4627cc19980630d921ba40f1403f805200543e587db164600bc3ef8b130caa00b43cc83af075a09cc376803f14a61c8c19786c900c70ae4181403f86be1c6c3be890310de00fc16689c90e4a27ca017c029002a1f2c3ed87df005e01b4584403f870e0c3c0cb8969203224ca017c029002a1f2c3ef802f00da2c12017c029002a1f2c3ef83af075217dc302806d0b721ba42e1864313d500b601480150fb61f7c00f8a7314ee17ac30289248053007c00a802f00c61b1401487d9007e29da014c015005a018c362874d0eb200a400f83af075a4c1c06886c8807f007c01780630d8a01a450c86d305960054016874d0eb2299c20c83af075a10441d5811b0f921b2453f87050e06269c53180c714de37ac05087090796236452d88f709b200fc1318a3f030e0cd44bd4063803e00bc0168015075e0eb43cc80d500c6046c3aa80a9031229dc38e89cb14d61304017801f0f320054031811b015206241d7802d01aa0eb43aa871d13960eac07240a980c61e64054406382d6018a054c01f005e005446380e8805300bc016801f002a106c20483af005210443ae87630d8a02fc06a8a7714222c52017c0a9070a02a400f80d5005a00541d783ad005e0c5c0ce8185203205ac51189890eaa018c19a81b51492032406689b8815300b400a83af075a1b143ac874d01861b240548533005f064401740c3805a00543ae80d0815300b413186c500d2005420c84110e0a0afc15c86ff0e02269c0ce8a23154a2bbc5608ae7058a443407c88d913121dbc19a8a4902de0c3414940a1803e) (ReplayFast.packedGroup 6 0x26c22b80610076017c6f380010182185c345821d13a646f4021820b015e2f5433a859903a5026e01d805f1f22018401d805f1bce000406086170d160874105809b21ae07544e98bd4813703041058043043a1a2c030803b00be379c000809d22d62f540e98599097e37a405740878152095425f40618076017c7c880138026082c060401381ca08c4060400180be030430b801308ae000403086870f06274c3fc818f010e08f42be80d480c303040308c3701c90186060805f00c2021c0ee4061881e030402180010026017c03086450e021e343c49219013602f406380b300a20722063c09b0086070c16c80db210902f6060840f0026017c030878d0e021e2490c809b000218ec32280af04cd021e345821d0c91000600980010d0e1e0c2be87f28003000434580e4800303040008649043a0392000c01300be030401d80bd000201440b4807b0086115c30b91bd0ff21e2490c809b010e4aea05ec05f007602f43458f90800318ec31e80010dfe1c043908df0817b0304009845700be185c8de87f903da1e2490c80bd038e026c207916c817b396c24d80c0813b0ad41b9836f0179004e01d805f0026030410e8f908027004c343805f0182185c32491d5201e103c03091bd03da1e0490c809d0086026c06380d3072e0b640e9802104dd034e06380c100261a1c32491d5081e185c80791bd00be07b403087812432026c021928101d6074406987f7098a137c811847881a7026c06984cb04d211e2059d0730165031e06080130d0e19248ea840f0c2e403c8de805f03da01843c092190136010c0768391205601bc89b80fb018d026e021820d037e026c04740ed8182004c3438617201e46f4324805f03da03ac02180ed0fee137c176908481db138c387908481d7030400986870c2e403c8de864900be07b4021807304fa40aa04ec0c100261a1c30b900f237a192402f91d500c21e0490c81ed081e010c105809d01d60e54057902b0cea00b42cc809721ed03ae06080130d0e29c2069c42105be025c81580d2813b030400986870c2e403c8de820b0086192402f91d500c21e0490c81ed081e4a0446a8393264608dc075809d0356082c9918237072644dc176902b1812034c259835501d906ae0d584d70db506ae89b870f182103ae18483510ffe054a009c01301cb017c0ee40b3a17e185c203863b03e1018630b84070c761fe2009c05f0182185c34590c7043a30dc8078649087a46f42de81ed0ff21e4c4ac86bf0086082c2c4806104da02bc0098674815f030410e823701d5004e2db85990bba074c15d82a9002612ec1cd84e9015e42a2030c929060a01841a680ac80c324a41828c2e80bf0304229805700be098c105825280bf03040fe80b30086088494881ab08a60184106805e8167030407281fd044224b40598263041608341cf83710482396a0e4cac7073d018606081fd0442010c99e845300ae095c1f78061137502ce06081fd04420394131820b039206fc0ed8205132202ca102c75305fa0d320edc0c104163694102820d08a6017e02b825707de017a072c0c103fa03940218057130a1904205845304ae185c1f7806100be23bc25892190f16076a072c0c1054e0aa40218057130a103c229825707de44dc072405f80be3efc16041fd818207f402182771cb502ce229805704ae010c41f803101663702072c45300ae095c021807511de06fc072808e84df010c1cb8a3d247d09a600b92aa84c7015c0608043217509866588ca5062a335a12fc87d04be347c3de8cca84bf1edc3da87af199109761bf802884b700e493e425990c631e468f87a11991095e38288d684a723b472d4243848632ac65b424384860c6c18a8cae848732841888ca2847b23ac121867684770dfc1bd867684630874345826c83fb030411d85bd0462114c0fe86170d1646f410e816b111e44dc02b8278847708c434580c1043a4a4c32441fd818208740fe40f59a1e0da466a80f50f5e3372118c0c104162bf20fec68b04763ef41b98268837b1cb418140d58c2e1a1c3c28a968183030412c81bd046201ec06a805108b60fbc47784b904ad03060608259037a00247978f970b5e24d42c58eca818307f412c81bd001201ec0608f971e063e14217843b047a0fa4129847b1f32445484680911d9507f612c81bd0012116c30b81fd1f09096601d81bd00123e4212bc3db0109094e0228258837b06f47d78253037a095c42b8e231d26057c21588f90b16384212bc1bd04a638d42d7816f8b1605ba129c1bd00ae094c73c41fd80fa015c21d81fd04ae43ba0bac42702e9096622983e907ae168a12bcaf107d20f5c1f342538876374a125c8172489081e01b8543036e11ec56541dd80763e420dec03b1d0905d66fa88a3017505be74889351c21039e24087e8817b42fc25f403b817a00ec043845b00f6185c021800901a201446d49051010a23b489b806f041a039c0d481bb037e05bc21e8b150c9d05be05e80430076014406880091b52021c22d88ed0496077489b806f20a2021403d820d01ce06f489c823f011e0f840ac8f851f2e3c0c7cc89f9007220747878ecb08f6422205ec03b08b60144042815911da05d4043807b1b520774129823101aa05bc15582b30422081c05e42539e5e3e5c7c2813f223d077601d845b00a223b40ba8da91072021c0ee41758012)) (q (ReplayFast.packedGroup 6 0x31408980c90c6e18cc64340c59f2e39740b58dad009e010c7988dfb1f0e16bc1fb92e31d9a04e49128b95176a0f8c804922d1f2502fe0b580091d2235741fb8261018a3a7434b8dc9106239d49878e8708823a6c0c7818d023e042c05f8049223e39ea05fc0091d42384c05f81791c49047e0048e91018a3a7473a8e9b07ee1a5c4188dc904c23a84329821f21ae403c915876500bd02fe0048e1302723a847368157017e0e1413f8b7b16ba14e4171811e831f1a5c1fb9113144a082c021821d0042063c13e90f6818b002474882611d420fdc329860f0d0203148898a251e76384c02a81390bbe099c2ce8283a0e2392a062c009031a3a440628e7b15ca01242ce8a171c25031601b84310b6218ac45c88bf20b620341dc922f002211ec09281291c26031471241dd8c1e17540ee865c84f31b0c35785b702cd00561d1801483fb07f4066862080d701ac6cc41839a6a21e44088873202e00f424081831c0109d67ce90bd1e5d098e65f83f70b021254975846b112e231c131427395fa2664916427189e6371a136c435161505e62b8817884d31014026426787ee4ce410585692222306410d842084cb12046fa88a303e1098e21a853484c30fdc99d40a98d2602a212fc5d1074d036e21585af01b5096e01b80238b56008c03f42558276095212bc09d07c203aa0f3c43307e21a440f34255825a3ac2084c13d0211085605184030429094e20688d284970e8c213904c84931a3490242058af60812123c581040909061ce8771170d0836308820c847b1c3c2774237889a219a118cb2f204d08a634285c4842b1cdc3428626841b1a1409b41ed80fa142406441eb87da42d20e0c43503d503de17880ac808f053c0e0828f043640bc24f82dd20e603dc023418f8436063a0e2c9871b31012e066804a80cb10fc032859d0cfa25aa011d015004505566e281c50801039610f81548097012c072413382662ada0eec3e303b9037e0f680de83c30784000420588d20002101d01b00010186240806083fb03343b541f3a1921e3c393853480d7261c0354147885e051a0dfc43b037d07c629583fb0a4907b621b800083d716147f341dd8b5210a443a4047851e011c0a781ea83a31844792417d836a05f402e418f83a209b20a4c149031d076e0bf814d02ca071c94d411188b204420e8c38f268107261fc889f1651071e177914281ab1a542c180d48387160c3fb4005800a48ba0cac43b0c36433c0ca41bf845237dc2dd90fa817b0c0c39580bc837b03fc94f418f851e0b747158dbb20e6495416041898a1e2b0a0c2cfc1100a48ba052c0350149023e021808f00dd05f639c873b1f4505d635180010d4105563a9864c828710a49038df481cf16a407340d7887220a48f2403b87c63d741e6809d01ae00ea0a0c3e10139018e0318f9a826316a40ba40639f32018c55d8f9707ea13cc72d8df91f2201142188da902d603ac3a484071f3a0f0423f847b113e37f208dc3e3004903b620380eb9b520442052c143014903963b985cd0b820f1a069c42f01a5030612882490325003e060800f1f31035621e8769043e49c4940811a8183003c0048e92801f039406a800f0ae21e640d5877901da04c41ce812f028202b409e8799025e0e7421e80011cb605f4075879521b6112486482a70c8e2aac060815481d71e641ce8b89029614c425b8ecb01ea3314270842101d62ce20bec001199a1e54930837f25c1050621e879900020f6462941318396124c24a843d0ed205340be847b106a36a476590fb0272191c2ce854281db035407281ab01da18547ad40ed888e1de41d185710856050478140eb814e329a072cf8501ab0024000800f030a03ac05681890ef20e1421e87990d060394076821d01aa04c40ac89e11c6a39241238e1081cb000407580ad03121de43cc917b02da063c10e8e2301ca38d20c7c43d07b22f5a075c00901d5050627e815f06ed03ae3cc800102d6063c3bc92710c32186c21e821f07b21da4807868301d6072c10a8aed1a020f5c95440eba2f605b45f6400f8f3200042c480eb015a003c1ce8f97070a15c43cc873b1996432466687791f39003e07d80eb015a20ac00780091d21003e0de83a302821cec00780091c9106f6000920d1fe503ee0c28f8481d71e642c480eb000206ac3bc857101f6000406041ab80023e72075c7990b1215c4000821f035603ac3bc818881d71e640758d1d07064324930825f12c209920d5c683031f00040c4c0091d2d06160048e7881db10f4076416988921e3c39380c882ab0e14130413197da092c66c40fb9a3a03ac3ca837f030a2f82076c00107b2324a05dc1452006410c05d40eb9a3a4b4466340e5a4f2392206dc27f11e6404c0d940d588921e3c8648a8e81a700dc8cc40c7991e1e9c62640c18d063e7205ec1bd203a01f406440bb884e02ea059c045031102be2b986628153160c0aa409d8856096a04dc43d15ad025e2c38202810f10b44594061807a04c202fc54106c500ee37e847c805b164c41b4013a1da000601d805f1f22030410e803b00be379c00080610eae1d7c343861700261f341ca802d21ae19c47de859904aa3ee2016c0130076017c6f480610076017c6f380010f9a185c34387f9082e021c32080c100860e541c6821d0e964864057902b097e00b42cc809703e5018601d805f1f22) (q (ReplayFast.packedGroup 6 0x44403880f100a405c01a8865107a0364021820b1602076410d827b015a0074018807d1c4602441789325064202aa00ec0051c2210c40088807101e00642ce8035010e38d406c8043041602346ef80b101de014c03a8e9107ea02a200cc0051c22021c71a80b501b225ac0238e49000a38440438e35016a03644b58567086218bc00c8095015a3a4433e883d0086082c6ac8d55003a00ac0cf8021034e08cc10c8fbb1c460bbc1168521181a09ac03780dd1169014e0438e350c4603bc078910e803b001470880871c6a02d406c896b0ace10c43178019012a3a44008880720b61cc433e80350086082c31180b9003a0764079805301ae1b8c55d8e79145201e41dc85ed0c0e029c60240f3810e38d4021820b0c4635646aa838d072a40ac03980f187c2013408f40538cfa20f40438e350416014c005817880a702b40028e1108620044403880f0cfa00d441e80871c6a02d406c820b01560c5491d8216803b021c71a80051c2202d406c896b0cfa159c218862f0e620064748809501720044403880f006a20f4021820b1ab2355413d81cd0842007406b80ab1bbe002c0188fbb00aa014c116932e81af03bc55d85831cf21fdc03c83e10a7102e6021820b1602074c378842113b2070a04ace910f32001470884310022201c40787310cfa00d441e80871c6a02d406c80430416355c6a9830b043603e41c9822d1c923eec10b800b033e068c177871903a60d4413d814d015602c471180f101e61b5c17a8815256500660438e35016a159c218862f000a384406c896b126a1cfc73c80ad1c92021c71a883d1ab20fd40f1867f1d2d001641e8567010e38d405a820b086200147488e49003202b410d930915f216740cf862f0c563eec39b867d045a03e474c40198ace001474880b508621cfc00c862e808f1a1474c40198b3a16a40dc8e78800b20f404a8e2310ca021c71a80b501b2082c6ac8d5500320adc15a80d71c92011c05c93271d2602b41788005042e0424083822d1d32056445a85790f0e0e0467c9065159d035e2818e931c9202e604a8e23010e38d405a80d90416011c99380b90159006641e80951c46021c71a80b501b203dc00c814f0a0602b47498e49017304ac1788004816b18447244019907a025471180871c6a00640238e48803303dc0a780ad107a025471188650ace021c71a80d9041610c46ac8d571aa63554724901d05e2001492f82190212041c749800b0346069474c815b02ba15e408684ff0a0203f400c902b05860a3442d91110d52167439e862e8033021c71a80430862188c05a8031221e02e41f080d7003103f60c38a4681ef20f404a8e2310ca021c71a80d9041639243088047264e02b480e82f1000a497c08481071d263a642bc818716fd011e1058d591aaa067c0d48219008e03da04ac0871c6a010c6ac8d5500fa14240a58f29012a36ec72482ef01fa40ac3088173043103666ac8d55027204a409e813f1c22388c0568e910a12086c0a44087820a021c73c816d006e10c46ac8d55101621ec008807f207238440928129027e11ec06c8e231d2224842848dba820b20bc2b380871cf201e42d88037086208c472440a3919a4484708808d0016010407f8206810f021c55d8e90810f05b401b8431027e48bc40588090ace20f48208171015a1cfc7d880871d2610340c68e97036a3a6408280a308f6100c9819216836b263c0e88e48831b04fc218825a82f348ec7dd4171806e04fc91788092082202c2b384310b56085474c83931c9216ac01b813f245e202c2b3843100463a5c4049041042a3a64347930c82db188c0b4c3e1009a0fd473c415f87c63a12093ce231db6384208fcabb1cf1046e1f78faf0002400c30a83a3100a19e47498009225d038605f8ff2818b072c062883d101612447c2842b00223b6c76540c59eb6068430a8e5b00a2072c23d83230616040c7e381db05de3ca476584bd018a12447c240c58272396c6d183a30856150c04e80110b4e16cc1f08805101a47ac7ad8f911b4e3e640d091191f8e0824070822f02e100164128823107a20240029196815338442408e78812f095478f81271dd900f605f8797007a19f475e403d92de031402e803d0eee397c0548e1f02da2aec72b83a30b0a111c04b8e610c1e10a495082631c11025e04b86931cb20f8c23a40a99576395c0b581c104da333c7388e61012e02a472c859d023500f6062805d1cbe111c0b5803d03822aec1368e57199e047c04b8e711cc1047e3298e590baa07741f18e610d264adc054403d818a017470f816d1cbe057c22386531576395c1d1803d17da2f743498e610c1e10a42d483e325422f9c72c82731c1100f655d8e571cbe057c27e8585023e382401e88cd1042207c40788ab0aa2128c4ae8e5902d21394276847b01de21aa0b4c7cf07c62f6a08fc585092a47c43e78bcf241e104c45040c59cbe111c21a86530f321de42c08571018a05b470f815f02f22f8c704849503e503162c0843504da382409c80c521921e5486d878f25a24ba415386ad036a0a6412140c5975605341ce812f199902fe05f8e5d1f2e36b46fd8f8702d60fdc02792e300863b3479881390856031412d8fa2818b3e5c72e816b1b5a013c0218f3107ee4b8c7668dfb1f0e273c227807b0ca610dc6e791e708ce05a402e85af1f42111c3bc81791e0a) (ReplayFast.packedGroup 6 0x2413b8f9d1f223c0c1f18f0f1f3200ec7ad400f800a00246d48013015a003c21e80190926122485c80fb007210ac00280d1000211ec03d800902ce09e487d859d019e014c1dc845510e63e747ad8f991f222474781400f8032122411090b9000a03440048509029a0c8c04d857502ea003c0eb8fc31bfe423a00ac1bd0029015e0e2809280030014004800108b6230404c80fb008f01141fa80ea8027004c0238057003212540258005001204f46d4804301a2006423d807b00c211640d8825701f5018600280091d960014004804b1f32018407d842b074600047ce8447087a04f46d480d1003211ec7ad8615013a4a847818489092643ec0f6845507c63e42030c4910031012e00280191182124407d40478096006424c801908f6001400480fb07462304000813d01c23e747ad8039013a05dc1f083e3008d012e0098057000a0c2c09e8157009603ec4608001002a0382025c043000a002400c830b1bf242e41138da900961a7c32f83f516da2dac2f68b628097010c068807b00a20024185845b0e9223b41dd826f009602f45b08b7106222d7a02bc00500123cba029c07b0239004e02b8013092a0062009c16b027a015c185801300a60542009c005061606b40048223000a002455d80fb11820c2c0d68019133a124c244847b16ba09fc6bb90fb0a8616740094057800a002409e806100ae3e5a030c01908f600140288081121a050407d4057803211ec0a38809208237f4403880f002a006423d800500a2011441c83f5079e03bc0c58d7702223bba029c13d000a002476d805304fe3b2a029c1ad0616088c00c8493053a2d742978c330332061c0ce8b2d178e30c40b18a3c802b005400240479f3233a47c84015808e03ec0048ecb002a3e640e48f5a802b492c00a4047808e03ea00ac0fb002a011e00280090356230200ac0151c46002478140158a2a194c04b80fb002a11ec02380050012014c7cc8faf1f220f8c0c14053800a00247654047884e430401fc8a7101a2962018c42d08fd006600c800500120054000803e802b00140048f5b0032001400480151f0a3e741d188c1085600e430a80471f3200c40e58f030252446a018c0050012011c7ce8015000a002400c8f85118210ac1d186151f3200e4056813d00fe2014223885509e2456c018805c808f001400c80091f0a00e4215805108b2011c056813d00fe202c402883d202e014c9268f0280a7084c8948132808f0054002801900123e14460843d047100c60ba800e802b005400c882b0043038400ec00500a200247c28f9d027e00e430a807f1016201441e83f922323e6411684591f5e022c7c881590b2a007200ac0e1000a002400c882b02d63e147978f9d027e0e8c460861500623c0c07180ad00763e6422381c9002a1644765873105de4ad414780ff116e11cc010403b89ee18541d18005001236a40b5805108b23ebc7c88445041221544098827113e018453488ed1d9603fc0474031800a00247ce861500323e1401c83a301c204fc4158051020600c4056817700fe3e6400e880b02fe062441e81c68063001400c80091f0a3e7479780e100a248f476581c9249a3e62013d24b00090086002800900a236a4047401d800a00247cc81651e0500660028839008a00241fa80ed0781004600280091b51001672d8d591aae354c6aa80051d2a000474b8011008a10ec060819304a22bd455d83f521721c4c2ce8e1104023a447bb83c11c6a10bc23d80a5015a06fc74c85731c9218540d09003026a202c4028809105e20f412f9041036e08648528523050208bc087401180323a4409f8e79002238d42d7824d07c605bc74240199cf2004471a85af0856001474a80011d2e006400e80ad20a609342a1880b100a0f841f1847b105e221c80b8e8500ae114474980a31c463b6c2848e1122b6036c74c86090c0e0e143bc85710f8900760028e951cf2004471a8019087a16bc0008e971ab2355406a87691d32007470880211c46009c5538e9300571de422385710469009e73c85af078900861e281ca803b35646aa80051d2a004406a8e990ed2087c00c843d00023a5c24a814f02aa162c553921f1d0a48ac749878f0baa07fa00cc1390252049a008ce7901b200442ce802507c6158c7424011802238440028e95043a082c0008e971ab2355458081d51c92171c00c8e91084a24a40f78c1907de3a142ea80c317f5006621580051d2a000474b92730236057a008c42b01b200e403f880720b6201443f880b107a001474a821d04160e8c0008e971aa6004404e81e508f616742d0817b160202b4724819f0c2a3ce410c8e2305e601a4748906915fa00ec742401187c62bf474240058862021c71a80d9000a202c03f8011007239e2008c0871c6a00144058431002203a47084005810e38d405a80d90416001470880190b3a00745579111043610842d48e7915760fd40ab8064803b00c40438e35000a00642ce8e491c2210c400888092082201c4078035107a159c05a80d904160074015819f004e06a410c82ef004221ac0368e2304f6075410d80ad062a41bc02980471cf22d4c03c40538a2a14a40ab9148808f0ec42ce8e91094a478c29080b30a6617ec2f18c22806300642ce847b005e253473c4021810e38d4021820b0c4603bc0b48074803b021c71a8005003216747248e110862)))) (q (q (ReplayFast.packedGroup 6 0x113400c88311cb9006600980ff008200140248e7b1cba37540f58e8680270014009802b0032014c00e8e7b03ce397200ec02b0032004c002805307ee15ec0f08faf1d0e375472e4019803200740318012803b001400e86991c12001400e80130afe112c5498013000a007434c8e571f5e39840a280050d1a009c9658e8c804f0514738401d803a009c0098029006a24d401787371f5e3a2c6ea8e60806b00dc73f4029805200bc01a80611cfd00d62b9888b0b520f8c7d78e8a805f3aac2d48e828053051433e80290ae63aac74181430806039a014c14504ca39fc0308e82804f004c7068faf1c1e3754704401d8026073c002401980260f440024013802600bc73e8029004e007473b8443074a13cc706842f006a051401e80191cfd00f68d18004805f00a4013801d000a0e8c2138039005e0fdc101803d149600fc1f18e8a807f009c00e80290746109c01c802f007a00141fb824909e600fc02e856d017500fe0a2800507ee13cc348846b0ad604c201ec00507ee080c2798e0f1c2e110c09f81851c0d00be0138e15028a00e400e800507ee080c1248ea31d4e397c39b8573005e3932014c01d000a0fac1018029000a0fac013801d002600f4124805d1cbe395c0a284f31cc215b4098403d9c1200a60b580130052007201bc7371d0500a600283eb0d2211341eb802b1b92257479d886909720e848e79229261e103488584c7002e303c10788e7181208ec33b83790246054c94a8b8d175e180c5d84027800a009c1f5801d0406004c0158e7b1c26001474e85a91cba04e41308ea10d0a0a0a013c013005639ec00e8e87000a0fdc101802b1c263a741f1914e803b00ac0298027002605ac00e8029006e00141308e831d0200b473f860f0d0204da016c00504c23a0c1fb8e811a9a10dc34b8dc9031e20c473b8e31082a034c0168e66806f13cc2b780ba80530074013801302d6383400282611c360fdc70c8d3f005210dc0c788310d2e372470284151c1e034c705802d81ca087c3c790d7005a47ca014c2691c2d00760138013005200dc7068e191c2e111c307801c806f395c0a28e6100f2398a014c0270026382472b800507ee0514217843709e61204008803f0a45009e009816b00563a6c70a8e5f1d4a05140028e7d09020984753802700ae3a8a013ce7d1ac200140c78e390b5e24d473e401382d600ac00280131d36358470a83f100523a940cd8ae508f6167409d842f1cbe0984753806b1d46438406090cf1c72009c0528b2a8053004c00283f1086621a472f4013805600a40098037005600f201bc00501423a1a009c02902d6001400980a11c1e04ec002819b09162b942ce847b1aa23a341f98dfd114a221c72c82611d1e1a0c3bc806b015e3a2c73480c1032a009a014c02b005200dc01ece5d0ce6001201bc029002700f423d800507e210cc4348013010100a601e816b005100462b5801108c900a623d802b0052014c1d2842f1bfa227c42480371d52184472840379bfa227c21791bb20d2393a014c00508660fc402283c3092e11ec1e4802b0b6a16fc2ec805309e600dc71e8e051a8600d4867856f1c5a1a5c03e82610c9a017c0144037885e11ec01b813f251a37f201ec19b000900ae55d803d1c12001401e802b0b02021c70a843507ee0984231886908ca386c33e8697233e386422087791c2e0774707403d8056001421a858100aa00f41fb8869233e04e402683e31d1639c4746403d800a0fdc28a823700790156002851500aa022c1fb803d800a00f4731408ba602001202ac247000900ae0158e7f000a16041fb846b0d2e395a015ce0d010e022c73e80050b0204e47408b351c62395c1308f3b26723a0c73b80550ae207e401585d50bbe399c710814d1749022e11b8004810f237c00240819cb601248018e0880fb10bc28a821f021646ca03cc4470c1e10c401c90e7049501d615584710e8d00be308922f101620242b39041005d01be129884280db111c138406980f6113c064402f885a07c4017862e80cb10dc4fa406395120012030c20d1c89014e05f8e9e808f184497a403b889e0c72014cd691ad60fc487080491c7e386c0cd8ae501822aec23d90cf0b3a3a8421780a513160174013c4370d2e0392010c83b1b7a077a00ec13f14b220341254019830a3912008c011089e00642b78e5f0022113c00c856f0ae609847534011803200442b78f98803311642258004802b0df4014401180120012007c6c32401000600a8027001e000400c847b000a002400888c101f62aec24c80e11eee0804217807f1f32004e40490411bf9004600a800f0002004c056801101f610ac00280091f3a3cbc7ad80c50041004600a8001003211ec002800910722aec070842f0022045422a8f991eb63e446fe889f1f3a1854424401580020054070801d157603ec00c8495000a00242158f031d9629947cc401d800200540708005157603ec460843d003201ec22c857500a6140c0c08619134e05ac5764015801e0014004816b1e0600547cc8459008e00140048001001e3cbc217801d1eb500560028009085e000400c847b211a001c0488ecb0082126407d827704ea3e42007c005001e230407d83f50086034400480eb000a003c004845900c5003e0008013015a42e400780e1002a42e4007800101c204fc07d80390856010c00c847b000a) (ReplayFast.packedGroup 6 0xb607f8041006d00460068001006a012401d815702a6044c017800d00021e64001802d18fe0fdc6298049007200fc64b87bd1926117c03486350cce004201fc4e115c201da017c16b0e420d5437f8045053500b60ce8c528007000c00080350f32004e02382e30062466a001c00107ee00b4001801324ee0002016c00d0006004c37f800102d600d401682e9009200ec04783f7007e054c94a8b6d0f562d82009cbd3018d000e00087990006004c017874300961e9c00680271b2e00bc6428c5f02d600d4024808d0076013428e87030bce322a026c02f032e2cca025c00d000600040138799005e1d0c6cb8013188a313c2fe8c48805f00b40b586ff05d2011402640138f3211840098c470f4a1e7c6278ae118a1004e3d087ad0f4e31f44638c7a800700041fb80130f5a1e8400080770f32000c17584e10b3631f2001c00d0f4e1eb401a879918be1d0c63d845f0006021426a8aa318d60ecc6424013801a000401a80770eee1e645f98c4500261d0c62787a520c2117c0428aa30c023122009c001006a3114024803b011a05ac01781f50bea312a006c00d0026012a010c021000500360278581001a160c03c404f800210f404440259fea009401b807700862e12006c43d001a0002023c09d00a900c604e8030801f463c03e800f0479011601a8049011a0fdc021803d0075006603480190cce01f201fc049008200ec03f803d8066147401b4011882a0042017c6ff005d00de024807080670124039403185c20152010c5a90b5e0112006c0352661002e8eb92610079000e0018007804e0002001c0fb0006004c030400381f600cc001809300a1000e019802101f600fc0ac803700ae04b427b800300b61114018807b086e001c2a980690c1a10bc006400781f60084019803f006e015c27b800300b600c403d8437202e05648da800710fe127404540038042405c0198159006e015c8da8003001604b407d804f00ba081403d8095008e014a027c0330042412c07d803500ca01bc03d822d1f76014a01fc08101f500ce03180fb0102056409f842f00422214035816b07ee013c021803f01320174036805f00b6229c4068032813303ec01a8dcb049201ec12d805a80bf13cc0108885016e01b403d820300b5008607d8035004201742c3805f0ffa01ea044c3f70115017e21680fb00be016c035816b027e096c0278043007d008602f889f01f61e64044807b035e015c010806309e602da044c0fb086e022499b80628113017c02d80fb006a1a0c2b984f30ef20124044861500a5017e402803380d603ec0b580a307ee013c02f8203006604ec917807a803300d404c8018800b492c00240198032093c002406980d20012051c28b0009004600881fc81430064882404f809e001204fc8c90009027604f8004813740cc002409981be001202ec01900b9025e11f8004812b00646c640939a8e0012048c8ed0009023e7568004811b4894002408ba3560012044c6610009021e00c91f4810b00440664081939e001203fd051000901f600c869c80f700647c54079803205d2035c0191b3d018e00c8f8880c300647c3405f80323b2202dc0191f19016600c824480af0064780405580320e7a029c0191eb1014600c8f82809b0064108404980a20012022c0191e6500fe00c8f2c807b0224002403b810a001201cc46d000900de0b28004806b113c002402787e6009a017c2eb0a0d00b6002805b03d211b200ac011000a097400a80888057096401587b10f4a1efc66f402b80561eb43dc8d3a8057336c3cf8cdc805300641124027800a0114028843303360a1c8d540258556448a010c0050af60082011c119022d0076002805902c20212004c005001200142bd803b000a008c438801d039e15ec0b592950742273c912933707ee270c012851d03d2084416d82e10e8e0ba4257855d09de2efc0fb925b0fe205f40978240804b0fdc1128025168e18045b14025844a2da2011c1532372001200ec0050af605ac02889cf244a4cdc02183f7138646c200cc0090009004e3cb8004802301ec002c013000a012401580110c460074889858b00323a046ea8e8c803300642168013000a0124011803504b638c2011c019085a188c01c8dd51c6604fc011401d804e00ac00880050032004c0248e5700ba398c01c87370d0a183c09f89728023007400c842f000a00ac00980490022395c01c813f00fe20140318e631cbe0fe47204011800a10dc00c802b07ee004c07f8041004e01240b5869707a2444c6e480771b2600440fd9007006a00940168e7c804b00e4217801300fe202c4038809105e416c820802908f6032c13d8929116200940d983e31c6500760098005009239842c5801c805700f40158e61006e00bc34285a900321cdc01c8427027e2a6c31440378056009c02e402f8056004c00280491cad00ae01e8027002600140248691005639fc7418685006a389c0174035827e0062017c013000a1a448898019002600140248027006a14541d08d2b175e1dc41a48c828057004c0028027003201246ea83d12226162c74491cf1d163a3c09f822880530ed429183e309e63a22013c027000a161c1fb826108d61a4c7304027800a098400980050092010407f83f703d6092403b81fb1cae39643058e62803b39fc6ea8e8a80330064009826300090066002805307ee)) (q (ReplayFast.packedGroup 4 0x2e0058002802f012400c400f8092005a005c015001d00060058000801f003c000400d801a0002008c0110001009e0468000803b0fdc000401380260072011c2490001007e0b589008037481400040038006017200cc0130121001e00383a0802f004c01d40158b0e0002009c0350001003e21b8693013d003600683f708d60234013919b170a0ba400784ef245a01d2008c00d02d6009c2c383f7008a1aac35c84a10035000e000800300170fdc0164003800600040b580350f32002c0048049011a0fdc01d80910022005c009804500860af437f8033006e00ac07a81bb002a117c00c4017808e00c411540158092019c0118ff4802700040018035009202441fb808d005210dc101808901360164050863d03ea01dc2708c18802305ac01a8701002a011421b802880171e640008011086e002c001816b002500463cc8001000605ac008863f0016004e0228028802300041fb809a8017003435586b50ed5002600680090001000e00080350f32004c0068001006a012401d87990122000c00f8701007205ac01383f7008a00b401e8009002e00544ac800b24a21e4c21b866d17de0044017815316c2471c1a88086805f003401e8017005a048404b81570202454c1a64011801a04940414003800600445b9819118a5004600083f70022) (q (ReplayFast.packedGroup 2 0x1c0028c808013000c0058028800300040018027170a004a003c001002e002400f80268003040400040058006002c00340018006002c0028015001e00040064003800200440014015803a008c0014013803a006c001400f802a000a004c013001100160028009802e009c0078003003a000400d80090049) (ReplayFast.packedGroup 1 0x18009000a001c2fa80008007002c0018020800b001400e8c5a800300040028bf8800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34623 : (runProg 6 (evenMask 217) (s34623,get4 s34623 0) p34623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h22 h52 h68 h70 h80 h85 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u7 := (R u16 (R u8 (R u6 Z355 6) 8) 16)
  have u24 := (R u16 (R u8 (R u6 Z367 6) 8) 16)
  have u40 := (R u16 (R u8 (R u6 Z368 6) 8) 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s34623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1010 u4 4) u24 24),Z4380,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u37 Z1880 37),(R Z5326 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2663 52),Z6662,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z346,Z3645,Z346,Z346⟩,⟨Z1327,Z4556,Z1327,Z1327⟩,⟨Z2135,(R Z5494 u22 22),Z2135,Z2135⟩,⟨Z2861,(R Z7135 u7 7),Z2861,Z2861⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3885,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1494 u85 85),Z4690,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2296 37),Z5785,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7333 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4218,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1603,Z5135,Z1603,Z1603⟩,⟨(R u108 Z2472 108),Z6362,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3239,(R Z7640 u24 24),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z4442,Z1139,Z1139⟩,⟨(R u101 Z1903 101),Z5409,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2748 u85 85),(R Z7058 u7 7),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z459,Z3745,Z459,Z459⟩,⟨(R u27 Z1372 27),Z4592,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2168,Z5591,Z2168,Z2168⟩,⟨(R Z2910 u116 116),(R Z7162 u7 7),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z669,Z4094,Z669,Z669⟩,⟨(R Z1521 u22 22),Z4726,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2350,Z5851,Z2350,Z2350⟩,⟨(R u121 Z3137 121),(R Z7374 u40 40),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4256 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1658 u80 80),Z5171,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2544 52),(R Z6458 u24 24),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3268,(R Z7673 u24 24),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3536,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1194,Z4476,Z1194,Z1194⟩,⟨Z1958,(R Z5452 u22 22),Z1958,Z1958⟩,⟨Z2796,(R (R (R Z7095 u7 7) u24 24) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,⟨(R u91 Z1393 91),Z4624,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2252 108),Z5715,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2941 121),(R Z7218 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4126,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1542,Z5066,Z1542,Z1542⟩,⟨Z2382,(R Z6106 u7 7),Z2382,Z2382⟩,⟨Z3180,Z7525,Z3180,Z3180⟩⟩,⟨⟨Z914,Z4296,Z914,Z914⟩,⟨Z1760,Z5190,Z1760,Z1760⟩,⟨Z2587,Z6516,Z2587,Z2587⟩,⟨Z3284,(R Z7710 u40 40),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1245,Z4522,Z1245,Z1245⟩,⟨Z2054,(R Z5471 u22 22),Z2054,Z2054⟩,⟨Z2830,(R (R Z7115 u7 7) u24 24),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z548 91),Z3862,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),Z4658,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2268 108),Z5754,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2973 121),Z7251,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,Z4170,Z761,Z761⟩,⟨(R u27 Z1564 27),(R Z5091 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,(R Z6152 u7 7),Z2430,Z2430⟩,⟨Z3200,(R (R Z7589 u40 40) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u27 Z941 27),(R Z4342 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,Z5294,Z1818,Z1818⟩,⟨Z2646,Z6564,Z2646,Z2646⟩,⟨Z3305,Z7760,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1026,Z4400,Z1026,Z1026⟩,⟨(R u101 Z1890 101),Z5367,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2667 52),(R (R Z7041 u7 7) u24 24),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3668,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1344,Z4566,Z1344,Z1344⟩,⟨(R u108 Z2144 108),(R Z5499 u22 22),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2888,(R Z7140 u7 7),Z2888,Z2888⟩⟩,⟨⟨(R Z640 u5 5),Z4054,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z4700,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2311 101),Z5809,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3075 u44 44),(R Z7341 u24 24),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z787 16),Z4228,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1634,Z5147,Z1634,Z1634⟩,⟨(R Z2485 u80 80),(R Z6372 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3251,(R Z7647 u24 24),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4450,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1911 37),(R Z5425 u22 22),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2775 u22 22),(R Z7067 u7 7),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z478,Z3750,Z478,Z478⟩,⟨(R u91 Z1380 91),Z4600,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z5616,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2929 57),(R Z7170 u7 7),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4102,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1528,(R Z4906 u22 22),Z1528,Z1528⟩,⟨Z2354,Z5857,Z2354,Z2354⟩,⟨(R u121 Z3144 121),(R (R Z7493 u40 40) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4270,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5176,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2553 52),(R (R Z6464 u24 24) u40 40),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3272,(R Z7681 u24 24),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1198 u85 85),Z4488,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1985 101),(R Z5458 u22 22),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2801,(R (R (R Z7099 u7 7) u40 40) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z507,Z3824,Z507,Z507⟩,⟨(R u27 Z1397 27),Z4632,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2256 108),Z5735,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2945 121),(R Z7228 u24 24),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,⟨Z1546,Z5074,Z1546,Z1546⟩,⟨Z2392,(R Z6128 u7 7),Z2392,Z2392⟩,⟨Z3184,Z7533,Z3184,Z3184⟩⟩,⟨⟨Z924,Z4304,Z924,Z924⟩,⟨Z1765,(R Z5212 u22 22),Z1765,Z1765⟩,⟨(R Z2591 u116 116),Z6532,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3292,(R Z7733 u40 40),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3614,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1251 u72 72),Z4530,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2061 u72 72),(R Z5477 u22 22),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2837,(R Z7119 u7 7),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z4666,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2272 108),Z5769,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2977 121),Z7262,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4180,Z770,Z770⟩,⟨(R u27 Z1571 27),(R Z5096 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R Z6166 u7 7),Z2434,Z2434⟩,⟨Z3204,(R Z7599 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z967 91),(R Z4350 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u68 Z1848 68),Z5305,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2651 52),(R Z6572 u40 40),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3309,(R Z7770 u40 40),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1037 u116 116),Z4416,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1894 101),Z5379,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2710 37),(R (R Z7045 u7 7) u40 40),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3710,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1351,Z4576,Z1351,Z1351⟩,⟨(R u108 Z2154 108),(R Z5504 u22 22),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2895,(R (R Z7146 u7 7) u40 40),Z2895,Z2895⟩⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,⟨Z1504,Z4710,Z1504,Z1504⟩,⟨(R u101 Z2320 101),Z5829,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3100 u116 116),Z7347,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4238,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1645,Z5153,Z1645,Z1645⟩,⟨Z2511,(R Z6410 u85 85),Z2511,Z2511⟩,⟨Z3259,(R (R Z7652 u24 24) u40 40),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),Z4458,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z5432 u22 22),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R Z2779 u22 22),(R Z7085 u7 7),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R u91 Z1384 91),Z4608,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z5659,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2933 121),(R Z7180 u40 40),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z678,Z4110,Z678,Z678⟩,⟨Z1534,(R Z4960 u22 22),Z1534,Z1534⟩,⟨Z2371,Z5865,Z2371,Z2371⟩,⟨Z3158,(R Z7506 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R Z904 u22 22),Z4280,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1712,Z5180,Z1712,Z1712⟩,⟨Z2560,(R Z6476 u24 24),Z2560,Z2560⟩,⟨Z3276,Z7691,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3570,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1229,Z4502,Z1229,Z1229⟩,⟨(R u101 Z1995 101),(R Z5462 u22 22),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2805,(R (R Z7105 u7 7) u85 85),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z4640,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),Z5739,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2949 57),(R Z7237 u24 24),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4150,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1550,Z5082,Z1550,Z1550⟩,⟨Z2408,(R Z6136 u7 7),Z2408,Z2408⟩,⟨Z3192,(R Z7543 u40 40),Z3192,Z3192⟩⟩,⟨⟨Z929,Z4312,Z929,Z929⟩,⟨Z1799,(R Z5216 u22 22),Z1799,Z1799⟩,⟨(R u52 Z2595 52),(R Z6538 u40 40),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3297,Z7740,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3620,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4538,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),(R Z5481 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,(R Z7125 u7 7),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z566 16),Z3876,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1455,Z4674,Z1455,Z1455⟩,⟨Z2276,Z5774,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R Z7269 u40 40),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4188,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1585 91),(R Z5100 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u16 Z2445 16),Z6194,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3208,(R (R Z7609 u40 40) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z977 91),(R Z4358 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1855 108),(R Z5315 u22 22),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2655 52),Z6600,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3313,Z7794,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1067 u5 5) u22 22),Z4428,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u101 Z1898 101),Z5403,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),(R Z7051 u7 7),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3718,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1356,Z4584,Z1356,Z1356⟩,⟨(R u108 Z2158 108),(R Z5508 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2905,(R (R Z7151 u7 7) u40 40),Z2905,Z2905⟩⟩,⟨⟨Z657,Z4084,Z657,Z657⟩,⟨Z1512,Z4718,Z1512,Z1512⟩,⟨Z2342,Z5847,Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7356,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4246,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1654,Z5160,Z1654,Z1654⟩,⟨(R u121 Z2529 121),(R Z6450 u24 24),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,(R (R Z7662 u24 24) u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1182,Z4466,Z1182,Z1182⟩,⟨(R u101 Z1936 101),(R Z5444 u22 22),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2790,(R Z7090 u7 7),Z2790,Z2790⟩⟩,⟨⟨Z492,Z3813,Z492,Z492⟩,⟨(R u91 Z1389 91),Z4616,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),Z5695,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2937 121),Z7206,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4118,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1538,Z5011,Z1538,Z1538⟩,⟨Z2378,Z5871,Z2378,Z2378⟩,⟨Z3173,(R Z7514 u40 40),Z3173,Z3173⟩⟩,⟨⟨(R Z909 u22 22),Z4288,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1737,Z5184,Z1737,Z1737⟩,⟨Z2577,(R Z6492 u24 24),Z2577,Z2577⟩,⟨Z3280,Z7704,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,Z4514,Z1236,Z1236⟩,⟨(R u101 Z1999 101),(R Z5466 u22 22),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2815,(R (R Z7109 u7 7) u24 24),Z2815,Z2815⟩⟩,⟨⟨Z534,Z3858,Z534,Z534⟩,⟨(R u91 Z1421 91),Z4650,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2264 108),Z5749,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2953 57),Z7246,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,⟨(R u27 Z1554 27),Z5086,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R (R Z6140 u7 7) u40 40),Z2418,Z2418⟩,⟨Z3196,(R (R Z7568 u24 24) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z933,(R Z4326 u22 22),Z933,Z933⟩,⟨Z1813,Z5233,Z1813,Z1813⟩,⟨(R Z2641 u116 116),Z6552,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3301,(R Z7746 u40 40),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3637,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4546,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,(R Z5489 u22 22),Z2112,Z2112⟩,⟨Z2857,(R (R Z7129 u7 7) u40 40),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z595 108),Z3881,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1469,Z4682,Z1469,Z1469⟩,⟨(R u37 Z2287 37),Z5779,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7290,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4210,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1592 91),Z5114,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,Z6254,Z2464,Z2464⟩,⟨Z3219,(R Z7633 u24 24),Z3219,Z3219⟩⟩,⟨⟨Z985,(R Z4366 u22 22),Z985,Z985⟩,⟨(R u37 Z1873 37),(R Z5321 u22 22),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2659 52),(R Z6618 u40 40),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3326,(R Z7815 u40 40),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,Z4384,Z1016,Z1016⟩,⟨(R u37 Z1885 37),Z5338,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2664 52),Z6664,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3661,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1329,Z4560,Z1329,Z1329⟩,⟨(R Z2138 u44 44),(R Z5495 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u52 Z2864 52),(R Z7136 u7 7),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,⟨(R Z1495 u85 85),Z4692,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2304 101),Z5788,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7335 u24 24) u40 40),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4220,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,Z5137,Z1606,Z1606⟩,⟨(R u108 Z2473 108),Z6363,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3245,(R Z7643 u24 24),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4444,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1904 101),Z5410,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2753,(R (R Z7060 u7 7) u40 40),Z2753,Z2753⟩⟩,⟨⟨Z471,Z3746,Z471,Z471⟩,⟨(R u27 Z1377 27),Z4594,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z5601,Z2170,Z2170⟩,⟨(R Z2911 u116 116),(R Z7164 u7 7),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z670,Z4096,Z670,Z670⟩,⟨(R Z1524 u22 22),Z4728,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2351,Z5852,Z2351,Z2351⟩,⟨(R u121 Z3138 121),(R Z7375 u40 40),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4262,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5172,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2545 52),(R (R Z6461 u24 24) u40 40),(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3269,(R Z7675 u24 24),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3539,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1195 u85 85),Z4480,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1969 37),(R Z5453 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2797,(R (R Z7096 u7 7) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z501,Z3821,Z501,Z501⟩,⟨Z1394,Z4626,Z1394,Z1394⟩,⟨(R u108 Z2253 108),Z5716,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2942 121),(R (R Z7219 u40 40) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u6 Z688 6),Z4128,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1543,Z5071,Z1543,Z1543⟩,⟨Z2385,(R Z6116 u7 7),Z2385,Z2385⟩,⟨Z3181,Z7528,Z3181,Z3181⟩⟩,⟨⟨Z918,Z4298,Z918,Z918⟩,⟨Z1761,(R Z5193 u22 22),Z1761,Z1761⟩,⟨(R Z2588 u116 116),Z6526,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3288,(R Z7711 u40 40),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3596,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1248 u72 72),Z4524,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2058,(R Z5472 u22 22),Z2058,Z2058⟩,⟨Z2832,(R (R Z7116 u7 7) u24 24),Z2832,Z2832⟩⟩,⟨⟨(R u91 Z550 91),Z3863,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),Z4660,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),Z5759,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2974 121),Z7254,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,Z4174,Z764,Z764⟩,⟨(R u27 Z1565 27),(R Z5092 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R Z6158 u7 7),Z2431,Z2431⟩,⟨Z3201,(R Z7592 u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z945 27),(R Z4344 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1821 52),Z5297,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2648 52),Z6566,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3306,Z7762,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1027 68),Z4404,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1891 101),Z5376,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2670 52),(R Z7042 u7 7),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z352,Z3670,Z352,Z352⟩,⟨Z1345,Z4568,Z1345,Z1345⟩,⟨(R u108 Z2145 108),(R Z5500 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2889,(R Z7142 u7 7),Z2889,Z2889⟩⟩,⟨⟨(R Z642 u5 5),Z4056,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z4702,Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z5814,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3090 108),(R Z7342 u24 24),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4230,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1636,Z5150,Z1636,Z1636⟩,⟨Z2488,Z6390,Z2488,Z2488⟩,⟨Z3252,(R Z7649 u24 24),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u70 70),Z4452,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 (R u6 Z1912 6) 37),(R Z5428 u22 22),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨(R Z2776 u22 22),(R (R Z7082 u7 7) u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z480,Z3752,Z480,Z480⟩,⟨(R u91 Z1381 91),Z4602,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z5636,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2930 121),(R Z7171 u7 7),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4104,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1529,Z4947,Z1529,Z1529⟩,⟨Z2355,Z5858,Z2355,Z2355⟩,⟨(R u121 Z3149 121),(R Z7501 u24 24),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4272,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5177,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2554 52),(R Z6470 u24 24),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3273,(R Z7685 u24 24),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,Z4490,Z1199,Z1199⟩,⟨(R u101 Z1986 101),(R Z5459 u22 22),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2802,(R (R Z7101 u7 7) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,⟨(R u27 Z1398 27),Z4634,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2257 108),Z5736,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2946,(R (R Z7230 u24 24) u40 40),Z2946,Z2946⟩⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,⟨Z1547,Z5078,Z1547,Z1547⟩,⟨Z2394,(R Z6130 u7 7),Z2394,Z2394⟩,⟨Z3186,Z7536,Z3186,Z3186⟩⟩,⟨⟨Z926,Z4306,Z926,Z926⟩,⟨Z1773,(R Z5213 u22 22),Z1773,Z1773⟩,⟨Z2592,Z6534,Z2592,Z2592⟩,⟨Z3293,Z7735,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3615,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R Z1252 u72 72),Z4532,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2062 u72 72),(R Z5478 u22 22),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2839,(R (R Z7120 u7 7) u40 40),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z558 91),Z3873,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z4668,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2273 108),Z5770,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2978 121),Z7263,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4182,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1572 27),(R Z5097 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,(R Z6168 u7 7),Z2435,Z2435⟩,⟨Z3205,(R Z7602 u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z970 91),(R Z4352 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1849 108),Z5308,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2652 52),Z6584,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3310,(R Z7771 u40 40),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1063 u5 5) u22 22),Z4420,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u101 Z1895 101),Z5381,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2714 37),(R Z7047 u7 7),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3713,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z4578,Z1353,Z1353⟩,⟨(R u108 Z2155 108),(R Z5505 u22 22),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2899,(R (R Z7147 u7 7) u40 40),Z2899,Z2899⟩⟩,⟨⟨Z648,Z4076,Z648,Z648⟩,⟨Z1506,Z4712,Z1506,Z1506⟩,⟨(R u101 Z2322 101),Z5838,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7348,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4240,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1647,Z5154,Z1647,Z1647⟩,⟨(R u121 Z2516 121),(R Z6412 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R Z7654 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨(R (R Z1173 u7 7) u24 24),Z4460,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1932 101),(R Z5436 u22 22),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2780,(R Z7086 u7 7),Z2780,Z2780⟩⟩,⟨⟨Z485,Z3765,Z485,Z485⟩,⟨(R u91 Z1385 91),Z4610,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2200 108),Z5671,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2934 121),Z7182,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4112,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1535,(R Z4963 u22 22),Z1535,Z1535⟩,⟨Z2374,Z5866,Z2374,Z2374⟩,⟨Z3160,(R Z7509 u24 24),Z3160,Z3160⟩⟩,⟨⟨(R Z905 u22 22),Z4282,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1726,Z5181,Z1726,Z1726⟩,⟨Z2561,(R Z6482 u24 24),Z2561,Z2561⟩,⟨Z3277,Z7695,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3572,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1231,Z4504,Z1231,Z1231⟩,⟨(R u101 Z1996 101),(R Z5463 u22 22),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,(R (R Z7106 u7 7) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u27 Z522 27),Z3837,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z4642,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2261 108),Z5745,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2950 57),Z7238,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4152,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1551,Z5083,Z1551,Z1551⟩,⟨Z2412,(R (R Z6137 u7 7) u40 40),Z2412,Z2412⟩,⟨Z3193,(R Z7544 u40 40),Z3193,Z3193⟩⟩,⟨⟨Z930,(R Z4318 u22 22),Z930,Z930⟩,⟨Z1801,(R Z5217 u22 22),Z1801,Z1801⟩,⟨(R u52 Z2598 52),(R Z6539 u40 40),(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3298,(R Z7742 u40 40),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3632,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4540,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),(R Z5485 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2854,(R Z7126 u7 7),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z577 16),Z3878,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1456,Z4676,Z1456,Z1456⟩,⟨(R u37 Z2278 37),Z5775,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),(R Z7270 u40 40),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4194 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1586 91),(R Z5101 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2451 16),Z6196,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3209,(R (R Z7610 u40 40) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z979 91),(R Z4360 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u68 Z1857 68),(R Z5316 u22 22),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2656 52),(R Z6608 u40 40),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3314,(R Z7806 u40 40),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,Z4432,Z1132,Z1132⟩,⟨(R u101 Z1899 101),Z5404,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),(R Z7052 u7 7),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z4586,Z1357,Z1357⟩,⟨Z2160,Z5529,Z2160,Z2160⟩,⟨(R Z2906 u116 116),(R Z7158 u7 7),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z665,Z4088,Z665,Z665⟩,⟨Z1513,Z4720,Z1513,Z1513⟩,⟨Z2345,Z5848,Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7357,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z796 16),Z4248,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z5162,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2537,(R Z6452 u24 24),Z2537,Z2537⟩,⟨Z3265,(R (R Z7664 u24 24) u40 40),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1183,Z4468,Z1183,Z1183⟩,⟨(R u101 Z1937 101),(R Z5445 u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2791,(R Z7092 u7 7),Z2791,Z2791⟩⟩,⟨⟨Z496,Z3814,Z496,Z496⟩,⟨(R u91 Z1390 91),Z4618,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z5705,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z7207 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4120,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1539,Z5020,Z1539,Z1539⟩,⟨Z2379,Z5872,Z2379,Z2379⟩,⟨Z3174,Z7521,Z3174,Z3174⟩⟩,⟨⟨Z910,Z4290,Z910,Z910⟩,⟨Z1749,Z5185,Z1749,Z1749⟩,⟨Z2584,(R Z6502 u40 40),Z2584,Z2584⟩,⟨Z3281,(R Z7706 u40 40),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,Z4516,Z1238,Z1238⟩,⟨(R u101 Z2000 101),(R Z5467 u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2824,(R (R (R Z7110 u7 7) u24 24) u40 40),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z3859,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z4652,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),Z5750,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2954 57),Z7247,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4164,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1558 27),Z5087,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2424,(R Z6146 u7 7),Z2424,Z2424⟩,⟨Z3197,(R (R (R Z7570 u24 24) u40 40) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z934,(R Z4328 u22 22),Z934,Z934⟩,⟨Z1814,Z5273,Z1814,Z1814⟩,⟨(R Z2642 u116 116),Z6558,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3302,(R Z7747 u40 40),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3639,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,Z4548,Z1307,Z1307⟩,⟨Z2117,(R Z5491 u22 22),Z2117,Z2117⟩,⟨Z2858,(R Z7131 u7 7),Z2858,Z2858⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3882,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1470,Z4684,Z1470,Z1470⟩,⟨(R u37 Z2290 37),Z5780,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7312 u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4212,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1596 91),Z5116,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2466 108),(R Z6264 u40 40),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3232,(R (R Z7635 u24 24) u40 40),Z3232,Z3232⟩⟩,⟨⟨Z989,(R Z4368 u22 22),Z989,Z989⟩,⟨(R u37 Z1875 37),(R Z5322 u22 22),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2660 52),(R Z6620 u40 40),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3327,Z7840,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1018 68),Z4396,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5347,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u52 Z2665 52),(R Z7039 u7 7),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3663,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1330,Z4562,Z1330,Z1330⟩,⟨(R Z2140 u44 44),(R Z5496 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u52 Z2870 52),(R (R Z7137 u7 7) u40 40),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z621,Z3891,Z621,Z621⟩,⟨Z1496,Z4696,Z1496,Z1496⟩,⟨(R u101 Z2307 101),Z5796,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7337 u24 24),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4222,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1622 16),Z5143,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2475,Z6364,Z2475,Z2475⟩,⟨Z3246,(R (R Z7644 u24 24) u40 40),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4446,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1905,Z5412,Z1905,Z1905⟩,⟨Z2764,(R Z7062 u7 7),Z2764,Z2764⟩⟩,⟨⟨Z472,Z3747,Z472,Z472⟩,⟨(R u91 Z1378 91),Z4596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,Z5604,Z2181,Z2181⟩,⟨(R u57 Z2915 57),(R Z7165 u7 7),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,⟨(R Z1526 u22 22),Z4730,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2352,Z5853,Z2352,Z2352⟩,⟨(R u121 Z3142 121),Z7385,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4264,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5173,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2548,(R (R Z6462 u24 24) u40 40),Z2548,Z2548⟩,⟨Z3270,(R Z7676 u24 24),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1196 u85 85),Z4484,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5454 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2798,(R (R Z7097 u7 7) u85 85),Z2798,Z2798⟩⟩,⟨⟨Z504,Z3822,Z504,Z504⟩,⟨(R u27 Z1395 27),Z4628,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2254 108),Z5724,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2943 121),(R Z7224 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4130 u22 22),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1544,Z5072,Z1544,Z1544⟩,⟨Z2388,(R (R Z6122 u7 7) u24 24),Z2388,Z2388⟩,⟨Z3182,Z7529,Z3182,Z3182⟩⟩,⟨⟨Z920,Z4300,Z920,Z920⟩,⟨Z1762,Z5202,Z1762,Z1762⟩,⟨(R Z2589 u116 116),Z6528,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3289,Z7720,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3603,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1249,Z4526,Z1249,Z1249⟩,⟨(R Z2059 u72 72),(R Z5473 u22 22),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2833,(R (R Z7117 u7 7) u24 24),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z554 91),Z3864,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z4662,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2270 108),Z5760,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2975 121),Z7255,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,Z4176,Z765,Z765⟩,⟨(R u27 Z1566 27),(R Z5093 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R Z6160 u7 7),Z2432,Z2432⟩,⟨Z3202,(R Z7595 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z954 27),(R Z4346 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1845,Z5300,Z1845,Z1845⟩,⟨(R u52 Z2649 52),Z6568,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3307,Z7766,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1029 68),Z4408,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1892 101),Z5377,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2700,(R Z7043 u7 7),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3707,Z406,Z406⟩,⟨Z1347,Z4572,Z1347,Z1347⟩,⟨Z2148,(R Z5501 u22 22),Z2148,Z2148⟩,⟨Z2893,(R Z7143 u7 7),Z2893,Z2893⟩⟩,⟨⟨(R Z643 u5 5),Z4058,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z4704,Z1501,Z1501⟩,⟨(R u101 Z2316 101),Z5816,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3094 108),Z7343,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z789 16),Z4232,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1641,Z5151,Z1641,Z1641⟩,⟨(R u57 Z2490 57),Z6392,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,(R Z7650 u24 24),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z4454,Z1148,Z1148⟩,⟨(R u37 Z1913 37),(R Z5430 u22 22),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2777 u22 22),(R (R Z7083 u7 7) u24 24),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z481,Z3754,Z481,Z481⟩,⟨(R u91 Z1382 91),Z4604,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),Z5646,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2931 121),Z7177,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4106,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1530,(R Z4953 u22 22),Z1530,Z1530⟩,⟨Z2367,Z5860,Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R Z7502 u24 24),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z883,Z4276,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5178,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2556 52),(R Z6472 u24 24),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3274,Z7688,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z88,Z88⟩,⟨(R Z1200 u85 85),Z4492,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),(R Z5460 u22 22),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2803,(R (R Z7102 u7 7) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨(R u27 Z1399 27),Z4636,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2258 108),Z5737,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2947 57),(R Z7232 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,Z4146,Z707,Z707⟩,⟨Z1548,Z5079,Z1548,Z1548⟩,⟨Z2401,(R Z6132 u7 7),Z2401,Z2401⟩,⟨Z3187,(R Z7540 u40 40),Z3187,Z3187⟩⟩,⟨⟨Z927,Z4308,Z927,Z927⟩,⟨Z1786,(R Z5214 u22 22),Z1786,Z1786⟩,⟨(R Z2593 u116 116),Z6536,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3294,Z7736,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3616,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1253 u72 72),Z4534,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2063 u72 72),(R Z5479 u22 22),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2841,(R Z7122 u7 7),Z2841,Z2841⟩⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,⟨Z1446,Z4670,Z1446,Z1446⟩,⟨(R u108 Z2274 108),Z5772,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2979 121),(R Z7266 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4184,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1580 91),(R Z5098 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,Z6172,Z2438,Z2438⟩,⟨Z3206,(R (R Z7606 u40 40) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z971 91),(R Z4354 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u68 Z1851 68),Z5309,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2653 52),Z6590,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3311,(R Z7773 u40 40),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1065 u5 5) u22 22),Z4424,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u101 Z1896 101),Z5388,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2716 37),(R Z7048 u7 7),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3715,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1354,Z4580,Z1354,Z1354⟩,⟨(R u108 Z2156 108),(R Z5506 u22 22),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2900,(R (R Z7149 u7 7) u40 40),Z2900,Z2900⟩⟩,⟨⟨Z654,Z4078,Z654,Z654⟩,⟨Z1507,Z4714,Z1507,Z1507⟩,⟨Z2329,Z5840,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7351,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4242,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1650,Z5156,Z1650,Z1650⟩,⟨(R u121 Z2523 121),(R (R Z6420 u40 40) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3262,(R Z7659 u24 24),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1180,Z4462,Z1180,Z1180⟩,⟨(R u101 Z1933 101),(R Z5441 u22 22),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2781,(R (R Z7087 u7 7) u40 40),Z2781,Z2781⟩⟩,⟨⟨Z486,Z3799,Z486,Z486⟩,⟨(R u91 Z1387 91),Z4612,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2201 108),Z5678,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),Z7185,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4114,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1536,Z5005,Z1536,Z1536⟩,⟨Z2376,Z5869,Z2376,Z2376⟩,⟨Z3161,(R Z7511 u24 24),Z3161,Z3161⟩⟩,⟨⟨(R Z906 u22 22),Z4284,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1734,Z5182,Z1734,Z1734⟩,⟨Z2573,(R Z6486 u24 24),Z2573,Z2573⟩,⟨Z3278,Z7696,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1232,Z4508,Z1232,Z1232⟩,⟨(R u101 Z1997 101),(R Z5464 u22 22),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2811,(R (R Z7107 u7 7) u24 24),Z2811,Z2811⟩⟩,⟨⟨(R u27 Z531 27),Z3841,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z4644,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),Z5747,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2951 57),(R Z7240 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4156,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1552,Z5084,Z1552,Z1552⟩,⟨Z2414,(R (R Z6138 u7 7) u40 40),Z2414,Z2414⟩,⟨Z3194,(R Z7545 u40 40),Z3194,Z3194⟩⟩,⟨⟨Z931,(R Z4320 u22 22),Z931,Z931⟩,⟨Z1811,(R Z5219 u22 22),Z1811,Z1811⟩,⟨(R u52 Z2600 52),(R Z6540 u40 40),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3299,(R Z7743 u40 40),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3633,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4542,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),(R Z5487 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2855,(R Z7127 u7 7),Z2855,Z2855⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3879,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1461,Z4678,Z1461,Z1461⟩,⟨(R u37 Z2281 37),Z5776,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2998,Z7278,Z2998,Z2998⟩⟩,⟨⟨Z776,(R Z4196 u22 22),Z776,Z776⟩,⟨(R u91 Z1590 91),Z5110,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),(R Z6202 u40 40),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3210,(R (R Z7611 u40 40) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z980 91),(R Z4362 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5317 u22 22),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2657 52),(R Z6610 u40 40),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3315,(R Z7809 u40 40),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z4436,Z1134,Z1134⟩,⟨(R u101 Z1901 101),Z5405,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),(R (R Z7055 u7 7) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3724,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1358,Z4587,Z1358,Z1358⟩,⟨Z2161,Z5550,Z2161,Z2161⟩,⟨(R Z2907 u116 116),(R Z7160 u7 7),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z666,Z4090,Z666,Z666⟩,⟨Z1516,Z4722,Z1516,Z1516⟩,⟨Z2346,Z5849,Z2346,Z2346⟩,⟨(R u121 Z3132 121),(R Z7362 u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4250,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1656 u80 80),Z5163,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2541,(R Z6454 u24 24),Z2541,Z2541⟩,⟨Z3266,(R (R Z7665 u24 24) u40 40),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,Z4470,Z1184,Z1184⟩,⟨(R u101 Z1939 101),(R Z5450 u22 22),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2792,(R Z7093 u7 7),Z2792,Z2792⟩⟩,⟨⟨Z497,Z3816,Z497,Z497⟩,⟨(R u91 Z1391 91),Z4620,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2250 108),Z5711,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2939 121),Z7209,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4122,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1540,Z5057,Z1540,Z1540⟩,⟨Z2380,(R Z6102 u7 7),Z2380,Z2380⟩,⟨Z3176,Z7522,Z3176,Z3176⟩⟩,⟨⟨Z911,Z4292,Z911,Z911⟩,⟨Z1750,Z5186,Z1750,Z1750⟩,⟨Z2585,(R Z6504 u40 40),Z2585,Z2585⟩,⟨Z3282,(R Z7707 u40 40),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1240,Z4518,Z1240,Z1240⟩,⟨Z2049,(R Z5468 u22 22),Z2049,Z2049⟩,⟨Z2827,(R (R Z7112 u7 7) u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z4654,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2266 108),Z5751,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2955 57),Z7248,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4166,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1559 27),(R Z5089 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,(R Z6148 u7 7),Z2427,Z2427⟩,⟨Z3198,(R (R Z7580 u40 40) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z935,(R Z4332 u22 22),Z935,Z935⟩,⟨Z1815,Z5276,Z1815,Z1815⟩,⟨(R Z2644 u116 116),Z6560,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3303,Z7756,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3641,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1319,Z4550,Z1319,Z1319⟩,⟨Z2122,(R Z5492 u22 22),Z2122,Z2122⟩,⟨Z2859,(R Z7132 u7 7),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z605 68),Z3883,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1477,Z4686,Z1477,Z1477⟩,⟨(R u37 Z2291 37),Z5782,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7324 u40 40) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z781 16),Z4214,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1597 91),Z5123,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2467 108),Z6276,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3233,(R Z7637 u24 24),Z3233,Z3233⟩⟩,⟨⟨(R u52 Z993 52),Z4372,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 Z1876 37),(R Z5323 u22 22),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2661 52),(R Z6624 u40 40),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1021 68),Z4398,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1889 101),Z5361,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2666 52),(R (R Z7040 u7 7) u85 85),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3666,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1331,Z4564,Z1331,Z1331⟩,⟨(R Z2141 u44 44),(R Z5498 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2887,(R Z7139 u7 7),Z2887,Z2887⟩⟩,⟨⟨(R Z639 u5 5),Z4052,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z4698,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2310 101),Z5805,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R Z7338 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4226,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1628 u24 24),Z5146,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u108 Z2478 108),(R Z6370 u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3247,(R Z7646 u24 24),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4448,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1910 37),Z5414,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2774,(R Z7065 u7 7),Z2774,Z2774⟩⟩,⟨⟨Z475,Z3749,Z475,Z475⟩,⟨(R u91 Z1379 91),Z4598,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,Z5607,Z2188,Z2188⟩,⟨(R u57 Z2924 57),(R Z7166 u7 7),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4100,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1527,Z4732,Z1527,Z1527⟩,⟨Z2353,Z5854,Z2353,Z2353⟩,⟨(R u121 Z3143 121),(R Z7491 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4266,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5175,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2551,(R (R Z6463 u24 24) u40 40),Z2551,Z2551⟩,⟨Z3271,(R Z7677 u24 24),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u85 85),Z4486,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),(R Z5457 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2800,(R (R Z7098 u7 7) u85 85),Z2800,Z2800⟩⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,⟨(R u27 Z1396 27),Z4630,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2255 108),Z5734,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2944 121),(R Z7227 u24 24),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u6 Z691 6),(R Z4132 u22 22),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1545,(R Z5073 u22 22),Z1545,Z1545⟩,⟨Z2389,(R Z6126 u7 7),Z2389,Z2389⟩,⟨Z3183,(R Z7531 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z922,Z4302,Z922,Z922⟩,⟨Z1763,(R Z5209 u22 22),Z1763,Z1763⟩,⟨(R Z2590 u116 116),Z6530,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3291,Z7722,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3613,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R Z1250 u72 72),Z4528,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2060 u72 72),(R Z5474 u22 22),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2836,(R Z7118 u7 7),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z555 91),Z3866,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z4664,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2271 108),Z5767,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2976 121),(R Z7257 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4178,Z768,Z768⟩,⟨(R u27 Z1570 27),(R Z5095 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,(R Z6162 u7 7),Z2433,Z2433⟩,⟨Z3203,(R (R Z7597 u40 40) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u91 Z964 91),(R Z4348 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1846 108),Z5302,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2650 52),(R Z6570 u40 40),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3308,Z7767,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1032 68),Z4412,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1893 101),Z5378,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2703 37),(R Z7044 u7 7),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3708,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z4574,Z1350,Z1350⟩,⟨Z2150,(R Z5503 u22 22),Z2150,Z2150⟩,⟨Z2894,(R Z7144 u7 7),Z2894,Z2894⟩⟩,⟨⟨Z645,Z4068,Z645,Z645⟩,⟨Z1503,Z4708,Z1503,Z1503⟩,⟨(R u101 Z2317 101),Z5819,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3097 108),(R Z7345 u40 40),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z790 16),Z4234,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1643,Z5152,Z1643,Z1643⟩,⟨(R u57 Z2493 57),(R (R Z6402 u24 24) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3258,(R Z7651 u24 24),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1163,Z4456,Z1163,Z1163⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z5431 u22 22),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R Z2778 u22 22),(R Z7084 u7 7),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z482,Z3756,Z482,Z482⟩,⟨(R u91 Z1383 91),Z4606,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),Z5656,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2932 121),Z7178,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4108,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1533,(R Z4956 u22 22),Z1533,Z1533⟩,⟨Z2368,Z5863,Z2368,Z2368⟩,⟨Z3155,(R (R Z7504 u24 24) u40 40),Z3155,Z3155⟩⟩,⟨⟨Z898,Z4278,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5179,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2557 52),(R Z6474 u24 24),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3275,(R Z7689 u40 40),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1228,Z4500,Z1228,Z1228⟩,⟨(R u101 Z1988 101),(R Z5461 u22 22),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2804,(R (R Z7104 u7 7) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,⟨(R u27 Z1400 27),Z4638,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2259 108),Z5738,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2948 57),(R Z7233 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z716,Z4148,Z716,Z716⟩,⟨Z1549,Z5081,Z1549,Z1549⟩,⟨Z2406,(R Z6134 u7 7),Z2406,Z2406⟩,⟨Z3188,(R Z7541 u40 40),Z3188,Z3188⟩⟩,⟨⟨Z928,Z4310,Z928,Z928⟩,⟨Z1788,(R Z5215 u22 22),Z1788,Z1788⟩,⟨Z2594,(R Z6537 u40 40),Z2594,Z2594⟩,⟨Z3295,Z7738,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3619,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4536,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2067 57),(R Z5480 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,(R Z7123 u7 7),Z2850,Z2850⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨Z1447,Z4672,Z1447,Z1447⟩,⟨(R u108 Z2275 108),Z5773,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2980 121),(R Z7267 u40 40),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4186,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1584 91),(R Z5099 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2439 16),(R Z6186 u24 24),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3207,(R (R Z7607 u40 40) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z973 91),(R Z4356 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5312,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2654 52),Z6598,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3312,(R Z7774 u40 40),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1066 u5 5) u22 22),Z4426,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u101 Z1897 101),Z5397,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2729 101),(R Z7050 u7 7),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z4582,Z1355,Z1355⟩,⟨(R u108 Z2157 108),(R Z5507 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2901,(R (R Z7150 u7 7) u40 40),Z2901,Z2901⟩⟩,⟨⟨Z656,Z4080,Z656,Z656⟩,⟨Z1510,Z4716,Z1510,Z1510⟩,⟨Z2341,Z5841,Z2341,Z2341⟩,⟨(R u57 Z3110 57),(R Z7354 u40 40),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4244,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1653 u80 80),Z5159,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2525 121),(R Z6432 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3263,(R (R Z7661 u24 24) u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1181,Z4464,Z1181,Z1181⟩,⟨(R u101 Z1934 101),(R Z5443 u22 22),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2783,(R Z7089 u7 7),Z2783,Z2783⟩⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨(R u91 Z1388 91),Z4614,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2203 108),Z5691,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2936 121),Z7205,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z681,Z4116,Z681,Z681⟩,⟨Z1537,Z5006,Z1537,Z1537⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨Z3172,Z7512,Z3172,Z3172⟩⟩,⟨⟨(R Z908 u22 22),Z4286,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1735,Z5183,Z1735,Z1735⟩,⟨Z2574,(R Z6490 u24 24),Z2574,Z2574⟩,⟨Z3279,(R Z7697 u40 40),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1234,Z4512,Z1234,Z1234⟩,⟨(R u101 Z1998 101),(R Z5465 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2813,(R (R Z7108 u7 7) u24 24),Z2813,Z2813⟩⟩,⟨⟨(R u27 Z532 27),Z3854,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1404 27),Z4646,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2263 108),Z5748,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2952 57),Z7242,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4160,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1553,Z5085,Z1553,Z1553⟩,⟨Z2415,(R (R Z6139 u7 7) u40 40),Z2415,Z2415⟩,⟨Z3195,Z7554,Z3195,Z3195⟩⟩,⟨⟨Z932,(R Z4324 u22 22),Z932,Z932⟩,⟨Z1812,(R Z5221 u22 22),Z1812,Z1812⟩,⟨Z2639,Z6546,Z2639,Z2639⟩,⟨Z3300,(R Z7745 u40 40),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3635,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4544,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2109 121),(R Z5488 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2856,(R Z7128 u7 7),Z2856,Z2856⟩⟩,⟨⟨(R u68 Z593 68),Z3880,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1467,Z4680,Z1467,Z1467⟩,⟨(R u37 Z2285 37),Z5778,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7280,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4204,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1591 91),Z5113,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,(R Z6204 u40 40),Z2463,Z2463⟩,⟨Z3211,(R Z7620 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z982 91),(R Z4364 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5318 u22 22),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 Z2658 52),(R Z6612 u40 40),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3316,(R Z7810 u40 40),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,Z4440,Z1136,Z1136⟩,⟨(R u101 Z1902 101),Z5408,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2740 101),(R (R Z7056 u7 7) u24 24),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z455,Z3742,Z455,Z455⟩,⟨(R u27 Z1365 27),Z4588,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2162,Z5584,Z2162,Z2162⟩,⟨(R Z2908 u116 116),(R Z7161 u7 7),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z668,Z4092,Z668,Z668⟩,⟨Z1519,Z4724,Z1519,Z1519⟩,⟨Z2348,Z5850,Z2348,Z2348⟩,⟨(R u121 Z3136 121),(R Z7371 u40 40),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z830,Z4252,Z830,Z830⟩,⟨(R Z1657 u80 80),Z5165,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2542 52),(R Z6456 u24 24),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3267,(R (R Z7666 u24 24) u40 40),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z4472,Z1193,Z1193⟩,⟨(R Z1957 u70 70),(R Z5451 u22 22),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2794,(R Z7094 u7 7),Z2794,Z2794⟩⟩,⟨⟨Z498,Z3817,Z498,Z498⟩,⟨(R u91 Z1392 91),Z4622,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2251 108),Z5712,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2940 121),Z7212,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),Z4124,(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1541,Z5065,Z1541,Z1541⟩,⟨Z2381,(R Z6104 u7 7),Z2381,Z2381⟩,⟨Z3178,(R Z7523 u40 40),Z3178,Z3178⟩⟩,⟨⟨Z913,Z4294,Z913,Z913⟩,⟨Z1759,Z5187,Z1759,Z1759⟩,⟨Z2586,Z6512,Z2586,Z2586⟩,⟨Z3283,(R Z7709 u40 40),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z4520,Z1242,Z1242⟩,⟨Z2051,(R Z5470 u22 22),Z2051,Z2051⟩,⟨Z2829,(R (R Z7113 u7 7) u24 24),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z546 91),Z3861,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),Z4656,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2267 108),Z5752,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2956 57),(R Z7249 u40 40),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4168,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1560 27),(R Z5090 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,(R Z6150 u7 7),Z2429,Z2429⟩,⟨Z3199,(R Z7588 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z936,(R Z4336 u22 22),Z936,Z936⟩,⟨Z1817,Z5283,Z1817,Z1817⟩,⟨(R Z2645 u116 116),Z6562,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3304,Z7757,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u22 22),Z3642,(R (R u6 (R Z272 u5 5) 6) u22 22),(R (R u6 (R Z272 u5 5) 6) u22 22)⟩,⟨Z1324,Z4552,Z1324,Z1324⟩,⟨Z2134,(R Z5493 u22 22),Z2134,Z2134⟩,⟨(R u52 Z2860 52),(R Z7134 u7 7),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3884,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1483,Z4688,Z1483,Z1483⟩,⟨(R u37 Z2294 37),Z5783,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7332 u24 24),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4216,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u91 Z1598 91),Z5131,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,(R Z6354 u24 24),Z2469,Z2469⟩,⟨Z3234,(R Z7638 u24 24),Z3234,Z3234⟩⟩,⟨⟨(R u52 Z1004 52),Z4378,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1879 37),(R Z5325 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2662 52),(R Z6628 u40 40),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34623 ok34623)
