import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s33281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 90170691190816) (lf 57349)) (node (lf 6912548903) (lf 1116987274916986924) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 9371810776238875213870) (lf 141300197744829) (lf 141300197744829)) (node (lf 1908841) (lf 720650713075810312) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3350935) (lf 990882084149723172) (lf 1138699)) (node (lf 59927477723149) (lf 1026927930309902400) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 9150548940839411433544) (lf 1794187) (lf 1794187)) (node (lf 17114718443) (lf 8707583855704349605900) (lf 17114718443) (lf 17114718443))) (node (node (lf 48930482233365) (lf 3482023) (lf 108864268189756) (lf 48930482233365)) (node (lf 103916265447589) (lf 1135043458626453624) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 999897532962947084) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443547861) (lf 738678302235164686) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 878297595452440606) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 8412724196293774934056) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 1062947930162167856) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 1062977062656868366) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1138823) (lf 3277077) (lf 8560081971703559094304) (lf 1138823)) (node (lf 89464347790445215167578120) (lf 1008913530592428078) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1630403) (lf 8486529190285791756334) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 6936768480020026228744) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044522893318) (lf 3260747) (lf 1062952873400696874) (lf 81605370723245044522893318)) (node (lf 8707709976289488437388) (lf 1135017070347386952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 9150611997831264501844) (lf 5302181903) (lf 5302181903)) (node (lf 1941737) (lf 8117360102938608271372) (lf 1941737) (lf 1941737))) (node (node (lf 720660063086346376) (lf 3416479) (lf 122059079008326) (lf 720660063086346376)) (node (lf 1515687) (lf 9150395792063801491480) (lf 1515687) (lf 1515687)) (node (lf 53332287234073) (lf 129754385448974) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950812216) (lf 90165859352590) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 35736342749209) (lf 1116979578335592478) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 8412499018511429255212) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738600517664) (lf 17181892736) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304358756543) (lf 108861583835156) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 990879885126467616) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 963877534721294388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 990866690986934280) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3293533) (lf 1062970465587003434) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1026938372113596502) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 9372063007504822370404) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 891789697939456012) (lf 2007267) (lf 2007267))) (node (node (lf 10805797005) (lf 774702708119928856) (lf 127558247841886) (lf 10805797005)) (node (lf 3825639449) (lf 8265096195010743402526) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 16577200160) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 999895880608120846) (lf 16980598971) (lf 16980598971))) (node (node (lf 15101075617) (lf 900827139132686376) (lf 15101075617) (lf 15101075617)) (node (lf 4362592315) (lf 9371810775139363586092) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1153052358504087662) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 90170288537626) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 96768029491236) (lf 13356032135)) (node (lf 59926672416811) (lf 1035935129162006586) (lf 59926672416811) (lf 59926672416811)) (node (lf 745539) (lf 8486466149786613104704) (lf 745539) (lf 745539)) (node (lf 13429788191944442740780) (lf 81373255860236) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 130853695766576) (lf 7822230218758660702340)) (node (lf 11879686313) (lf 1144037459983581280) (lf 11879686313) (lf 11879686313)) (node (lf 134155184283858) (lf 1153019920025387016) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131109) (lf 8707908114877520871436) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832279693) (lf 1008889888743620632) (lf 1062970465587003480) (lf 14832279693)) (node (lf 16711622825) (lf 8412526037910170271784) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1062947929356861476) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 15972810766) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044026257412) (lf 810742500255236140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 9298276000423524368428) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 1152996279987585032) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 17249050849) (lf 130852219371546) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 792721498568998944) (lf 155655)) (node (lf 15503532199) (lf 1144008872681259052) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 8486403089496225153070) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755017) (lf 6493992579054663139336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 352267) (lf 3473729) (lf 9445723847825856102436) (lf 352267)) (node (lf 103915728511117) (lf 1135012668542779456) (lf 103915728511117) (lf 103915728511117)) (node (lf 7315628109) (lf 9371954905720602493000) (lf 7315628109) (lf 7315628109)) (node (lf 17114718383) (lf 738667310608580620) (lf 17114718383) (lf 17114718383))) (node (node (lf 84628054252200188107210772) (lf 3539315) (lf 127555966140476) (lf 84628054252200188107210772)) (node (lf 6936804533563976614036) (lf 1144052853146370172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 98417296834574) (lf 66526963769431) (lf 66526963769431)) (node (lf 991351) (lf 10737680398) (lf 991351) (lf 991351))) (node (node (lf 122606352326811) (lf 878304192522305566) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311925) (lf 8486529186987256873000) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 12617441340) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513899808129212) (lf 1153052355081388046) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3424537) (lf 7305757417884556427296) (lf 1204363)) (node (lf 92919941079177) (lf 1035935128356700206) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630151028807) (lf 9150620984139798331438) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016101) (lf 8781442887394336833544) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214715401) (lf 3375445) (lf 14764703786) (lf 2214715401)) (node (lf 61026184060943) (lf 1008922877850550356) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695943) (lf 9371954913417183887446) (lf 1695943) (lf 1695943)) (node (lf 1941681) (lf 8781442889593360089100) (lf 1941681) (lf 1941681))) (node (node (lf 828750302635262088) (lf 3408255) (lf 140750776959046) (lf 828750302635262088)) (node (lf 1466535) (lf 9150485864056349065240) (lf 1466535) (lf 1466535)) (node (lf 103972048137830297584173080) (lf 98416223141908) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 9445854497302812360888) (lf 1153011673150554126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53330676293663) (lf 1144001176099864606) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 6862999537914772619308) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212065) (lf 1062958375723958342) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099733975230) (lf 127553281785876) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3375401) (lf 1153009474127724576) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 1035935128759353396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 9298185936127558189114) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 1152996279988191240) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182836929063844724740) (lf 3244383) (lf 1153052355081388074) (lf 10182836929063844724740)) (node (lf 4362477615) (lf 1135024766928781398) (lf 4362477615) (lf 4362477615)) (node (lf 14698602707) (lf 98415417606152) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 999876089399148556) (lf 2023651) (lf 2023651))) (node (node (lf 12684845205) (lf 878300893584719896) (lf 129757942218856) (lf 12684845205)) (node (lf 8120705081) (lf 6420241649148895789096) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1112511164489383968) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 12616957966) (lf 16846250171) (lf 16846250171))) (node (node (lf 11208532131) (lf 1008898684836642856) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 8412616112101741101100) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 6493884492663606050824) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002361) (lf 792718202718519322) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4899282953) (lf 3506485) (lf 103365099356196) (lf 4899282953)) (node (lf 33538124898317) (lf 1135014320964337722) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695949) (lf 9150593972437638709312) (lf 1695949) (lf 1695949)) (node (lf 15906676909) (lf 84671790792716) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838675991) (lf 3178861) (lf 990888681219489840) (lf 5838675991)) (node (lf 434227) (lf 1117018061242564708) (lf 434227) (lf 434227)) (node (lf 134155184283796) (lf 806232303625043980) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389566549) (lf 9932275726) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889287708812) (lf 1035935126880305176) (lf 1071984262045827160) (lf 990879889287708812)) (node (lf 33539064422427) (lf 8412580081105698816040) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364418591) (lf 135801497583658) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768189) (lf 120952453791758) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 95119098552453) (lf 864785695783780396) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 7379508373079091216430) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 8559955857719852957704) (lf 61029942616135) (lf 61029942616135)) (node (lf 17249018049) (lf 999883785980543002) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 87966836146208) (lf 548883)) (node (lf 8486285992611741450374) (lf 837765197531136046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 8265096203806836424750) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 8117306057544056471560) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3020005381) (lf 3211591) (lf 96762929217578) (lf 3020005381)) (node (lf 130304812884133) (lf 954873085252239432) (lf 130304812884133) (lf 130304812884133)) (node (lf 1941709) (lf 9298276015816687157320) (lf 1941709) (lf 1941709)) (node (lf 1958125) (lf 9395585036) (lf 1958125) (lf 1958125))) (node (node (lf 88520954929301) (lf 3424633) (lf 891816086218522684) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 8412426949922274918424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 103366105989134) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 999887084514967566) (lf 2040055) (lf 2040055))) (node (node (lf 855771900802187414) (lf 900827138461597726) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11658900736126696767532) (lf 9150620980841263448104) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 53332690051105) (lf 2023512) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 87970862596116) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3195163) (lf 120957017227296) (lf 1597587)) (node (lf 128104984289445) (lf 1135002771931029550) (lf 128104984289445) (lf 128104984289445)) (node (lf 98530627489893313900199942) (lf 9297996781644673400884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 108860778528776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288440841) (lf 3359063) (lf 15972810794) (lf 3288440841)) (node (lf 104465417232550) (lf 1117009265149542484) (lf 104465417232550) (lf 104465417232550)) (node (lf 16040714439) (lf 9150621011627589025888) (lf 16040714439) (lf 16040714439)) (node (lf 2105521) (lf 108861046964236) (lf 2105521) (lf 2105521))) (node (node (lf 10404224882845061103626) (lf 3309953) (lf 15838576728) (lf 10404224882845061103626)) (node (lf 2023615) (lf 9150539907251877609496) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 891811142845382682) (lf 6376104027) (lf 6376104027)) (node (lf 2056315) (lf 5905924110) (lf 2056315) (lf 2056315))) (node (node (lf 6510092321) (lf 783718703467708456) (lf 6510092321) (lf 6510092321)) (node (lf 139101174472877) (lf 9150395803058917769260) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821469) (lf 130853897093208) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841401) (lf 8117459186528457113620) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 9445795903220870905888) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 864793392365174842) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429645) (lf 8781695088973470040072) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10182981059645284720644) (lf 3375457) (lf 8707709976285125509168) (lf 10182981059645284720644)) (node (lf 4362477609) (lf 1026943873429831776) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 1112485874110955528) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1152998479011446796) (lf 2056403) (lf 2056403))) (node (node (lf 14832607387) (lf 878307490654584856) (lf 140753327095916) (lf 14832607387)) (node (lf 12953526453) (lf 7084333443002902364200) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861196) (lf 98417296883748) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889607277) (lf 1071960072789655566) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 29140078370853) (lf 1035935127954047016) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 8412670155297269645356) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418583777316) (lf 720650709317566472) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 17249067257) (lf 8781442897289941483546) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 110511187370117) (lf 3522871) (lf 120957285662756) (lf 110511187370117)) (node (lf 26941055082509) (lf 900827140743299136) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679499) (lf 9298276011418640646208) (lf 1679499) (lf 1679499)) (node (lf 9298226494919463764140) (lf 6493974566855176880140) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429659287) (lf 3309933) (lf 1071953475720118320) (lf 14429659287)) (node (lf 1532083) (lf 1135032463510175844) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 98415686270988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 720660604922314766) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282853150860) (lf 1135014318682636312) (lf 8781713149551467921500) (lf 990895282853150860)) (node (lf 1126004373065261234) (lf 8486403086197690269736) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664121374) (lf 129754385449002) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 130849266401294) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862469153) (lf 7822257252446690033710) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777063) (lf 84671522357256) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227907) (lf 8560280126788628873242) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 7305703374689027883040) (lf 1138821)) (node (lf 57727112224777) (lf 954858784151855150) (lf 57727112224777) (lf 57727112224777)) (node (lf 1597507) (lf 9371900848231422787630) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 74772696612872) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080497671) (lf 3342663) (lf 1062946276330831914) (lf 2080497671)) (node (lf 1062952877965025444) (lf 1026930679290298440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906480269) (lf 8486511196778003169364) (lf 15906480269) (lf 15906480269)) (node (lf 2105583) (lf 6936768482219049484300) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349909) (lf 3539321) (lf 8560280145480326545468) (lf 101715631349909)) (node (lf 516119) (lf 6420241640352802766872) (lf 516119) (lf 516119)) (node (lf 66526426865737) (lf 2023438) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 90162772344846) (lf 2039929) (lf 2039929))) (node (node (lf 999903581619609750) (lf 1008893187278503966) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557187757) (lf 6862972516317008347180) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313305) (lf 15839158380) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138711701987074490430) (lf 9932455956) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 872488965) (lf 3326235) (lf 130852622024736) (lf 872488965)) (node (lf 101716705222793) (lf 878304193998700596) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023044231) (lf 9298167918430513791028) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 127552476479496) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1204243) (lf 3178845) (lf 129749620555818) (lf 1204243)) (node (lf 1071961176731410598) (lf 1144030862913814612) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679561) (lf 9372063005305799114848) (lf 1679561) (lf 1679561)) (node (lf 811091) (lf 127552744914956) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897410068490) (lf 711652313336627224) (lf 127558113624156) (lf 85232590957989897410068490)) (node (lf 9076653869361316282518) (lf 9150593950447406153752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 1112485875721568288) (lf 14967087323) (lf 14967087323)) (node (lf 8523833403) (lf 846773490995822606) (lf 8523833403) (lf 8523833403))) (node (node (lf 15100813471) (lf 878304193193394216) (lf 15100813471) (lf 15100813471)) (node (lf 16980091061) (lf 9297996777246626889772) (lf 16980091061) (lf 16980091061)) (node (lf 6913040483) (lf 1153049059969204328) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 6493974574551758274586) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 90165859401764) (lf 4764852231)) (node (lf 1417261) (lf 1008908580441292858) (lf 1417261) (lf 1417261)) (node (lf 876621) (lf 8265096213702441074752) (lf 876621) (lf 876621)) (node (lf 13429788191944845590572) (lf 9395355660) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12147957909) (lf 3375461) (lf 120958090969136) (lf 12147957909)) (node (lf 106114751783081) (lf 1117015865977405536) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262711230546) (lf 1044933528968298504) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1728691) (lf 8781641047976964751372) (lf 1728691) (lf 1728691))) (node (node (lf 12684894349) (lf 954846689523949592) (lf 8707854103567829532742) (lf 12684894349)) (node (lf 12953526441) (lf 8486285992607378423848) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 16577232932) (lf 15101305045) (lf 15101305045)) (node (lf 70926889492541) (lf 14764703758) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894275589) (lf 1135014319756378152) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575583) (lf 8486529189186280128556) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 846751500762988552) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 120956614574106) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 900812293645844612) (lf 3178813) (lf 130852890460196) (lf 900812293645844612)) (node (lf 59926672416781) (lf 963877535526600768) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695883) (lf 9150539933640156676168) (lf 1695883) (lf 1695883)) (node (lf 13503516619794991923246) (lf 720652912099065868) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7895918115861830975622) (lf 3260783) (lf 8781641067768174051376) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 1135033563021803622) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 12013633548) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 84668301131790) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165851) (lf 878294296917508126) (lf 9445804952201567518828) (lf 52229017165851)) (node (lf 1548349) (lf 8412670153098246389800) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 12013928496) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224522429) (lf 1062970465587003406) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288176160) (lf 8412580084404233699374) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266394278) (lf 720650709988802568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 9445795899922336022554) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7305649331493499338784) (lf 155653)) (node (lf 6912598055) (lf 1116999921515298860) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 7822320302841473335342) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 8117288043145546956808) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 106507) (lf 3375425) (lf 1062939679261392932) (lf 106507)) (node (lf 103915728511141) (lf 1035935129564659776) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 8486511190180933402696) (lf 1925259) (lf 1925259)) (node (lf 17114718439) (lf 6493992581253686394892) (lf 17114718439) (lf 17114718439))) (node (node (lf 48929945329673) (lf 3359091) (lf 12617187388) (lf 48929945329673)) (node (lf 103915996881045) (lf 1144050654123114616) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 1044933529236733964) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 87963749056526) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550765582) (lf 810734803673841694) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570860085) (lf 8486511172588747358248) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 1071955129416925232) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 1153049056546455566) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204359) (lf 3293461) (lf 8707655924293503942688) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 1026916381881040942) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1728707) (lf 9150611976940543574062) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 96766150443016) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739465) (lf 3293515) (lf 1071960072789655594) (lf 1006739465)) (node (lf 1433647) (lf 963886881576763476) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9298185950421209350228) (lf 7449862223) (lf 7449862223)) (node (lf 15906709681) (lf 8191147079233580695564) (lf 15906709681) (lf 15906709681))) (node (node (lf 828750302635278484) (lf 3539325) (lf 127556637229126) (lf 828750302635278484)) (node (lf 1515671) (lf 9297996766251510611992) (lf 1515671) (lf 1515671)) (node (lf 66526963769369) (lf 130853897093134) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643491687329514818043960) (lf 990882084149297166) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 53328528793625) (lf 1116999920575774750) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685107373) (lf 8486285994806401679404) (lf 12685107373) (lf 12685107373)) (node (lf 12987084341976450662432) (lf 135802974306374) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 140203773386943) (lf 9932832788) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 999887084515426336) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 1008913530995081268) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 9298059835337991585850) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 999873890375893000) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3342685) (lf 1153042459476590634) (lf 1220629)) (node (lf 3288719405) (lf 1026938375871692886) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 9372081021903331885156) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 8117459182130410602508) (lf 2007251) (lf 2007251))) (node (node (lf 12684894363) (lf 878296495538143256) (lf 129757271130206) (lf 12684894363)) (node (lf 8120639541) (lf 9298113863140357341214) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 891811143248035872) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 1044931877552914446) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454617) (lf 954855489308098600) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592303) (lf 7822320301741961707564) (lf 4362592303) (lf 4362592303)) (node (lf 59930430972003) (lf 5903588682303826657288) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926620958785) (lf 792718200034115610) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3391797) (lf 792723700276658212) (lf 1122313)) (node (lf 33538124898341) (lf 1116994971498381370) (lf 33538124898341) (lf 33538124898341)) (node (lf 876611) (lf 9150548936441364922432) (lf 876611) (lf 876611)) (node (lf 16980484331) (lf 5903651734897633214476) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 3457383) (lf 140749300564016) (lf 1237015)) (node (lf 12953460909) (lf 1144037463741677664) (lf 12953460909) (lf 12953460909)) (node (lf 120960574963860) (lf 98415686041612) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131093) (lf 720657306387382286) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607381) (lf 1008913529116033048) (lf 1071977664975962200) (lf 14832607381)) (node (lf 16711622809) (lf 8412553059507934543912) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 1071955128611618852) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 17180917774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274414894044227608580) (lf 878300894926897196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 9372062976718496792620) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 6493920521460625080328) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 17249050817) (lf 140747824168986) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 846764694902751264) (lf 286727)) (node (lf 15503515811) (lf 1144021519279570988) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 9150485876150976970798) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500754985) (lf 6936714436824497684488) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155211) (lf 3522881) (lf 9445795905419894161444) (lf 1155211)) (node (lf 130304812916909) (lf 1135014321366990912) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241755149) (lf 8486529204579442917448) (lf 6241755149) (lf 6241755149)) (node (lf 9372022478413690945710) (lf 8707601870102859120652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252196339615170568) (lf 3252619) (lf 129754989428796) (lf 84628054252196339615170568)) (node (lf 9002857885867424759972) (lf 1144052856904466556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 135800692178958) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040503) (lf 891800691847462926) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326807) (lf 864777999202385950) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 891816092325429308) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 84672327663636) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3490073) (lf 8707709967489032486944) (lf 1335435)) (node (lf 97318121824393) (lf 1116988374428614702) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 9298194936729743179822) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 103363220307976) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288457225) (lf 3391829) (lf 14898937898) (lf 3288457225)) (node (lf 25841409253391) (lf 1026937272601968724) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827023) (lf 9150621006130030886998) (lf 1827023) (lf 1827023)) (node (lf 2105577) (lf 103363488743436) (lf 2105577) (lf 2105577))) (node (node (lf 1269787) (lf 3441023) (lf 14764703832) (lf 1269787)) (node (lf 1466519) (lf 7896161310237346398232) (lf 1466519) (lf 1466519)) (node (lf 103972048137830297584074776) (lf 12013699092) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315284664) (lf 96760244813838) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346521) (lf 1144021518340046878) (lf 4362346521) (lf 4362346521)) (node (lf 12953559221) (lf 7084360466799689891884) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1153030368271532102) (lf 17248821471) (lf 17248821471)) (node (lf 9445881518900173848766) (lf 129752305074196) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000375941) (lf 3424553) (lf 8560280130087163756576) (lf 10000375941)) (node (lf 32438747504683) (lf 1116999922052169780) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 9298276008120105762874) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126030764565946594) (lf 8560280116893024223240) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10182981044251920580612) (lf 3277151) (lf 103365904662576) (lf 10182981044251920580612)) (node (lf 35737416605737) (lf 1144031962425442390) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 720650715156185096) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1044912086343942156) (lf 2023635) (lf 2023635))) (node (node (lf 14832328853) (lf 837753102903230488) (lf 130857453863016) (lf 14832328853)) (node (lf 3825541145) (lf 8412490009113151242280) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715726983244) (lf 1044933530578911264) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16846119099) (lf 891816085010481166) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235063971) (lf 1008913530189774888) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9150485875051465343020) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777378) (lf 76974940848136) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17249067261) (lf 8117360110635189665818) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 8707709969688055742500) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 1144016569262653498) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679555) (lf 9298185939426093072448) (lf 1679555) (lf 1679555)) (node (lf 16980484301) (lf 693631314334793740) (lf 16980484301) (lf 16980484301))) (node (node (lf 5838725143) (lf 3195245) (lf 999895880608448560) (lf 5838725143)) (node (lf 483379) (lf 1117018065000661092) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 1112477078286237708) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1062930883167813646) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853200020) (lf 1116976279800709144) (lf 1153051255569743960) (lf 990895282853200020)) (node (lf 94905178124558541550665770) (lf 9150449844055423057960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364353055) (lf 103366105989162) (lf 69825364353055) (lf 69825364353055)) (node (lf 139105067180253) (lf 122052099637262) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905692598437) (lf 878307491996762156) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 8412526041208705155118) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118798886) (lf 9445399573259522048008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17248821441) (lf 1044919782925336602) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548899) (lf 3260687) (lf 990879885126090784) (lf 548899)) (node (lf 1384489) (lf 878304193596047406) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 8412670156396781273134) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139051561) (lf 8707601867903835865096) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5167751181) (lf 3227975) (lf 990888681219162154) (lf 5167751181)) (node (lf 130303739076749) (lf 963880284506996808) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679501) (lf 8265105231896812109908) (lf 1679501) (lf 1679501)) (node (lf 17248936169) (lf 76971719868428) (lf 17248936169) (lf 17248936169))) (node (node (lf 84122774184073) (lf 3449251) (lf 8117459208518689669180) (lf 84122774184073)) (node (lf 466983) (lf 9297870665461944008728) (lf 466983) (lf 466983)) (node (lf 53332287332425) (lf 417806) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089207) (lf 1044923081459761166) (lf 2089207) (lf 2089207))) (node (node (lf 999887088878043286) (lf 954849991749959710) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11658900734477227950124) (lf 9298275998224501112872) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 70925010329689) (lf 16577708126) (lf 70925010329689) (lf 70925010329689)) (node (lf 115457138711704186634747998) (lf 7305631310497920057364) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597603) (lf 3244315) (lf 122056528871456) (lf 1597603)) (node (lf 101716168319113) (lf 1135014320159031342) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 9298023803242437673012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 9127526408) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288604685) (lf 3424599) (lf 17180917802) (lf 3288604685)) (node (lf 1071961176731410598) (lf 1117009268907638868) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 9298194964217533874272) (lf 16040845519) (lf 16040845519)) (node (lf 1153052362330144944) (lf 9395961868) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10404368998033136959498) (lf 107215269134347) (lf 15972810840) (lf 10404368998033136959498)) (node (lf 1368215) (lf 9298113859841822457880) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 1044933530176258074) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 120952453414926) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225560) (lf 878297596123529256) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 15101304993) (lf 1044957171353976926) (lf 15101304993) (lf 15101304993)) (node (lf 70927023841377) (lf 990873288056700948) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 792723697592254500) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 878307492936286266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012041) (lf 8486403099391829803072) (lf 15638012041) (lf 15638012041)) (node (lf 68726792429613) (lf 720652908340822028) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268876947) (lf 3440993) (lf 8781496952580097933360) (lf 10268876947)) (node (lf 11215908654132681343016) (lf 1035951072684589152) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51133264076883) (lf 846775145363636232) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056371) (lf 8191345237617185357836) (lf 2056371) (lf 2056371))) (node (node (lf 10805747853) (lf 900803497686532120) (lf 140753461313646) (lf 10805747853)) (node (lf 12416622761) (lf 7822203205952626606120) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043788) (lf 806241101328810020) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 68727732019293) (lf 1153024867290284046) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 55528357437477) (lf 1116985075893731368) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9150539918246993887276) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 738665108095483912) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 103364428267546) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 122056797306916) (lf 110512261243017)) (node (lf 59926672416805) (lf 954868683447631936) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695939) (lf 7896161336625625464904) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 6936696424625011425292) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3342701) (lf 8191345257408394657840) (lf 14429642899)) (node (lf 1466531) (lf 1144039659006836836) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 135799081615372) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 738675003700232206) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 1143997877564981272) (lf 9445795936206219739228) (lf 1302559)) (node (lf 9224227824150620029082) (lf 9150485872852442087464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 130853897093162) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719069) (lf 140746079010830) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113757855906) (lf 963864887586111532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96716463925156082222497824) (lf 8486340039101441851438) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608413863) (lf 693629115311538184) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293443) (lf 8707854079378573721626) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 792721501253402656) (lf 1204357)) (node (lf 57727649128457) (lf 954870335063883822) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 8412724199592309817390) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 1044909887320309768) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3154370575) (lf 3162443) (lf 12616957994) (lf 3154370575)) (node (lf 1062946280693858444) (lf 1035937878545055816) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 96766418878476) (lf 17248936113) (lf 17248936113))) (node (node (lf 101715094446217) (lf 3187075) (lf 8707908141265799938108) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 7822194189957278826520) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48933972287513) (lf 108863664209934) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926621024345) (lf 792723697592205326) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 999903581552459926) (lf 1008913529518686238) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559227) (lf 7379481350381815316524) (lf 12953559227) (lf 12953559227)) (node (lf 53332555800609) (lf 16577822828) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457101795695841518534718) (lf 96766955749396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 140748226822176) (lf 1409359877)) (node (lf 128104984289417) (lf 878307492533633076) (lf 128104984289417) (lf 128104984289417)) (node (lf 7896134315035445444742) (lf 9150611980239078457396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 129751499767816) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812111379) (lf 3195229) (lf 130849266401322) (lf 1812111379)) (node (lf 130854635823270) (lf 1144030866671910996) (lf 130854635823270) (lf 130854635823270)) (node (lf 1843405) (lf 9372081019704308629600) (lf 1843405) (lf 1843405)) (node (lf 111830139851395718072385586) (lf 129751768203276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550660251) (lf 878288798956634136) (lf 129757136912476) (lf 12550660251)) (node (lf 1515577) (lf 9297942726354516951070) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 10737836064) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 11811553294) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454623) (lf 864783496760524840) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980091053) (lf 8412580083304722071596) (lf 16980091053) (lf 16980091053)) (node (lf 6778806307) (lf 1071986465699643500) (lf 6778806307) (lf 6778806307)) (node (lf 70927023611969) (lf 87971265249306) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 990882084149346340) (lf 10134560903)) (node (lf 26941055131685) (lf 1008913531397734458) (lf 26941055131685) (lf 26941055131685)) (node (lf 745551) (lf 8486457142587358347328) (lf 745551) (lf 745551)) (node (lf 13429720636300764741676) (lf 76971719639052) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295441557) (lf 3391845) (lf 122057602613296) (lf 14295441557)) (node (lf 11879702697) (lf 1135030260728823904) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429731860) (lf 1112516660436992008) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9224480056518695862450) (lf 9445723834631716569100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832377997) (lf 954870333587488792) (lf 9445723866517553774662) (lf 14832377997)) (node (lf 12953526425) (lf 9150368779262130241576) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 891811143516471332) (lf 16980386013) (lf 16980386013)) (node (lf 70926889361469) (lf 14898937870) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88253503491431971867082756) (lf 1144021519011135528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9150611975841031946284) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 9126920200) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17249050873) (lf 122056126218266) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7379454317793297612932) (lf 3244349) (lf 140748495257636) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 1008911878976176192) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794243) (lf 8265105225299742343240) (lf 1794243) (lf 1794243)) (node (lf 13503584176538449985582) (lf 8117288045344570212364) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1253401) (lf 3285391) (lf 8707863098672456384560) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1144040762276560998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 891811141905858572) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 1044919782924828686) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165839) (lf 774706006654812190) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 9150539916047970631720) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 16577331248) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 1153042459476590606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113757855876) (lf 1026915282369413164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268019740704) (lf 8486367060699206123566) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076843046387410583718) (lf 6493974564656153624584) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 9445804907121590779930) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 8117306070738196004896) (lf 286725)) (node (lf 11342766243) (lf 1135001673426501676) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 8265042160611307880494) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273498697) (lf 8707583853505326350344) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 122891) (lf 3408193) (lf 1071946878650351652) (lf 122891)) (node (lf 97318390243469) (lf 1116998270033264704) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226382986) (lf 9150593976835685220424) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040911023) (lf 6936714439023520940044) (lf 16040911023) (lf 16040911023))) (node (node (lf 84626873552489231146975240) (lf 3391859) (lf 120958896275516) (lf 84626873552489231146975240)) (node (lf 134702859460773) (lf 1144050653250650179) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106603545) (lf 1062947927746248716) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443416757) (lf 792721498568917006) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 878300893987373086) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 9150593959243499175976) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 12616958003) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 1071986461069115406) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335431) (lf 3326229) (lf 8781442900588476366880) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 1026927929101942830) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1859779) (lf 9298185929530488422446) (lf 1859779) (lf 1859779)) (node (lf 15638257833) (lf 792708307113869320) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214715405) (lf 3342667) (lf 13288128554) (lf 2214715405)) (node (lf 26941189349391) (lf 1008922874092453972) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989263) (lf 9298276022413756923988) (lf 6375989263) (lf 6375989263)) (node (lf 2105581) (lf 8560081960708442816524) (lf 2105581) (lf 2105581))) (node (node (lf 828746454143238280) (lf 3359103) (lf 129755660517446) (lf 828746454143238280)) (node (lf 2023609) (lf 7896107267041817853976) (lf 2023609) (lf 2023609)) (node (lf 66526426767385) (lf 140749501890574) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445145505848) (lf 999889283538255886) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 4362346527) (lf 1134993976845107230) (lf 4362346527) (lf 4362346527)) (node (lf 139100906021037) (lf 9150368781461153497132) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976316444704) (lf 990900781685899334) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 9445881521099734106334) (lf 120956211920916) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1062937480238137376) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 1026919680415924276) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 9298113878533520130106) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1062924286098604040) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029715) (lf 3162463) (lf 1062977062656868394) (lf 29138736029715)) (node (lf 35737416622121) (lf 1035945575126450262) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 9372081023002843512934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 9445624755439914237964) (lf 2007219) (lf 2007219))) (node (node (lf 14832378011) (lf 783709907374686232) (lf 130856782774366) (lf 14832378011)) (node (lf 4362543145) (lf 9150593953745941037086) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 98417028825120) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 1062946276330831886) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008911880453079192) (lf 954870334661230632) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520101) (lf 6051162634893771505672) (lf 59930162520101) (lf 59930162520101)) (node (lf 14167680482238421467232) (lf 10335109146) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 2751668233) (lf 3424565) (lf 8117360116132747804708) (lf 2751668233)) (node (lf 24741897609229) (lf 1116999922454822970) (lf 24741897609229) (lf 24741897609229)) (node (lf 876635) (lf 8412724209487914467392) (lf 876635) (lf 876635)) (node (lf 15906726061) (lf 6051225687487578062860) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677910035) (lf 3211625) (lf 891809489148756016) (lf 1677910035)) (node (lf 12953460905) (lf 1035953267949748324) (lf 12953460905) (lf 12953460905)) (node (lf 134154714497172) (lf 806225706555179020) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131061) (lf 738671705165299726) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607373) (lf 1026904287253135384) (lf 1153042459476590680) (lf 14832607373)) (node (lf 9150449853405299277976) (lf 9297996775047603634216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690001951) (lf 1153019921904435236) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768237) (lf 1044943972181000206) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552483) (lf 837764098019508268) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 81372987424776) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224555201) (lf 8117459189826991996954) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 10737762336) (lf 548871)) (node (lf 15503581351) (lf 810743599766863918) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 9298059828740921819182) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273269289) (lf 90169080578056) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1269899) (lf 3547567) (lf 846773490995822634) (lf 1269899)) (node (lf 130304007577741) (lf 1144019867797536832) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315496973) (lf 9150611991234194735176) (lf 7315496973) (lf 7315496973)) (node (lf 16040960233) (lf 792710503452721164) (lf 16040960233) (lf 16040960233))) (node (node (lf 84628054252200188107210760) (lf 3375481) (lf 130854501072956) (lf 84628054252200188107210760)) (node (lf 9002857885867424759956) (lf 6420178589958019465240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 12012830734) (lf 66526426882121) (lf 66526426882121)) (node (lf 974951) (lf 87966836064270) (lf 974951) (lf 974951))) (node (node (lf 122608365609119) (lf 878307491057238046) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810925) (lf 9298185926231953539112) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051161) (lf 13289021510) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445872510601273245884) (lf 6493974571253223391252) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597579) (lf 3522841) (lf 108862389141536) (lf 1597579)) (node (lf 128104447402121) (lf 1116999921649516590) (lf 128104447402121) (lf 128104447402121)) (node (lf 56629748359175) (lf 9371981913024715604014) (lf 56629748359175) (lf 56629748359175)) (node (lf 15638241449) (lf 846751502642413576) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288604687) (lf 3473749) (lf 15570108458) (lf 3288604687)) (node (lf 61026049810447) (lf 1026937276360065108) (lf 61026049810447) (lf 61026049810447)) (node (lf 1958095) (lf 9150612004428334268512) (lf 1958095) (lf 1958095)) (node (lf 17248886961) (lf 846753701665669132) (lf 17248886961) (lf 17248886961))) (node (node (lf 32437673615379) (lf 3539327) (lf 14898937944) (lf 32437673615379)) (node (lf 1564839) (lf 8265096191712208519192) (lf 1564839) (lf 1564839)) (node (lf 103972048137830297449857048) (lf 1044933529773604884) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933496) (lf 103358119886862) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6509830169) (lf 774711504212951080) (lf 6509830169) (lf 6509830169)) (node (lf 139101174472885) (lf 7379508371979579588652) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321377) (lf 135804584968280) (lf 15101321377) (lf 15101321377)) (node (lf 9408965512754617893054) (lf 130851816718356) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 8707854082677108604960) (lf 11074117765)) (node (lf 32438613270563) (lf 1135014320561684532) (lf 32438613270563) (lf 32438613270563)) (node (lf 15638012103) (lf 7822320312737077985344) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 9445723832432693313544) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720658) (lf 3318163) (lf 846773492874969136) (lf 10182981059645284720658)) (node (lf 3288703017) (lf 1144031966183538774) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 806234502379896840) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1062926485121859596) (lf 2023603) (lf 2023603))) (node (node (lf 12684845197) (lf 878304192119652376) (lf 140753058660456) (lf 12684845197)) (node (lf 8120639529) (lf 9150359772062875484200) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669900) (lf 1062947929088426016) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 9372081034554964132026) (lf 103359999082510) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 1026913083346157608) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 9298059827641410191404) (lf 8523341883) (lf 8523341883)) (node (lf 13134568226422340206628) (lf 630578720528236552) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 141304359002337) (lf 8191147086930162090010) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 108862657576996) (lf 110511187370119)) (node (lf 59926403964941) (lf 1144021520219095098) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794253) (lf 9150620994035402981440) (lf 1794253) (lf 1794253)) (node (lf 16980484269) (lf 6051252709085342334988) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893331) (lf 3244397) (lf 1044931877553242160) (lf 10268893331)) (node (lf 417811) (lf 1135032459752079460) (lf 417811) (lf 417811)) (node (lf 48934106587207) (lf 806234502648332300) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 1071938082556772366) (lf 7852564565) (lf 7852564565))) (node (node (lf 990895282853200012) (lf 1116999920173121560) (lf 1153052355081388120) (lf 990895282853200012)) (node (lf 94905178124558541550665754) (lf 9371810772940340330536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 108863664209962) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180221) (lf 127550328864782) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229469349) (lf 900827139401121836) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 8486313017503677579310) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214755541699262988326) (lf 5903651732698609958920) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506747171569856) (lf 1071941381092212762) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 1062937480237760544) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 864786795295408174) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 9150539919346505515054) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500509225) (lf 792708304429465608) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 999895880608120874) (lf 9887797121270128132100)) (node (lf 130304812884109) (lf 1008916280780783688) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 9150548947436481200212) (lf 15906611405) (lf 15906611405)) (node (lf 1958121) (lf 990868890009813004) (lf 1958121) (lf 1958121))) (node (node (lf 88520954929289) (lf 3473785) (lf 990895278289256508) (lf 88520954929289)) (node (lf 466967) (lf 7379454317788934766616) (lf 466967) (lf 466967)) (node (lf 66526963769429) (lf 1466382) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 1062937480237678606) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104918) (lf 963857191004717086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900736126696718380) (lf 9372080988917983051816) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 53332690018337) (lf 15570722920) (lf 53332690018337) (lf 53332690018337)) (node (lf 115457138711704186634747966) (lf 90169885884436) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 127554087092256) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 1144009972192886830) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821735768159698950) (lf 8412670159695316156468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016041) (lf 120955406614536) (lf 16712016041) (lf 16712016041))) (node (node (lf 3288604681) (lf 3227993) (lf 990900775847247914) (lf 3288604681)) (node (lf 130853696299174) (lf 1135023663659057236) (lf 130853696299174) (lf 130853696299174)) (node (lf 1695945) (lf 9371981940512506298464) (lf 1695945) (lf 1695945)) (node (lf 958563) (lf 120955675049996) (lf 958563) (lf 958563))) (node (node (lf 10404369013426501148682) (lf 123154631229507) (lf 17180917848) (lf 10404369013426501148682)) (node (lf 2023591) (lf 8265105198911463276568) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 1112479278651703328) (lf 6241869851) (lf 6241869851)) (node (lf 8389615707) (lf 129749620178958) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805829785) (lf 878300894658461736) (lf 10805829785) (lf 10805829785)) (node (lf 12685058221) (lf 7084387488397454164012) (lf 12685058221) (lf 12685058221)) (node (lf 17248821409) (lf 1062977067421630568) (lf 17248821409) (lf 17248821409)) (node (lf 70927023841345) (lf 1071938082557329428) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3244331) (lf 846766893926006820) (lf 1543626759)) (node (lf 90068884532267570048622602) (lf 954870335869190202) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127556839325832) (lf 9150485886046581620800) (lf 127556839325832) (lf 127556839325832)) (node (lf 59930162339885) (lf 738667307118739468) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516071190675) (lf 3490145) (lf 108863462883376) (lf 99516071190675)) (node (lf 106114751783085) (lf 1117015862219309152) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327672078421) (lf 12013600776) (lf 64327672078421) (lf 64327672078421)) (node (lf 1859795) (lf 8560280119092047478796) (lf 1859795) (lf 1859795))) (node (node (lf 12684894357) (lf 900827138058944536) (lf 990900775847395398) (lf 12684894357)) (node (lf 12416622745) (lf 8264925063722461151272) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441812044) (lf 846775147242684452) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 70926889558125) (lf 13288128526) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 55528894308389) (lf 1116999921246863400) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 9298113870836938735660) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 74769609375752) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249067233) (lf 108861986488346) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 756688309476966532) (lf 3391803) (lf 127554355527716) (lf 756688309476966532)) (node (lf 33538393350157) (lf 954870336271843392) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794255) (lf 8265096218100487585864) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 87970325725196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3211631) (lf 8560280138883256778800) (lf 14429708439)) (node (lf 1466515) (lf 1144039662764933220) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 806241099718197260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 792718200033984526) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454295) (lf 1144021517937393688) (lf 9445804943405474496604) (lf 18144022454295)) (node (lf 1126003273486450842) (lf 7896161319033439420456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195735) (lf 846775148047990832) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719037) (lf 999920069864292366) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412490009117514285188) (lf 963877534184423468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241712) (lf 9150422825756193669166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143297191) (lf 8559982879317617229832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 9445723842328297963546) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8117360113933724549152) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 963877534318641198) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 680003) (lf 8486511175887282241582) (lf 680003) (lf 680003)) (node (lf 13282196222757233557544) (lf 1062924286098227208) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5301854223) (lf 3195211) (lf 103359999082538) (lf 5301854223)) (node (lf 1062952877965025420) (lf 1117002671837872200) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 9298167936022699835476) (lf 6375989319) (lf 6375989319)) (node (lf 1958065) (lf 7305703363693911605260) (lf 1958065) (lf 1958065))) (node (node (lf 101715631349897) (lf 3219847) (lf 13288276038) (lf 101715631349897)) (node (lf 1515699) (lf 8264916047727113371672) (lf 1515699) (lf 1515699)) (node (lf 66526426865689) (lf 120958292295694) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943320) (lf 846766893925957646) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1318945) (lf 1026907585788018718) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 7822203208151649861676) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 15973376110) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985951) (lf 792714904183635988) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2483101701) (lf 3178785) (lf 891800693055733792) (lf 2483101701)) (node (lf 128105521160329) (lf 900827139937992756) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 9298185932829023305780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 130851011411976) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 3244381) (lf 140746079010858) (lf 5570256915)) (node (lf 1450033) (lf 1008923973604081750) (lf 1450033) (lf 1450033)) (node (lf 1843401) (lf 9150621013826612281444) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 130851279847436) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 756688309610414104) (lf 130856648556636) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 12013797408) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 891809487940616206) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953329817) (lf 878307491728326696) (lf 12953329817) (lf 12953329817)) (node (lf 9298023808194401697964) (lf 9150449846254446313516) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 1112519965682810988) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 720660608680460314) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 1062939679261016100) (lf 11208302727)) (node (lf 33538393350187) (lf 1026922978950807610) (lf 33538393350187) (lf 33538393350187)) (node (lf 876623) (lf 9150539929242110165056) (lf 876623) (lf 876623)) (node (lf 13429788191944845393964) (lf 990868890009583628) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136316053) (lf 3457381) (lf 127555160834096) (lf 117110136316053)) (node (lf 12953460911) (lf 1135030259721961539) (lf 12953460911) (lf 12953460911)) (node (lf 12544308436063486623764) (lf 1062947927477813256) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 8707863078881247084556) (lf 2007157) (lf 2007157))) (node (node (lf 14832607393) (lf 963853892469833752) (lf 999920069864292440) (lf 14832607393)) (node (lf 16711688377) (lf 9297942731852075089960) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 98417297260580) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366109) (lf 15570108430) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274414894044227608610) (lf 783720902490964012) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 9298185928430976794668) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 74772696383496) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224751841) (lf 127553684439066) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 900812294652502150) (lf 3277117) (lf 891802892078989348) (lf 900812294652502150)) (node (lf 59927477723173) (lf 1008913531800387648) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925315) (lf 8412679177889687191624) (lf 1925315) (lf 1925315)) (node (lf 13503584176538181550126) (lf 8191075021639542636556) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 48929945346069) (lf 3309935) (lf 8781650074967428808752) (lf 48929945346069)) (node (lf 93091568025198314593337364) (lf 1135043454868357240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 76971719942156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 1071941381091704846) (lf 16980549845) (lf 16980549845))) (node (node (lf 17044242358287) (lf 878296495940796446) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026797) (lf 8265105207707556298792) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 891811144321777712) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 1044957166320730126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 1026927928967725100) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 9150449847353957941294) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266164902) (lf 6936696422425988169736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 738678302637850656) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 8707601881097975398432) (lf 548869)) (node (lf 11745435815) (lf 1135014320024813612) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 8412616113201252728878) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498665) (lf 738665108498317320) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 221195) (lf 3440961) (lf 8707854084876131860516) (lf 221195)) (node (lf 130304007577765) (lf 1116999922857476160) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 9298167929425630068808) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 90169349013516) (lf 17114718415) (lf 17114718415))) (node (node (lf 84628054144109948558278664) (lf 3424627) (lf 122058407919676) (lf 84628054144109948558278664)) (node (lf 134702859460757) (lf 1144050657881211000) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 1071955127001006092) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040562678857908) (lf 846764694902669326) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014166282395) (lf 837756401438113822) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 9298167911833444024360) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918370892693662) (lf 12617932860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345000124) (lf 1153051255569743886) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597575) (lf 3408153) (lf 103364830920736) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 1035923581135798318) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 9371972905825460846638) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8117360100739585015816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288457229) (lf 3227987) (lf 720938) (lf 3288457229)) (node (lf 61026184060971) (lf 1008922871206674499) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731087) (lf 9150593984532266614870) (lf 7449731087) (lf 7449731087)) (node (lf 17248919729) (lf 8707655913298387664908) (lf 17248919729) (lf 17248919729))) (node (node (lf 828750302635278472) (lf 3383707) (lf 130855172161606) (lf 828750302635278472)) (node (lf 1564851) (lf 8265042148516679974936) (lf 1564851) (lf 1564851)) (node (lf 103972048137830297584173128) (lf 806229005626982420) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284712) (lf 1062939679260966926) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830175) (lf 1135014319085289502) (lf 6509830175) (lf 6509830175)) (node (lf 16980091067) (lf 9297942734051098345516) (lf 16980091067) (lf 16980091067)) (node (lf 15101321437) (lf 1044943977214443590) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099734106302) (lf 122055723565076) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 1071944679627096096) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 1026927929504596020) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166964745) (lf 9298167921729048674362) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846266603) (lf 1071931485487562760) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3211615) (lf 1153051255569743914) (lf 46732801155093)) (node (lf 3288719401) (lf 1117010368419266646) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 806221308240166920) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 990868890010189836) (lf 2056439) (lf 2056439))) (node (node (lf 10403094669) (lf 878297595049787416) (lf 140752387571806) (lf 10403094669)) (node (lf 4362543129) (lf 9298185920734395400222) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 135800424169504) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 1071953475719790606) (lf 17114816699) (lf 17114816699))) (node (node (lf 2885984291) (lf 963877533915988008) (lf 2885984291) (lf 2885984291)) (node (lf 8523358271) (lf 8265042159511796252716) (lf 8523358271) (lf 8523358271)) (node (lf 64328745951333) (lf 630578717441228808) (lf 64328745951333) (lf 64328745951333)) (node (lf 14167680481138641207360) (lf 96767358402586) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 4899151881) (lf 3473717) (lf 8707655926492527198244) (lf 4899151881)) (node (lf 59926403964965) (lf 1135009370007896122) (lf 59926403964965) (lf 59926403964965)) (node (lf 99740291233317385855844362) (lf 8486511185782886891584) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16980484325) (lf 6493947545257412608012) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080579607) (lf 3309929) (lf 8117459201921619902512) (lf 2080579607)) (node (lf 864788446912544936) (lf 1035953271707844708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364884) (lf 806229005090111500) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 792714901499052046) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701211852940) (lf 1026927927625547800) (lf 1062971565098647640) (lf 846764701211852940)) (node (lf 1531963) (lf 8265006128515753967656) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 98418102239274) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 1153030364848504846) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517413531813) (lf 878304193461829676) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 7084360467899201519662) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 666607517547266056) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 990876586591584282) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 891800691847544864) (lf 286739)) (node (lf 15503515783) (lf 878300895061114926) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 9371846805035894243374) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500738633) (lf 738665111585325064) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3162439) (lf 11811553322) (lf 1155085)) (node (lf 103915460010125) (lf 1144021520621748288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810637) (lf 9150620998433449492552) (lf 1810637) (lf 1810637)) (node (lf 17248936173) (lf 846753699786473484) (lf 17248936173) (lf 17248936173))) (node (node (lf 84628054252200188107194376) (lf 3408249) (lf 140750105870396) (lf 84628054252200188107194376)) (node (lf 9002839869819446395028) (lf 8264852997332330070040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 98418102239246) (lf 48934106505241) (lf 48934106505241)) (node (lf 974935) (lf 990879885126008846) (lf 974935) (lf 974935))) (node (node (lf 122608365592731) (lf 900806796221415454) (lf 122608365592731) (lf 122608365592731)) (node (lf 11658630518499585720364) (lf 9371972902526925963304) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 70925010329693) (lf 1466456) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 6936696429023057936404) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3162395) (lf 10738139168) (lf 1335443)) (node (lf 97318121808009) (lf 1135002772938129454) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768226848834) (lf 7084387492795500675124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 8560136001704948105224) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214699017) (lf 3539285) (lf 15838576682) (lf 2214699017)) (node (lf 91277957943850287122169894) (lf 1035944475614822484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966972615) (lf 9298185957018279116896) (lf 14966972615) (lf 14966972615)) (node (lf 1908913) (lf 8560136003903971360780) (lf 1908913) (lf 1908913))) (node (node (lf 50031738740763) (lf 3211649) (lf 15570108504) (lf 50031738740763)) (node (lf 1564823) (lf 8412670144302153367576) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 1112485875318915098) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 344078) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53330676293657) (lf 878296496611885096) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 127555362160728) (lf 141302345490593) (lf 141302345490593)) (node (lf 2105473) (lf 140747421515796) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3522857) (lf 9445723845626832846880) (lf 11074183301)) (node (lf 58827831877675) (lf 1144021519816441908) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512009) (lf 7896107289032050409536) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 8707863076682223829000) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10182981059645083369476) (lf 3342687) (lf 8560136023695180660784) (lf 10182981059645083369476)) (node (lf 4362477613) (lf 1026943869671735392) (lf 4362477613) (lf 4362477613)) (node (lf 8043744303020015894674) (lf 98415417835528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 1071933684510818316) (lf 2056419) (lf 2056419))) (node (node (lf 14832328845) (lf 864774700667502616) (lf 130857722298476) (lf 14832328845)) (node (lf 8120639513) (lf 6641611585233067819048) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 1112518861070893088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 1044938474622779406) (lf 2072701) (lf 2072701))) (node (node (lf 55528894275619) (lf 1026927928699289640) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228243487) (lf 8265096202707324796972) (lf 4228243487) (lf 4228243487)) (node (lf 13134604255219359170596) (lf 8707493781512778776584) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304359002305) (lf 8560081968405024210970) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110512261111943) (lf 3424567) (lf 11006574628) (lf 110512261111943)) (node (lf 33538393350181) (lf 900825487919087680) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925325) (lf 9298194946625347829824) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 720652909012058124) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 3260781) (lf 1062946276331159600) (lf 10671562903)) (node (lf 1482931) (lf 1135032458745249859) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 1112479277309526028) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 1153002877057400846) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282450497676) (lf 1134990678310223896) (lf 9445777921807710224476) (lf 990895282450497676)) (node (lf 855787295844221082) (lf 8412616109902717845544) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 127555362160682) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 129749620555790) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229502117) (lf 954857688331354156) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 7084387489496965791790) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 6493947543058389352456) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162371) (lf 1153006175592841242) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 96767761055776) (lf 1106053)) (node (lf 57727649128485) (lf 878307492130979886) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602263833815416992) (lf 9298113871936450363438) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13282196222757368004680) (lf 9127149576) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918828891447050372) (lf 3293511) (lf 1044931877552914474) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 1026930675532202056) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 8412724220483030745172) (lf 14832738445) (lf 14832738445)) (node (lf 16040927409) (lf 999876089398771724) (lf 16040927409) (lf 16040927409))) (node (node (lf 88520954912905) (lf 3506553) (lf 1044938474623008828) (lf 88520954912905)) (node (lf 516135) (lf 8264898033328603856920) (lf 516135) (lf 516135)) (node (lf 53332287332377) (lf 974862) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 1153009474127265806) (lf 2023639) (lf 2023639))) (node (node (lf 999903581619609754) (lf 963877533244899358) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557187765) (lf 6641611587432091074604) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 16577790056) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 792714901499232276) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3293467) (lf 129753110380576) (lf 1089541)) (node (lf 128104447385737) (lf 1144021519413788718) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 8412724202890844700724) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638012073) (lf 122054918258696) (lf 15638012073) (lf 15638012073))) (node (node (lf 1225005489071439880) (lf 3277145) (lf 122052099637290) (lf 1225005489071439880)) (node (lf 130854635831471) (lf 1135023667417153620) (lf 130854635831471) (lf 130854635831471)) (node (lf 1843407) (lf 9298276029010826690656) (lf 1843407) (lf 1843407)) (node (lf 958547) (lf 122055186694156) (lf 958547) (lf 958547))) (node (node (lf 10404369013426299748362) (lf 125353654517827) (lf 122060555403356) (lf 10404369013426299748362)) (node (lf 2023575) (lf 9150548914451132366872) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 98417028448288) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 140746078633998) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953329823) (lf 837761898996252712) (lf 12953329823) (lf 12953329823)) (node (lf 139100905971885) (lf 8264979109117012951084) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 1071984266676387944) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808609) (lf 8560280123490093989908) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 11006197796) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 963877535123947578) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 745549) (lf 9298059838636526469184) (lf 745549) (lf 745549)) (node (lf 13429788191944845590604) (lf 792710503452491788) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876933) (lf 3514795) (lf 11811881008) (lf 10268876933)) (node (lf 11879702701) (lf 1117015860944044099) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 98415418212360) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 8707854071681992327180) (lf 1859763) (lf 1859763))) (node (node (lf 14832378005) (lf 954846693215076376) (lf 1044943972181147718) (lf 14832378005)) (node (lf 16711622837) (lf 8412499016312405999656) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 12013830180) (lf 14832853205) (lf 14832853205)) (node (lf 70926889492573) (lf 720910) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528894341157) (lf 1134999474403246120) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 9150593961442522431532) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 792708304429236232) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249067201) (lf 10335485978) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 900803497552822404) (lf 3522875) (lf 129753378816036) (lf 900803497552822404)) (node (lf 59927477755949) (lf 963875882702389312) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925327) (lf 8412670170690432434248) (lf 1925327) (lf 1925327)) (node (lf 13503584176538450182222) (lf 7305631306099873546252) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642887) (lf 3244399) (lf 8707854091473201627184) (lf 14429642887)) (node (lf 1482805) (lf 1117019164512288870) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 846775145632071692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 10334978062) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022454287) (lf 756691608145297438) (lf 8781695136252470034526) (lf 18144022454287)) (node (lf 1126004372998078618) (lf 8265096200508301541416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 1112492473865175088) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653501) (lf 1044956066809085966) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526037914533249156) (lf 1008900883859898412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241696) (lf 7379562416274619760686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394310) (lf 6051252706886319079432) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326211) (lf 9445732849527552720922) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 8191147090228696973344) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 1008901983371526190) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 811075) (lf 9150593962542034059310) (lf 811075) (lf 811075)) (node (lf 15638257893) (lf 1152996279987814408) (lf 15638257893) (lf 15638257893))) (node (node (lf 5301985295) (lf 3244363) (lf 1044938474622779434) (lf 5301985295)) (node (lf 1062952877763625100) (lf 1135017065582231619) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 17248919785) (lf 792710506137124876) (lf 17248919785) (lf 17248919785))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 120959567364166) (lf 6789122479188201341064)) (node (lf 1564857) (lf 9150359763266782461976) (lf 1564857) (lf 1564857)) (node (lf 66526963769417) (lf 127555362160654) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950943288) (lf 11006148622) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214846489) (lf 1035935127282958366) (lf 2214846489) (lf 2214846489)) (node (lf 12685107381) (lf 8264925065921484406828) (lf 12685107381) (lf 12685107381)) (node (lf 70925010280481) (lf 17181335680) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358887647) (lf 103364025614356) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8117459193125526880288) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 954870335466537012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 140746616209416) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3277149) (lf 1044956066809085994) (lf 10403094675)) (node (lf 26941189365801) (lf 1008923977362178134) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159128408264) (lf 9298276031209849946212) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056437) (lf 140746884644876) (lf 2056437) (lf 2056437))) (node (node (lf 10805797013) (lf 878294296514854936) (lf 140752253354076) (lf 10805797013)) (node (lf 3825639465) (lf 7822320294045380313118) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 10738393120) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 96762929217550) (lf 16980599003) (lf 16980599003))) (node (node (lf 15100813465) (lf 900812293779554344) (lf 15100813465) (lf 15100813465)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1153051258992459884) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 8707583863400931000346) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 6936768495413189017636) (lf 13355786375)) (node (lf 26941055131661) (lf 1026927929907249210) (lf 26941055131661) (lf 26941055131661)) (node (lf 647179) (lf 8265105220901695832128) (lf 647179) (lf 647179)) (node (lf 110016824868412175078228012) (lf 1044912086343335948) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295670933) (lf 3539301) (lf 129754184122416) (lf 14295670933)) (node (lf 106114751766697) (lf 1135030264486920288) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262711230484) (lf 1071955126732570632) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684796045) (lf 963877532842246168) (lf 1044956066809086040) (lf 12684796045)) (node (lf 12416524441) (lf 9371729708147047514152) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 1044933530847346724) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68726792364093) (lf 15838576654) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88255274378863047984037892) (lf 878297596391964716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 9371972904725949218860) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 1044909887320080392) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304224751809) (lf 129752707727386) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 900812294652502148) (lf 3326269) (lf 8117459195324550135844) (lf 900812294652502148)) (node (lf 59926403915789) (lf 1026926277485690944) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 8486466154184659615816) (lf 1925339) (lf 1925339)) (node (lf 16040943847) (lf 8560009903114404757516) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143619751945) (lf 3342703) (lf 8781695110963702595632) (lf 18143619751945)) (node (lf 93091568007182266614972436) (lf 1135043453861691459) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348821) (lf 76973800620044) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 1153006175592333326) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696870927) (lf 783713205909569566) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311931) (lf 9150548923247225389096) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 1044933531652653104) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 1153043558988234766) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3154452519) (lf 1035935128222482476) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 9298023799943902789678) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 87970057289736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178761) (lf 6493992592248802672672) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p33281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26a2493c92712494a2e2d3928b1f9a16c49464fcd811a4a3c7e681771e814a3e046817902f63bd2946d0e30f6a1efc4d489a10e2649b41b18b7b0e561a5435f87a4a517067404685a703254a269048a84a50f1c441b08728a50b14dc0c08132a507287c12589f6a5030704209527f8e5646ea93ec88f11d149ee0df84bd00ed49e61ec84150646064293bc133105e20128dec639237949d626384f8a4e70f8c1588333032149c60ce808d005a00ac00c802108f249bc0c9857d07ce06445bf81ab03622582937c1a503622662936c1a5035624e2432c91310c949ae06382fc90e7249c4395269835224e2933c1a1035e2662932cadb035e25ba931c20705620c7c120526192d61ee44b94e63811a022c73e8e630302394a901c62d2405497e312925aa4bb02341d091d0a4b708242fd5259910a0fca929c3d724a5495e90582fca3db1c441b091eca4ab1c4c2bb87a9065e13f2929c20705b20ac2928c7110c621ca2927c71123d9493623c8471097d483638483432419492e1f28689040e0aea924c71106c21bcc31a8728a48f18d448152118df64842916c08b2425487e1ac83db05ca10428ddd21f237522c691e88b0a3430c6c8d08848a43f487c91652358f7e28ba55ac6df0dc62ad2435c3e124691fee3fd886a85fb0ba417e52458e261cec3d24ab995721ee45395243924222aa920c08d011607041d58166a47f4884085523d924e243290cc34d0e124862426c901109948ee16b921ca473105419082b0a46f02342bd8192a46b0234919c2f10e8e0dda918c08b05c60a74045802b00320b8c33481f7052d48be3368788a45b2a343e18ae0a457221c914c9131221483e1c3920ea44f489c57087b115b5489e3de87b71611489616e921ca44707dc14f41a38346262a910c7f9122d0c461778310a43f1edc3dc8a7aa43b1a2415a51fb811a0bc48fd521b8e761e1290cc2250e46485e42689011229485617783510619484e336829ca423199c3c249c993921ef44eb520f869a1c2417486e503a2483639182fb2417218c4875209a4122b6c3df8a7aa4131ef43e18a88a40f27dc3de8a04a40b03bc1f38190832f03bc1ec81908327064c1978196a4071bec33385db1c3b1b3c3c149d39c3a274a8f5c3e723d5480637f878691171fec44551ff890211c4046808b02d2059c1dc855ea3fb16f42ed4829922620a28fdc3d506dd47ae04680f523d5238e48088e292071c4437c83570e51209e49088268ffb1ff448186baa3f3218c41351f7910a218e4908862a3eb1d1c3d4486d8ffa21b418d51f3910e212e489884a91c3249c47051f1841a1a142fe51ef9052244c44351ed8de61ca2145c73b0f060a2c3c347f98ff220aa8f5c57d033547a617887130e8e1b6a8f3d1e703a6074452251e793f607544f0430b85de0c2a187c2ef061d47960ae8784a3c7437c3ab90d8a3c3375c70a82ad1c51475604591d523bf477c84c827f1d19477e13282671d4d477657e8b030f6a2a128edc08b21323a348ecc2812119475e39b836b85d60daa4e9cae913a600ac00c81f51402074c15f91d58116414e8338e8304da414a70ec08b0056006414e829b03ee0ea41db8a851c271f0457e4e0785360ea40fb4dcf891a09b4320865c9b8f1cec3d34dc5856e37146e782671b8d371615b827f04ca387215bc08b1b8a381c1368e12856b0ad419682b6963f0d7c8e94b1b963e145458d51d381e20492410c8fb10411e3626384e486130bbc18447898f1a1afc3c451d185e21d041ba51cf8e221bd48d94b7785e20dba5b6c711239d270e37e878a8bcb27244e985151385177e1e183fb0636468444145bf8e222dda20bc715041616fc2fc41298bbe1b042f2412182520c8c0904413882e0c7c2094b6b96da2d9c3db8b6aa39f0d8437b872ca39b1c042ed51cb809a463a8e4c12702a60492473c127031a0ce23fac7f511cd471e04582930932013404b51c5865a10428e1c35d0e5d2c5e5c28711162e2dec5c251c1884210f28dfc711237b0d8439751bb96062b543dd8a84a3730d641af81c489d31874475891d11c9138e27186c309d146de35f86d109c146d61428096849308242fe424384860c8412451b386c21cb25bfc0ef01da16042408034966346cc5988b3709fe2ce25bec0dd09c92dee1b1872e96ef0d8c3964b7596ea2dfc5c284ff16f52dd65ba8b7d0a062dda5bac5090a2a2dd28d9cb2b166a140c5964b2b8a12145459551b1841a16f42fc51af8dea1c9a8c7c08b231d094e0448252a35b246c42851ab901622fe47d88be90b31fd442c4853923a214a8c9d19310a546a632182a704a5469e379872aa34b08ec03c488f9236223a8d1c025003a01e28d0c92710d9467e40687f511e2196a8cec22f00f1466e428891b1009466611b807881af0f9c39d80d6a32f045419c482f923620ba8cac83123272474408519191e22334406518f8926025a8c6c8091087242c421446f88de11dc25f48d591ae23528c5c3c105d6092c1be836a89e3130427840d78e2615ec3e687a881a7034c06b8034a3131c541048338a30f0f843a38372a30b0d6c0de8122a3070f140d483faa30308342ff517f841217e28bec33d05d2075c1c382faa2f703c427b4cab8e1a1c3c6554bf587820f0c5fa45eb867a0dec1fa41e98b7217aa0f2c1e503d200d238ec7090e392c8619e83471641) (ReplayFast.packedGroup 6 0x68c782808d1f72022c73881a90302407c47380a31bf60e7494a41a9834634e4782808b1ce212042388479014637ec25f844f203640640d48999073a4a54473901f0b1a13bc80e89950abe131c27a439d803200841ad835900e906a6046894f0325068e0ce81a3035225dc1ce87e5087a26944a7c8e724f24a523f2c1a9033a0ecc20987e303510e764bb81a9034606741ce843d134a16ac4c7439d92ee06a40ce87e5131e104c91c83b1073a25fc94b892592f6092c4c348e7890211e42c292670afd10f60d1819d011a064c21e41a98346239c0d48a8903622b6a475d23d1249162648e88ea835306a40ce858924f2239c4b790e313260234240819308f215fc07a819107be25cc94b8699129e296494183bb2459253e2c48481011a06740c981a908f2239c2bf80f512e649e40d881ad142a2a144a79269024614549454993835206742c4927911ce25bc3ed90e292df1ebc53791ba91cf264c0d188e714ee06ac4b74a7791ce264c2c4808d033a064c93c81a914ee2ae62d590e294ef1ebc53781ab24c129be38891a691cf06742c4808d01de064419683270662264c93c81930352068c00c80210b56438c4738a6f16121ee457e84bd251e2dea537c08d033a16240c985a70b56438c077819107be0cc44c989730352022c0d7929714de1ee451a8a6b02da092c1dd8a0894df02340458a2b14c6092c0b683bb1401264e0ce858912e628540d18a89011a064c04592970b4e05b41dd83a713d2092c5284973811a49ca2c4c1a903460674240808d011611e44b990e3132629dc544898b1f9a37242c485a70e2e05a40cf894f035e036c5428ab90a3229ba53bd0e3034606944d489a50f72268438881af24d9264e4b990e30352120423c85851f9a26644c587bb135125ce0d4848108f225cc2c28fcd24de262a4b9c973131616ac7e64973a4da1ebc0d1819d011a022c2d585b11f9a4a444d2928d0fba05a40b689a10186036c06c83791326260c1fa86e3127347dc17e443d9f9a26920d4c1a3033a023421e87cb0faa2a2456d81a924ca48144d2443d887a4a740ce923724da253c0cf898a887b4874435819d087a48dc49c81a3034a4a5c4d2897f130e092c2ad897b07764a4a49cc19d087a48dc38981a31512262c0d78fcd1b922a142bb8a770a1a29ba21ed0e30f1e067421e859f24e224e484b443da4e229ea0d7c363234d068e4b981af21fa29ec93881af12e643f453d819d03461d3c240808d005a008423c8ae121fe1ed40c9927901de0644871857f06620cb421e50fd833a068c04690fd0fae065c87fc1af12e6120423c89990b0a3f3287ec1a306b6067487f41af834606740d790fd06b643fe20a83db253143f60ce81a3035e438c3e087b31272167c84bcdc9131524e604680ef131e06441f38a8c835f068c4b9874f033a1204046802d004211e40d7819324f203bc0c88331065a1e841ec857f087b1fb434c86ab024e1cb436186c109f217e4227843c835f25cc23c8481035e16140d38699252e0ad44bf92690b2a43f41568f40835f069c4b992710fae262a0d1c973035e24e48f581a30fae425c0d78973127247ac0d183db033a438c20a87bd0b3e0d746e489a0a12f06bc4b9893923d625840cf899892bb425c7a182ad21fd24e60d789730e9e0674046893907ce064419982b112ba258455e8a1f253629ec93f898f0fa649a42888ad4a53725cc93881ae92bb06bc49c819d12e61d3c0d6895d24e20f9c046819106660ac44a2894f24fe263c3e992690a1225aa93fd279011a064c389879f21c6263c94486950e5d24e64b9848108f2160494d41af92e60674240808d08f206bc2bf81931f9a26544cc89391352142c2b190ea835f06bc4b9819d090211e49338585253549a68488f3f055a43c2933c08d07b203d40c841af92e61d3c0ce848108e20234045801908f200a40d1819324f215fc38b80f5035e1fb4355872d0dee1be42af80e102d106be38b802d004211e487191bb24fe1cbc36184f9089a188421e41a3834629ec93389608347068c934894e834706bc0d1529f8c6a4a1a94ed27114f606b44a7529b833a02340c98fcd133206b449c529992e60674240847921c6263c2c28fcd13321ecc4d4529587b61f5c20a4b7f805a00ac00c802108f203c45bf4a6f897a29ba945c0db14e537260468f3f02ee3f224b9c97312ef02340458f3b02ee02947334973a516067494a8973131648e44bf8413252e25dc20a83d5130e092c1d7897a92ef022c00c802106b60d6449c897700ea01946e480a51bad48e61eb9238a52f022c79580a51d194a5694589730b563f343f5898aa5270674046808b02d90db6175836ca517067404681930b56067493c808d032648dc4b990e3131e2a343d88a850e22438c2d3872f0d42478a93cc08d06460c7c0c8498f811a49e24b9c19d2516438c3da87bf131e48dc5818711033a48dc00c8021097a06ac4b980ef06c62dec093928f8c6a01e24c7d28b21c61efc3da81a5003200844d489a1097a4874389926d131e25fc5bd86350d2a25dc03c806923c14a2e0d2928b033a023404587af0b56064c94687d513524a3c94883f506f205b2948c08d0b56064c1a487e713414a3e385808d033a16ac0c987af0116221c48989110fce12f44d0926d131e0d2436f872102d2146406d8992a51b0f041e3898710d6)) (q (ReplayFast.packedGroup 6 0x22da262c90b09891fc648587f09147242c45a48939216224a3fbc91b0fed1fbe48d87ee9143246c46246bb92121aea44fc9070d75131645384c488cf2284233489d913e119a44dc89d08cd21be45184668fef226c233431b90de0c6a00ac7f700291fce3f980148fe31fc400a47ef8fde0052924c08d032506be38881ae8fcb1fa43f2523d8e2a496a91cc71524bd261e26589869b8f1c4c6e3521f86c249428f8c71523e1470e3eb921ea35f1c448d751b38e22470a8d8c7112365460638a91b084931c54124413d811a04f2220c42108811e9638987a496430d24590437785e20dda1bac2f106e91eb638987ac8f4f1c4c3d344cf8846133a396c7110e591ca638887288e4f1c4439347ab8e261eaa060c2f501810c36177830c8bf71c542fd517f8e2a46022ffc7150bfd17de38a85f6a2fb1bbc8be517b8e2a45fa2fcc7150bf117f638a85fc8877108421d40978116025a56dc71722f513d638b84f489fb1c5c27e44f78e2e13da27dc71709f51b363668adaa46f1f6c92451f5878a4a328e7c631239d32ae3848caa91f323e4465c8fb119514f604180bb24ee02520c3c53d23e9061611c822b030e061419c522789de119c218889d123a224247ec8cd11f94896041864104da263a904c7910cf522ae02d805d0671117e31f867a847712cc29c85a90b0101fe11d807d80fa005c03f41fb8ebe15420f9c45f08b622aa00ec1fb003a07ca902c6fb0f1547d629d86daa3d729dc32f423d847a0ce28f0c859106d21c618d888d10e120c648e8830900f247440351dd884612128edd1050eae443a8c3c2f1230d46f653e8a8f0f6e2a1a5cac75f0cb92e4e5c98b870f6e2e528d3c59909ae32728cfc04700e90dce17883df06e534be3af8d2e96f71c445bd51918b3a154287fc2f106e543f63ac875f1ef50dc61788370a09f1d643af904e89f31c5c27c4d2f9a5e1972482c9050d75434e07783e30321433e01281f4a12f200440ec91d1039425610382b2a11b15fc812c71701ea13e240fc90b103d22ce48988b29fa3011403c4cd18e2e49d2455ccd106d2215c41a8134904f209c4554fcd8b32327279cc48f0b6612fa3cfc5af0f3d1e8e3d185849ccf012408e823300fd38863a083709c27109436d4dc986b6103a6bbc58f0aa1334622f845d19a135a608b807690fb23ec43e480f9102203a428c8511236217a45dc91d117534be47788bf0aa133461b48254961314e42c24b038e2e1c4c2bf4adb86521b5c2fc483591f620d23cfc79f0b091da63b487750db52a362e4906e950b0a0c1734a7791e223024e9c46b08e2272617a82f3006910fe8c8865c840b10848c48339238210fc1028479095e00d426584f6934301e403b835f0245264e10081e8931f123401f919f012923c646688f08b0f0d7c09345838b0e11d42c1498b88ee11fc2c046878d0e1a04242498781e613da4c1c71307c247d23d4c7130f5125de17780d906aa0c324b7c08d06df0bc41b7494f94ce1efc5314925a3ba249454487b1151924963dc87bf16110aae15585de92234a249048e1315a9235e4c589a50f7e2682452c8a508cd0dbe1ef836e8fb30f6c208472b8e221caa21ec92512fd0e7638891bc835306a40de847108f210f425f87d9073a438c0d4808d0fca235c0db891115aa26843d98b0310d648745318a2b01363bd4795836904963ce41d78a0092231ef49138999243a287c04d8f3f0e363d0a46bc47108f212fc34a84530d4218dc31582b511ae1ef44e48961143e239e03291e091af2b544e98a2a8fcb1c4447347d983521f643f281b70116395c0468e67090211e44d2818101363a8c51792250b091f960458e57011a399c0d485ad03763a8c0c089a48fb306a40e087d9073a11c423c84bf0fca3cac1cd83af14ce2814136824b1e8a28bc34882b48fcb06a420490e30146235c48887e515f9244666888e78c66470a46bd0e308a61f9457e872f8e221cba3f2c1a9244e4874517809b036e26923ecc39d21c611c40458479087a12fc3f28d771d323ce40518e2108a643348e187d9219d1f968fd8a67011a022c3f28e6706d23a323f2c47108f210f425f91fb14ce0e7487181a9003200843f283691e5635a405181bd1c2a01d48de921f244e2bf23f2d0e3011a34bc77a80a31bde114c7e491c31f9e1f6638d8afc887b07040d4439d8352103421e839d01161f943ec8a048fcb06a420691fb087a0e743f28a669057026c1258f2a8fcb1a9434c91db056a092c517443d81163a6479c908d0d4a1a6414e90d1056a434c136843c873b06a40db839c8fb31a9414e439d83521034046808b038206f41ce8fc31dea399c13486990d4a0ad47e8829d087b0ab44ee439da3f61f641ce8369087a1fa4531443da3f61f6436f843c8fb3022c00c8021130e0e0c1c28369130625ec7958e8d052e079c05180751c2910f638491fb0f5e068c046808b073a0da452c894b01ce148c1a787211222245c48988d711a620ac08480c302de151c2d2439d890211e47958181212a1f5c2c241a983521fac0d4843d034634e4782900921c6263c91c839d0fb226944d4897f0f620ab44d090250d2a470a3ecc1a31e0a438c69c808d1f72060404d901f146a28bc2d387b1203a28ac3ab872f0d42408a1cec1a31e0a022c1ce8e70887b068c782808b1ce20f6c3ec8415073b0e740518dfa8353) (ReplayFast.packedGroup 6 0x317290bc21f242e1c8a90cc61124314cf607884f8a5cf482c17f402f805e07da959d2b300e94b8e31b82428863128421847ef80a61fba3c0c7810efe176a8ecc51d0dc61c8288dc57b07ce1eaa862cf1f1ebe17247ae509f89f24b9c27b4bb385022eca84cd099218a0a0484f509984da09a488d506784d209d459a90989d4f2c9c753505f84fe09b482a4bb384d209ec82e4ba997522efc5d9837b17712ea65d48bb507062eaa5d4c37f07122ea2745c08925c52cd613691d88cc3037459a4659888e448a22cc65908b21982640c5c91d7131f610b82f903c531ee0798034966f13bc2e48c7c966b1c141874b29850209fc82f4b27964e434413d9066964f09d4138906a964b09bc74545218a422c9459a8b270a122ca259ac5110a163212592c52118f62c942918c808a434cf42908b350a3e2cda290c5250a42329a99ec5070a1a143c59c533b80b21284050533984f209cc13b8e84a5ab1b9496a53378dd61d82598c5c91aad227e598889f266e142c2828c9aa66f325428b8ca6913f147444f851119254cd629a8132a66714d42a85331808a0a322b8c7910ae110fe246843f01294cbe277843180b210c2996c173031a062c050822b054606dc173532b8a8a06242c053298a6a49ca937c4d724dd07ce22784be813f027c04e81f2a64f201404a48c9893a13bc46453258c82095a991c53525f10a3624c828ca64308043038222a63f07c40fa862912054c763d587a5063e1afc395531b8c7246c28f9c685041a17e239fd1f307f51cf639e873f09094c661e8879483d3180c0f45317854e09522f7c45100be17ba3e6c73b0f9a1e0a98ac6e50e454c4e39c836ca6230f5487f530f8e661e52986c6e9068e0e24935530ba0621d5c81b52218f960f943448dc682131b8c28e810924421c82984c3c707ed4c1e34187aaa60b1a1c3d346cb8d7a1b2c2724977877225da6fec065035637f2981c5150e41323637f89769917039c28e8b73818e04225b8c13b06e52dbe6458b7316e2180c5b74c8b991a18443058c8a991b323c3038c8ca6031efc1a4872124560fda6bbc5311aed4bfe29c84b309094bb620d92ec8c3318643fa8896a5fb0f9c3d6498b8fee23a432e48dd809a237223bc477131615fc1f387a6a5f72134433454d8a6a153297cc46725ef22fc2a552f584fe4282979c08304ca071c04a87f110114bc6937853125994bbe08180caa4a302ec29a9250908f211c47952ed923e18fc96e52eb838e077a974c53511354b9e25791c096572cac43752e58e8243fa949c49f25254b8e32082610cb64b86478886ea5bf19043fb52dd9126227296dc2a525b3190412952d78eae16742aa52d586861c7a969c0bb25794b463a383e10f4d0a361468096a59f0ab48c952cd917e119a948c83125214b2e28984ff08614b2644988328a6714cc1b6423d845a08f2963c4a30fed232629b81790ade231c4648831112604cc0048430899f133c36d52c586aa0c32961c0cb2583209446152bf899613e243bc5390abd1aee43b86baa57b05e429b8132a577190c129491f893e247a456c8db11594ae609e92b787c21d1c1b852b5823622aa959c02503ed4ac605d80caa55f18fc32d45ef896217ba956c58f0a954aae0248078a553208440552a7903e20ca8eec6f923b94a960c0853ca54713bc217c49f0bd210ba950c0bb12094a76132919ea537224c45e52998d4e1e1a94bc4ef0861467e32181c7233d4a4e321889aa3bb0d5c39541878ef61dac0c391dd0db522361ee888ca523231c2b7400b801610ca947c3e10e8e1eb2946c6a30bc14a2e41a8466a51314d409b5197823a465a937c53124dd4a162cc871b193549fe2b792779196225230bc61b03a6185a3ffc88f0ffd49d602f8076a4e702ec09951938142464c129527189121d5c330526f8b1a1532932d1950141498602f8034a4bf12243ab865ca4b7214c0428641054a226c0098252a4a319040e38015802a2292906c8a3117946a68d48252a36b22ac03a51a990b62292440c70b110224aa8cfc2ad04a5388643b892c96fb00fc04a479f8a8a1e7a595c8fd0cf1263e4178535131e04ca4c9c82f0a6a04dc4c7c0110fed24c629a8921817604da48fc5e9086524762198679123723f444b4913809208bc03a4119822e467a088c11102320ce2485c63f055219ea2f7c5ef238108ae115823906712426041898e8a7b00fc29e49078dca48323cfc4b30f3d1e8e25987a2920b021c94249018e1a264a47dc70516f9237604591b4913f148c59542518112094212bc08904ad07a638681e88bdb1c342f64255811209523cbc089235113c638784f08e431c2439047258e121c9238fc7090e3d1c8e38487228e171c2c3cb47998e161e623c9c70b0f251e6e385879a8f2b1c2c3ca4435883610d209cc087027104c60438130826f021c09b4135810e04d2217c41b085d10ce20d84328267021c09942fb85d20bea17fc2e905fd028604280a08863106c21845eb878217aa04ac083012922361788e2090ef223443b484f911a213a416c88d10592206489889e8637244c18d40159102005243fc88110fd216e440885a908f22044234839910220e2412c8811049205e44088169137247444d4841923a210246dc90111b920664808818919b248448248c59242247a45bc92111b521d64908874916b233449848a791f6))) (q (q (ReplayFast.packedGroup 6 0x50488587891fbe0fb43ad91a70b5a06e40e0914303022cf28d3cfab227644c427191a6a62f0e745bd8074a5570ebc2094797838e1e5a3bfc77f0db5472629c84ab239108d6180823503e147262d38584979b00dc5e690dea30301341478096a19f11f4345439187da0e426cdc643262d08fe1af91c9066608fa636c5ad097d314e05a9036979b02ac7af4bb186aa0c22129c643038e099433c852b04a52eae02f807896cf135c8984b5180b2247a58bc08706d2190c4c94b15826206841c745bd8c5604a2219c27b012901b68578ebb04d2442a01bcf5f00da38ec35791491b3610cc58b806d1c761abc8a48037014602a475d90372692054c83b81bf1f5644c410c8103162910ce58b806d1c761a748a786b122a21abc8a4803708662d448928449093e17a45a2889711fa1fd45b382e70b7a186c10c9077050a2eaa5b3c2a323e219f462987bb19052d4658b806d16a238ea219cb1700da38ec34e914f0d624544357914908661e448a184ab097e123c89d91312366112c38d85991909005e00b90ce88672d44219912496a312a45e64b4d804a105c8e04433a29e4524224849f0bd22d1444b88fd08652c5e35891510d5e45245a68b168b7b453c8a491250bd22d1444b88fd093e425c33b87b70f722d9c63386110bee16f46324b17897a01b471d86b10d5e00dc5a882d7162e2eae5d58eba962f45249a48b17043241da5a8c06d1c763d7c5d8869d229e1abc8a48f5f094e12f40368e3b0d62454401b934920ee086458b825905c642bc321919f055a214c5a88b5511ea1eec33d4b17a31e2c5c0258faa968b127c9a24b17a2a244c40818b170b3e166481b815b227510ce85786430ced01b634e914f0d621abc03682d705ba4d7475d8433168a3d7a219c6af22921ac48a88433169b1c6c8984433806e42bc03682d70d5e1a74358913100fa4d7475d9149229e10cc5bd8b4d191e2f2c8f8826500be4aac83b4b4da6ba3aec8a48445224a12a402f8079238201248c0907704ca2f6c3098b4c968b129c15191490866454422184bd089e44c489291f10e36016448f8897113223f440b867d26762d14052817316f6071481b406d8d3a453c7af935f00d92d1663687bb196101b67af80370d3a453c357914908662d1475d806d00fa113c89280590886247c44b88fd094e19e484bc643215d2d16253934926ba42bc83b8259055a190c8cf88ff8cf214ae42d88fe8867179c2f49125030b12a4227805f238101b634e86af0d624cb47af909722924544898871b16f603ec8a78f5f094e045c08a81852276123c2d9935b096a113c0368071224a17a402c8433112a2264453881726ca2b5456c8c1f196214ac04d85f7082e13bc5a286d5006a450c0c480c0a6cb45448988593228614e49b281730b02334499e855f0d861b448f25365a24a01648a784a701424d7e15690aea6b716cc6428f390b2612ac8a1532da292110c996913b22624d7c2229037224a12a479c532d9ebe061484bc0a5206d08e62de85f6830b151c8a89149022e04747d591310e5e425a01bd361206e1abc358914922a208e489d8037030a366c71d81171f5644c48df909789c6166438d84d7037e326a0c2c0370d5e45240c28e3b1b37112c8984bcd9ebe12fc2498bb181463aea0c2c2e1045e4d7483b8ebb030a204e13290ae830b3d7c1179077006e110c11c913b0d3a1abc8a482e126ca4d7475d848b229e017c03b80471f562df4857880d10b24a7201bc2390d3a453c35886af26c240dc17082db1ebe00dc71d822f26ba41dc75d8813030a0164892844f215e09941568b9a902744ec8a89149022e01cc84b8faa830b08e489d82e1006e38ec9ae8ebb091608bc83b80410d3a453c35891510d5e45249b09037030a055488587890eb609ec04a8bcd100a113c447891f2249061601b8e3b04721ac43579361206e0b946cc8d9b1762204c0c28fde90274d8481b82e50d5e1ac411c80371c762ec40b98fab0d3a453c7af84a7227645441708d991b3614d405d8133106a20c440988c7265a450c9ad857097633eac89d91512292071489884e3237e12f45d85097a262138c8df8bb189ae2ebe38d8c78806f3d7c9b0903705c2084c02880a31d76463c8e58037009641dc0ac81411f56442c7ef80bb05f22eb40819130975b01ac84b80c884731abc3589361206e0b94170815b1d764d9c11c8bac8fff1ffc0354bad9c762eae0518f5e847308bc83b823902b63aec2d9915102ba055c88583091f5609ec17c8bad17562ebc1ce87c317614d9e8a484431e7212a49b2d125088a44c29b1c53502ee04d29b0c2e126c238ec0548f5ea6c34d7475d935f814a3d7a9aec045231d4d6e2c786b122a10e463ad839088c31184008846326aa0da49acc83726af216412b535586d204da9a9c3530611176618181f08ba717642e986daa6a31d7c31f843ea69f0d2c032821c90e30bac1e58870a69b10dc31191f0a6970d5406e81248bdb08042dc85ec90df021c320826b06d2119c437883510b204dc0079324a693124c46e5347891207ea9a2c05308652dce2d384be93430f5c15946b7892607ca26fc44f00ee10ec07889a089b711b425f431589be1adc26d410f86822dca075c0eb09e1041e0878315020d4d0e1a18720a68314e42c0533f92321c8a62ccc590a32144c6344c5d8a2a314262ccc590a3e) (ReplayFast.packedGroup 6 0x9468d6882f04aa0944232800f026d05f63d7808b013a3a7c749808d1cd610f41b483791512396c67e8cff010205f449682ab05ae0f0c0bf8944925b10f41bc808b013a3a4c0468e6b06d2396c0bb892d05ae2516508896f12fd24b6045809d1d261a4c72d42ab887a0de4040808b013a33fc67e8e931cb602347358a8906d21ebc0be8e9f05ae0aac349c2ad0d363b3a155c94505560d1c496888b07f50aae0468a1110d60dd44b78a350e6225fc0c0870a82fb02344a089e5068e2ddc4b783dd12f627740bb817d055510f6544809d01163ab41da83b9075610f450289e907823b2455a8a0106ae1be4396872b0d261ab474f46939512022c04e8ead076a0eac4f48ec9087a0f041dc8a05156a280437c83570e561cb472d8e93057a0a9434989dc9d930204544808b013a3ab41da8941075606ac4f446938d260ad2722c5b51da137368f7810695133b24722809d01163a4c5448ecd04ce3a2418282611d3e096472d80810042244c6e683ab1fde0b9c05486af0d3a1ac473c88d71da2249448883e50b5a1eaa7f7c081013a022c7498a891d9a099c744802104c23a7c4898ec91c8a0b6c0458dcd1cb63a4c054869d0d6239e47678ed102ba0ab47638757145d3b261dc8e449c9301946e64a899c8a02740458e930d523a7c12d8e8906020c14544872d0d3e1caa544ce45077202740458e930d523a7c72d82a51c8a0eac54486a51da13916045809d1d263ab412e826b1d3e390e3548ecc9bbb46340f04b7f84ca09b48414ab58dbe4c02544c925243a285491a8a2a94f71ce43854a7382f63fa250fc7050f1926fe12f904892a7254c12f82692199254e848827521391cfe0e681ef0e7e29fa49ec7390ace1c2a02bc6f911ad015602a805706351cfe1a2873f043d24d61ab830c91af0d5c396466182d2151c3b1453d86ae1be4185443d876a0e7c4f2409d813a3d5a1cbc1c703b5027604080a7014602741cb826d04ca14f421e8e248a7b435c040802112261aa484143978042424470c891320b209fc35490b8813b429c05180a70cc2389404e8e0f00820e5c40689d7087b1aa472243978146029c7128859253a1a749b2409d813a028c0538e25014a3804205839701020c0c6f3815d26be14d424592a50a7a390c0b9843c8cc3029c86b80190102008403a821305ee244c83781c70082076c41f91ad253a1a74899409da2060204010809d04d209ec13a8f312122416405189131c3102761cb8081011a00640108661014a028c49a858f00ea38647008369127a47ec92e896f16ee0dd40e2831f0d7e16d42d6872b1c92027446b493d8146029c7128e1905ae1a7450882ad26c924d649a89e506d2429a49ac08d12de2ddc4bd83dd01362772330c39701023cc41b486610b1e279443591fb24ba25bc50489e9140a49b43da8f0d1ee616d40e246618032008403a8ddd015e3c34330806500d2254c4a591fb12de12f40e24661936e24f48fd896f00ce071425e89be8b1f022c0f382e1052d10f62d681c4872f02347eb424f8e0a037c90a424d872e47ea040c0d9010102760c080a31c8502661ee8b76812712f403c40819d92023404880811df2024c0528fbc8127023404880811df20eac1dc8ec9037e024c0538fc88127023435886af1fde240c4884091811a022c539408186aa10f40408123065e0ccc55a4081887a0ed41cf83ab037e06d4544858f025e04b423c8471097e3b2424080810032198449a8a7b13ee0b3c0498091143e06040518099013a093485b90911c3216142c086b10d3a113c1f2933d0da21e9a126c24d049e005250fcf311e7e09b43548f6e887b0ed41cf8ec906aa006421e81bf036a2a242c78661143e4a0c7984a1f8032198404d8a1e8b1f00642c78998887b0234045812302d203bc5bf91ff087a40440528f3096ff169c5bf51ffa3fe3c340bc8f6aa3ff06040bb9042a09309e485c4ab585621a7415d4a898032163c52c4a7382ce06fc9b3816e93af09b44d2c48d012919862c7812108e20234045802b08f20d5425f845300e626948ff81670e0a19842ae84e5076a0eac39681f50daa24448e686a520923b440528f72934b023404581688b1f03649b384e301b20d540ce81bd036a4d9c046808b02de0ee41da9369061e0e7c1bc8471005611e425f858f03ea18ac895872d1222269455a8ab10a922bf24d2ca73134a28145448a6715fa275c1e582cf068a0fcc91587208b1f120423c80732256474c2c0858ea6d30de424184710dba1be43818305122219c489a86b1225629cc5028a89059e4752539c54914e62ac48fa9300a6cf0364240847106aa05741868c8d0e0a157a764c08b1d65163e04593671b9a3b2472d858f01563b443588e9ea6cf4d9c05180b11ed63cfc2c786b11ee54d9e6ee8e43014e163c71286b11c9126562b1856713294d960458ecf1c8e028c7b8535f8116390476380a31ed14d6e210842326794d563e48a6e8fb30d743e987d8a68b1bdc2df51a78f4206342c248f98cfa23e42b64bcd96f646fc03e4b3d902e233a01bc03721be2cf475d80a71ebd2cf659e914f179a38ec01b90df26ba09648d3815b02a605640a0913b1f56442c7ef80bb265a42ba8cac181120a465499d532d8a6a0da49aa91e11b35469e01b90df206e02b47af4b3d806e437c34c91511ebe02b405390371d76056c0a9913b02b2)) (q (ReplayFast.packedGroup 6 0x49e3198b7a820b030c1dd8a5d06f22914046808b15da1bac39b866081cb0e8c52e8379011a022c39c83bb15da1bac3da82fd0ec6030c2a38168818b03f4092819714fe023454480c514ba21ac1ef8af303220f1c0778054818b022c07e8125005600640cb8a7f151207dc14f8379148a49242b09279139a0d14168808d078201540778ae50322048c0938a2307ce030c03181ff15e603142f587af0f721ed457481af15d90316443888310ca212c49382fd044a29ec37286010f5e1cbc574405581160494015801903ee0a7c1bc8a4505d227340cb8a7f068a0b4449b802112ca01d40d580651b860fcc6fb8ccb1c0a37446fc848d0082221c02a8829018a041407292f2818b010406292f295130ed493c896f14ba093416ac0ef01b2048a126c9cd011a0064010896500ea06ac0328dfd1bda0da46fc4197939a0234045802b0032065c0e681f70752093414e8a5d057a0b541758a2303fe0f2415b899d24ce0f640c88ac101c603bc3878965069646849a742b7849a297404d82b7033e069c67f8964856f02347818f0706d23bc20cbc08b075e0a7a092c9cd011a00ac00c81f5024a0adc5448197133933f60778190951327ec046808b19fa2a247368e5502ee399267ec9fb23ce33f458f81a719ff2b3c06c924099fb2ecc13f82650756428215bc9fb0d26006401581f523aa049453f82e7056e2b944ce81a5163e09fc1329014963f022c73782671d012b9604690d2856f27ec00c802b03ea29fc0458021151239b472a81b101522b3c04982b6951329ac0528f2704da3c62535d00704da3ff2531ca6b152e01cc4b285230a2e298a535c51f0a26298e5748b6d155528d63729342937f08bc0fa49b78de61c9a444c08b053a08bc14f4099811a026239fc3e50f550e4e3da831b8e661c2a07ec0fd14fe070407e8a7f072611c40458479097e0c6c171843d875e0a7218dc9fb0d260c6c31b82e50d661f8c0d4431b837a049207ec39308e200ac00c847901fa0ad418d8acf097e1ac416b86af05b627ec4e681f5024a2dec57489b7087a142428a8ac1155603c49a68cd115ca113c305934b23ce41d218dc39301fa0ad40df82d7056a0b6c092c9fb12ca022c0158019004227340fa807500ca371207ec0fd144626fc1e18393125a067435882e10d5e27ec8df8ae9069226dc21e83fb110e219409289650a46149456784bd152d04968df8ae9069211c423c835f037e2b3c25f8509146a01cc5608a4523a625141c380c305f903f651189bf07860e4c49683e9033a022c0158019139a0b9c35886af068a03f40409133148a07dc14f837907e6221c4449229103204944b28b7b15d21b949a187c3037e2b3a092c019004203ec0328075016e0ab470c40fd939a07fc1a289bf0d5e1ac41e18393125a0674045873f053e0de41f9888710ca48a40928a4501fa2ba43938b7b0de61bdc4b28aed261a2aaa07ec2e9245221944e683450e121b9418d82fd01c603f44b281bf249a2b3c3e185090a2a4b545608aab0c16334421b8ae4824b0d1435891dd076e2ba457681250dbe1efc25e871f0c2a2a5a39fc6af0d6227341f4819d0056006414181f70fca2ba409285b3097a1e2454b8aed0c2a1efc39f4125a49a2b3c28485150a462b04555896501e233441aa80dd089e04924dfc3c3072624b4015801924d2253c4df892503e926fe1c9892d129e07340ce8471011600ac00c8479137e1ebc2da86ab159e12fc51a8a4503f20cf414e83fb06f2221c43282fb0dba1b948d88ae8946b28d457486f9236128d628485150a462b04555896501ba01cc58f49bf833a438c4bf91dd15d226de3df87b90f862bb45798acf0b5a49124bfc94f039a022c0158019148a0cf44a281f9053a0de44bdc3f323ee0bea4a7c08b23aa0a6c4fd49458dba1b9494f8ae8925b0af416482b514450e4e0ce808b0d320e4c49682bd053a0a6c1bc81cd0d2a1f9457483af14fe0d2416482d11446273491d81e715e629141e387b90dca0bec8fb83f6925b0e4c34c808b0d2a1a7414e829b21c61f9457483bb075e2bb43df8a7e924b022c14d829d00560064491c3b503ed1f96015801923ba46fc0fb43938d32022c4fd869d07263a6c349c2c3059e0b345118a7f24a627322c8c08b1d4a438c38d8e9e872727ec238802b003211e42c88acf097e0e4c53f87e5037a2ba44b28523010226fc0fc91d4872727ec0158019059e475487181f50f860e4a2c8c019004212f40e081bf152e01dc53f896500ce0b3c711443d81163b4485e826d22d50e4e1ce8ae885ef48ac9a142ab811a0e948e8428b924e1e520bec04324a1027639983c710c2218c3fd8927110a248c38583f70b221d8a040c08d01160bdc04e8e931cb639ac544843d06f20da404082bd054a094443c838f07260fa41f683eb0e9e3b4473c817d05160d5c37c872d061a055c763875f0d3e3b32145c7ed10d64874508417d813a022c040843d15120bdc749808d1cd60da472d82a504a221e41c783eb1cf20fb4722408181160274749808d1cd610f41b48a891d3e05f476891dd01020a2c435925d12490a2e4f28a5114c6253c3dc87c30dfe29ac52c855b05150206045809d1d260234735843d06d20de454480810032008412689e51296163c4db80751c9105f6045809d1d3e3a4c0468e6b087a0da45448e5b05ee05f41c788790d26) (q (ReplayFast.packedGroup 6 0x1b1436b85db03ed37de1198229067137b62778c8c9b8b03bc19c4c8b8c86322a6e1c277172935a6423865e931718fc4c5487f90fe23ca67fc3030779332e00780ce991b05e429b856e9653021c5944ae58a8a2b92645c2a70cf131f617782f303f131b60b88ae502d92dfe56d86d9232d110638a8440966b071c95d4b298a6e1fda58fc53702f204d2579c23300e92bb645f8d768a5b1c6c2964ae9803e00cc0f84ae5817e04f2567c71701ea0ce2560c4a324112aae0778122952f0c0c00e458f893e163a04ec7b301392a26140935094ff010c63e4a7b84c2496a4c9c0871325263e043898e94d709749964a638a6e4a92084c34f021129761a08c8a948b02249494a2388a64692183c343060d1f968d787e48b5f16bc8d34461802611824fdc4a1265d19662258658939b0de483349bf84f22ca24cec2791669261e140905e920f1b8c98144c5883a131246bc2e9120d126624c88d681fb0d0c07e4393878e0e4a4bfc3cd14f51ade25486b68bdb181c2f6497786864c524b9c3cd262525962458b7c8f3f06243cf49018c0e2402127c3ab049d1f763ee81ae92bb1bfc4bb49538e2e261a4a7c6f5243d251632182569057017c227882a927b08dc03e49378a6215ba496c7030bb50bb617682eb2511249602489be91cf12a42278f388bb3013c2ec48d7852a025a462c59509de12742b7488d808e35a2415c04923391e6e02491988bab17540fa479586c61caa3b1c4a90875137e022805f0952137a3b0c4af09091cde42188548e0b1214349c4231c25198637b87268b23106c298849d0fed163e0428059088a4bb22c3c531258d15e6224891e8ad712ac636448385524652238c0bb23290fe61d2888c873f0f3439c836b1c421e52183c0fd24164b5217bc49d252d037638280dd2589024606c809085ab1b8430882b7869a1c7a155c34f23b1041e0328106849b0f3449e41678cda0a7a093c6e505ed049637b931a81331bac17e40818d7e1cb202ac0550d4a02040938ae88103059c0408055090611c40928aed0ce2093404c8a5d055629fc34886a5056a288c16389cd23860d642c78af3082229143d883d90706267404d8f5285571a444964099a3f6026453f82c91445093657681a914fe1efc0d1412582ce020402a866d13f61a4c0928a7f0fc6438c35086910b220ad44a98a230e362572092c66d13f61a4c09281a38d4a438a0b3c08100aa059c0d18ae905560a44326866d15da0ebc53f87bf049a438c34682c905a2288c93189cc855719343d787770d1e09341d78a7e849b0ad45118aed0dbe0de41a4892d07860fd444288c507461d8439b8a5c8347059c1bc80550c9a049c3d7877715da1fa43f3868f0fa229fc5678af3125a06c41e3873307f222141da88c5266e2912093c127032f18d48df4127803200844e6819700ea049c03c419781020154350869123662dec15a8a7f12ca288c16888e682cf015424184710ce21ddc3be816715d21a84393416793f61a4c0408055090611c4338877721c604941d98a7e824b1a4c3e187b9159e2bcc435921d01ae2974511882b133903f637282fa81cb1bfc18540818d52015604580fd00aa039453f812502ce02040d281ab036226744b28acf249249e407781230af2161c06d8ac1045e01cc5558a9705c214044fd8e8916fe4162040c167024a03f402a808105c2022c015801903f239b4015801913f607e4535416781fa01540728a7f126e02340cb82c9125a288c344820712e60ac4579899d07ba069452e81671cc6029c78a8f031de23c44246812f0ad63a2a0b3c0fd00aa039453f81970592288c496868915e6081c15883dd14ba1ce44b991f50ce6022c0408167053a0de40928a45067a15843cd89290d32218c4a282fa832f022c04081670536039453f808d0346406c7388fb91e0a028c6fd823714c62b3c0cb899d23ea06044bf85ab203d065e0d1924912e616ac51183c312fd059e015801913f607e434991d4824b03f402a80e514fe022c0e681250536253c16789fa824b015409282e113f5049607e812502ce099479a80a52029059e07e8055024a4d8458f41258116041613f82671d210396040802b003203944fd81f90d260b948ea40e581020ebc9298a23011647ec52e80e505be0a72072ca45011600ac00c89fb03f2092c1c0905525ea3a3a040c353010229fc9298a2307560adc4ce83d905ca103a062c2e1053502061a980e5018a0de404083b5073e0ee44fd8a5d15da1a4c082830701b2037c4b28aab0a3a146c5748a970c72235a082c7370782022c0828965068e0fcc441887323160dac51182db1ce2408c9128f8c820b022c046816906a60204090812300e603c454b8ac10a0e14045678559155503960d281ab133a0b544b240c5811a022c2c789fb01ca03140d5896501b2059a072c38b06fa2bb492e8a5c818b022c739902b04da402a02ac0fd011a022c09280c5133a01541da80e50186059a072c125032e29fc0728aed034a24940828a5d10d602645798a230f6a026c3588f16820b0694126837f01b23e3a072c2ab076e2974646824c80ab03f4092819714fe03144ce81a523ea27341a282d1011600ac00c8a4503ee015414f837907e6221c4428865118a0e8c0728af3020a0bf437286eb15d22bb41b19354820b29fc00c80210186048403c81050f5e0eec57687bf15d2) (ReplayFast.packedGroup 6 0x17c21d8b7f0f360124733807700f2274c08a820507c60f9425d846d08d216148f992f58daa2b6a8dcc3e3057131761f18ace96ff2dfc0c2868505ae0ad262ccc5918ba31525bfc44f08d2017c21d818508da2dfc197831f07ae0f8c1f283dd237206fc2c2868515b61b548f992df8d5e0ad28dcc44f08d2017c21d91d50922123c249846d00ee071400d85b50b5a04f427b816f0d861b4418792f496ff0614106844f16fe06d403e82db0d0a0ae25bfc44f030a2dfc03e84bb237218944624b7f830a083438a844f08d2017c21d91d5091e124c2368115037e46148cb8b7f0b0a0bbc17892df24420ef40b742d985b20d64756534b814e41829a1c27f04f241825e4c1291d724cdc5e4933f806e3a6c1398e86a66f00dc2e48e8697932f645e4860917b549de68f8d7f014e340a764c0a71eb9231616d8ec885ef0bdc93b88c48ec3151404684210ec14cbe31f8dc38912370a5b9c4ab16e54cb60228498a64f122c999531b86d2094443c838ea4ff1294277927f086121c6073852510e24cfa98ac7e90c521ca2709c7bf1c254bee17d92fb04450d061a080c705fd4c4e31087270e5e1b0419085f8a61b18a48d75303a60609d41389068a607432c13d9060a6031ce41b54b6796ce3eaa265c4cb01e6030242dc6f70e5504de41c885b026d4bd63c183bca5bf151417882f525bd4bce17982ef009a0a4c0f852eb855a359a6afcd7f04be35ba322cd5f1b6e4a746b744958c8a125497f42bb85760b9a694c25b19e5349e17c8d2906d2349a96fc1890279339e671817719cd4b661308cf2a58f1bac04ec09d05f535ce6b982a70552343295ecda7042e356a6b9cd23054a35ca95dc05923254ad633785e2a54b09bc12d8d6aa4db11942a951d39086076a680c08b1a0107860e3804303c1340602291d299cf05cc17882f519c6339c0bd813d0a8a3402422c22f10894986230926ca3a70bcc17a842124c12c5e417848904d6474c58b4cff850633fa951c48d050245aa007c0cb001e4b6294bc2490472105c0fa5209a412225a8c6c1c7011246322bcc88f1035014e029857890ff0be413e875910fd463605d83690fe221544a250cd84c6433258ac2f901760da44a2885510ae207c41a887d162a4922866c36912892d1624490cc8c3317a422482190b9218645a247ff8892014c10c87ff123d21fe8c6887f08b1196e48f927d0cb505f6244808902f923de3af85549127109c32c84451c71002e31f849f0cf223d447b88531126002c96c529393ae214c00292d8a52301243578287a34a0a1c6fc528b8fea186a944c8470cb5323664692d2a4e714dc9489272a507259493cd1ab24dd15ce24f87910b2613bc2b9526d8a6a12244374433808210ca934d1e11241499e2b18676a4bb030436a85f6a4b71aa483b52598d5200da646cc8d119f20e4467523b931e22e259ac445254523fe32188ff16690416082923b1d0d36f62e48dbca49b3ea49268fa0a4a7278c0ea89fca4a31b443c2524d888a2dba3bfc5c90efd492602182f9019103c607884faa48321fc8c64945838e251291dc26d20ad48d629b8369038e190c13193591241487e90f827b04d2415a90fd06904ca426a0f0c2f903c1485e90a8e6100863a1a90ac041007e3e526eec2f91bba0252905c26725d54666135919899e733cc6788338908b01248d24821904221126decbd91696182c5ed48c98b2a23226ddcdbb1b7a0ce26a7cd7104ca35826a6cd4d1a9e0ce2904c8fd0ced2ece0ea861111ad1dfe13f863f12111dbe3b7877e930f261c5d94257827a05ba098c09520920da44068805013621644178131026a003c2328256a3ef473436a84e4a0d70ed40704bb397664284132906a9f9b1d6c7e6452d8b3214b28fac71b194147be25e889e8ec7017c2278762a3b30ccc1908122a3ab017c227888ca3a70da422d445d8a3a145c5eb445b88b6117409bc137001e095a654c5930f2232a22b8c4a70a6e06042b851b1808e01e495a807ca34f477439586f503ed469617782f303e12eae2278baaa3430864975519d911e20122ecc2830bb146661b49325001e04c28c8c7b1060d46363ac83ef072945ae3ac8e54a1f30d3490b4a8588162a12873c86324b1434e6578cbf0f8631aa576caed101543363ab8e54a17b240c0fb50b98bc618ea85bc8bf0aa5336e041853725164a8266cccdb19b20ce284ec51d0e45420e31f90678eae195a82fc63f0cad417631f9054a0b347740fb407f822e01fa82ac759087d2a5e1418a9688a311445d5504986d20944993502b8eae464243bc48f0b4e21da808c36904a12c262d48b08a0171d5c21f4b29893a2ca2803c425039600d27fec20d0bf93fbe37d85e29f7309c412f905c9f1f16a429c87a29b370da46cd4f53a56e161279ad0f521ce17a487c4f2784ee1d7c22c4ed1847a465c03e4ecf81124b7a278c0e909e11f3e3e78dc695e7012408e8af29d93081c1204ead87ae1042745c05305ed3a0641892bc9cdf18fc24f87f69cdb18fc24f889a9cd709dc3af898a8f570f6c3d54e638b3a398a732c74906e92c7e1b48b1e9cc70fc43ab87c69cb71904130865c9cab18fc32e48e391c62452724c53710dd37ee0008dfa9c8b0f64710c3af081d384e1c483069c0b0bbc17981f69bfb0c8c120430983ce0d4c1da83089bf7223c17b4c8b8bd2322a6fcc2ef05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc025828d269204a45774b47807a4682577cc670096124c0a3816102be0a340a9808b15de3bc46248b7706de0f745a38c25190e026c78784891c913bc60af81531de2409a7dfd0b711dd3bc60a381531f760da48064e4995e239945bb837507ba1d2c61284850136126c2558f111e0e3bc47248f02990f442c7df901506d231245bb83dd184a026c78a45978b3a167c2cb915c98af321c0d88c56a19331ac0d28b469ff738340548f1e92a71afc4a94ff78daa1b042704b3b8326443c81d8ffb21663d8c1568b3b02f605dc7fb4ffb9ff643248bc926122e9319e025816102be0a34630c6b10f11316e6338c5b09fe3182912c4212449495e15692baa49b47c481b5225895212128f8c5c92001254e36785e28cb344bc32c8e388873254c01a843901ee13ea461c61303aa41d23b5c13711e51c1609b88c28cc71dac331877b0e09477e254844d1e7146a609b88a4a22b0604939493789de24da868d29b24dd24de99488cf126d42e6133919ea0a7124c2b5417d80b205f262ec159053130be0ff82c700d20892072c35301c92b861038c5c95971f4464f4939867a24e49844abd957a442c3ab9114957b1d643ad916093530e341c28c2e93331b9492b92d4932b26545708abd0ad226624cac995159615944d44e8fa3be414a742c37d07160e1c6184987a216261c74282671d1d3a668859339137e3a62850d28b112d2dfe5bf9083842a382e10d907496ff38bc10b8e0a939b27345bf4fb98912420a7c7c48b25052ca620d8b289c8b06dc7224a4588362912485c4a712151e5e12d87969d170d7498a43418de20d02737c3cd26012dce2478b729c3b06347c740f381e64afa653c089235123e625188f8975b00ec5d64c95893e4bb2649c7430909200e3fa880298ff111c7454c59830a01143128baa8fff00f43ff4bc9883639ba5bfc99d2142097c8684451846e11425bac48915db18fc97092ae924b0fc4887491b8d7e1ea2455c2791f71008e25d80228d93029c7b14679814e437a243cb5108db246c234c5e90c7e127c33c421d8a6a1634102c18124fd008e2498023040a0b6c9b3420580460b6c5bf848f022e138c08a84b9040a1244249846d090e11a410e83e307ca161427d86c918e6065c34c82b48d9300dc9a883bf04f2029c7ad8ee925063d621dfcf9b09ae4362158cfc721b6060479d421da69a008e1028c9523e22bb402481cd091e2dfc08b84e3023a045425c8491092611b42438063004601e436482b50d322f3445582b1033a0efc1eb83e317921e8c1bc84fb18e62dd410e82d118b122ae0248df911560ac449283e30f4522ae5e48d9111552f261f183dd04ad0ac602e82b0924b050c86b8037225a3d5c7598fa31fae09e45314923924607d2364caed009212e403c91a3192a12446fc820523e207342478b7f022e138c08e8493033a018c15e82d705ba324c49281f10b821c0c2ed92c50d921b541bc88ab267a0efc01b821d1d663e8c5bcd225214d08766398b7518b20d141f98887109608741008b37191e31fc2848c82966f144c2808519194d2bb65bf811d09720814248846d08d24d7c5768b370d561a545e4872b16f245fc85c4b798daa1b3c5bc4bc98d861afc5bcd33d193e15fa59bc491025208148f88aed09724d7c5bf8115022e123c2498037166e2de49a88bc905ae324c92684d720e24da489c4bc99792135c70e52df814e43625e4cee91787029c7cd4b798922124c9b58eb30d3a4d9259bc491006e04a48f8848f09c612e459b912f26da41ba59bc48f0972138c8f88491025200dc9b7849316f2485c07d846d08d22cdc27c86c30da216fc92692df0d622f0c9aa8bc902860a829b7d07126da44e25bcceb91d0e32045bc4bc992ca202440f80cb01763f1c0538ef697872f249aa8bcf1786147c5e952df993e06d42c24c9f8d120f943d34b3788da11a42bf8c730fa22dea576d35f091e2dfc08b84e3022a12e410284910926121c27d8aed006e32548f8812925be2cdc26b8c7316f61f6c64f914120e64db62e48b78993f135c2c68c9f192e4d3e6408e86966f447c8389139166e44da96fcfa91f4e3e847ca8b37888a2cda70ed0d9014e3d6264ac69525bd324e35786b116f531e619f92fa98e7324c63c8c730a3e325263cc5070a1231e2593c6fb1c3a178a011c01b004601e24dfc9bf164d327e2c69283192e194c64e4aed96fe045c25c8491091e124c243934f193e2f3475986af15d9327e24884930d561a649b54b7998ee2de43068c9ea6d700dc7598fa320de44bc3bf9132a69f4d7c102934f0922124c35782d723e204a4759803720de44bc9b4c27f1b794d3e249936695db2bb487480a71ed12bb6896936915da4d3a9b4cf21014e418a576c27f1f4644d44b2875715d94d7e5bf811d022e0814248848f092611b42438469040e0b6c46286ab0d2a0ae41f183e50b0a4d7c9b3ceb326cb3d5c9b0c0a721ad4d7e01b921726b24d7c75e8eb71cb23ac475f8e61093e18fc2c68531010a106c3ab84d725f14d7e9aa8095101622fc9af80a721b649bc7cd535f9eb649bc7745359a1b243ce7ac80a71d693dd67ba90f3014e3b4a649cc9318ea143464d5355a68600da9a8ceb509ae39829a7d0ef014e3dba5bfc4b916fe01f29a6c2db23e7081c1584b7f840e274c16d82b093a70f5c1f181c4840b061438a844f08d2) (ReplayFast.packedGroup 6 0x2d7c8d6866d10be2d743da82d296971a745a58cd899f70bc417783bd175233dc0538d1099b335e466bccf918e3029c68a4c3d99f6029c68d439f97162e045c787b7073d2cc65988d9496971a446cc90c916961a5434c8cd7187931be0a98c6a987b340461e815918d530f615e86d7065217ec193831d0822361c6cf86c50dae176c3698783063a1ca415e875907da30f46388c6f0c06365266bc15b18d734540568d3c98931824575417d883612840be4c3d8da61b14193831d05e20bbc1bc875908221e146358c3d06f631225a5c69921922d2c666ccd5016233e25a5cb4b0d2236625a5c69521920c7419482bd048e43ec86790830d8a1ca4193832b1696338466c8ccd0b92335c5c54b4b8c9a433c15e86950da61b14193831d05e20bbc05a8d951a8a1e142088b4b05322ea25a5c64d1aaa172414c8b4a9a8b1a5418e86c50e52367c8678b3117161c6c0ac8d44a107420c1948327063a0cac66c82171999335e38d8cd6a1f70af418e8329048e43ec36b86c525e6178287dc6c50dae176a867c04d1c09432634e8d789a3b34740b28d108f5315f41f380f50f521b4427e40e7879e039c4364c6598ca1efc6564edd9dba423c1368e9a9dbb098413c8e909d471c0c2f04e979dba3a5c1308ea2a18f114c09450c3a51a178a157c733055d42661eb82dd08290f261a685190c2a1c8a1b5c24b07920daa849c3db0fa61052727cedd1c9e02c487d50659b9602a472c505ba0b6424c1339064a0b709cc130905aa117421c7849089814e405a843c0a501663cea828c6af22711ae648a890f11b6490c2e786b909b134d62e490dc9a17029478f4cef9a6a33bc0528d0a9d1f3a6c0568e588a7714fc29d80c091574cfc4558e8ea09b413475c4cdb894a336a826d04d209f029c0598f12a09b40840528f42802f012400b8078a09316642c68ede8ce311ac23e8670a02b04ac4b943d38ace0f4c18d45a5922e23542d24ffb88e6433a7fcc36921253b86493897e9d5f42647708ea504ee3aba660c6010bf62dba1aac269209103561aa80d519813fd624b88dc8ad307fc87c40eb8ad203aa7f9cff323b6442a7f9c75b0eb244ea7dec269050242ba661c7b70f7a330a7bdc0d923093bc6755826b1d213a06140826d21352dbe5c88b6e99830c3436180c0997b03645d842af8cea0aba5c8ccbd0c0a184c3078b90997b32f4304860d171532f65c48615197932fe6608cbf0f6632b2726c4470439392e38d8cb69c933a6c708ce591c1702ac6e54ded9bda388c0518f3a9bdb029c0588dda990f12242468eb4886f10dc27c485d90ba09d414090fa90bb3a8c13b8edc855f0f24161824b055e0dac43a885c98cf00ec26b92ee926f12840c0858d126d315e24492d6988f1a241594c438b321d5c9934c398eae35da17bc59505ed2d1e0f380e4964701cc1af863705b6091a43dc62b23ed0e3e0e3836926360e3c16391d310f529ce3a187a48a4f13bc2c9852683c747fc7de8a731df107762ad83b30f1100160f1800503b925164a290651c1638424a2c94521ea08547254945842e0864713449b8b9244e209ac04b02c2126c59181350eb21d7c4a28c3918862d1c35890c2968f463c12c8369038e4c9442a88430d621abc170915b22de2eac2e48b471c99310e9a486b1211130e64a28b23093604d43af875902a6012c1468161231e096461c93490d621a748618f7b211245d40e381770942310a58fc369163e071c8f09324928b2c8c24d81350ebe1d640b081470d623fd209ac04b051a05840a3849b164604d47f9875b0d623fe209ac04b051a05840a3849b1646054c0af918f1872311c6338ded026a09640e38f7902ee128402c8c57106f190c967413586d209643ad85351c9204d441b8859128a321a724c1771d0137b662382590926022c7248ded02ee3de43ad8e818d623e1a724c3690a5e14d48ac92251cca1ac434e82d705c645cc8b883ef1ef20ab45f74ded98ce0da409a883710b2251462b875b190f1ac434e917898cf4d24843875b0d62422a62bc69d22e1311e860875b0d62431a621c64324ad30e661c904d0eb61ac48284c398d62413a591c04b051a057c885849b02c244143ab8c8695df0ab424342f78a6e05e4222849d1bda0bdc46380091d01126e0af86af093644249a4815f15de126c025828d22161724834449ba692012c146815f028e1abc577849b164612dc2cb85c9215e0da47ef4c318842115259dc037096e1724546d1090b2f42b41b48fdc896f41a47e0836920ad12d6546912e89372bbc3578c670096463c12c8493028e05840af828d2692054c04591871cca2ddc1ba831f07ba0f5435f874b06162d9486280a90d621a7417080370e5212dc24d84bd096a121456f81b1151512de71c85c91ff5126e03c8027090a126c25584b71676315c5c98597118630e2591caef0d5e012c146934902a62c8c5b2d24d20692c8e57786af18ce012c8c7934905c60b846208b65035606c45918c4701b212f461888c318852bbe3578c670096051c0af828d26922bbc724812918922ddc1b783d52191392657786af18ce012c8c78259028e05840af828d1c923bc47ec836921513bc69a4812904b23bc435882e31fc60fbc6354ef18a6a0da4857848908b223bc45f902b0d6242ca724d10b21363f4c88286410a6a12248f584892056321e358910e95df)) (q (ReplayFast.packedGroup 6 0x276205809c8c8b09ac67b45ff8da61b1435486b10f090a1e2f388fe813b1b4c36282f105de0ef40ae878280df1b640378b4b0dae1b4c3628327063a17fc35786a90d621b343d38729013a21142ee80371b3e2cc45ec8bdf17b619d43dc8ba105ba2eea04ec5ff169601bc35786cd030a0c7436286b10e520c9c36987a70d521b6416b82e3013a34846df8db51b5217a414382ad1ae10a1e5fd8c2d0f7230a204ec06f05c217fc5a586af0d9a061418e86c50d621ca435486d90dae1b4c14388890bba2cc404e874f0f0a116414488e9235a223c3228b911a2a2d441568d6c8c8b347c3228d02813b01bc35788890bfe1aa436286d70bba2cc436c86b116961b340c28d9f050e0b84171831d0e520c9c36987a70652027425e8cc110bd0276869809d18c9222603782e1252217fa42fcd1f055a35ba143c06f05c20b8c16b85ff16961abc36683270da61ac43d386a9050e1b5c36285dd16621eb618e86c50e522d5c5fc8c23184e30843dc860b1b7117fe2ff8cd519f2028c68a45ff80de1abc0378b4b0dae1b4c3628329064e0c743668cd51b2a1aa435893490bb636643d387291b3e09146ab8dbd16de08641718289097a1e142ff428780920a1a36ccb4b1b3917fe5b58b930f6a1efc3e08cb8857302c466e41e58f622a3a04eccc3197d01be6bc806f06520c9c5a582b90d8a0c7419585ff013a18046b9888903ca36ec35287291b8236c4637871b25e62d6c10b8d6283cb22245a5806f0bfe02740f281850f5a35cc19483270572217c61e86010d8a0c742f48b5917461b6435286690e5230843088c2890bf22245a5806f0bfe02740f28d7306520c9c15c831d05e20bbc9ae885f0bd22d645f98bed05a22fec1d784110d4a1f8c88583831855217e44485ff03ca061404e860100de0c9c5a586d31b521a9497987a71b5635b46ad92bd10bd22265a5806f0bfe02740f281850f5a35cc042860106520c9c15c864d0d6622242538d2b1392289c0568d42944f193436986c502b605040ac878b1b4a34c46c5875f091214d4518898a939317a42438b590c2a0b4461487e917f52226326860106520c9c15c888918de01146fc48898c9a180436b86c50bba358c10b85c916ad1eb62ff81e5030a02740378329064e2d2c15c8d1b1ae62d2c69185e905e20bbc5ac8bf317da2e8c10b8d091a7a17043348d2108d223d42c492af08b2123424483831a3a338a0f2c1e51a2917fe68a8b4b06521b5c2ff81e51a0234aa36cc0a71a09027668a809d03cb02ac66a409d813a07946ca452198ba4d720f2c06f0d421aac36b86c50bc6114c362831d0e5618ea04ec06f1696012469e91a50cd202746fc83270da61b1418e86ab0c521e9c208878503c911c64278919056d07960e68329064e0ae46b982f105de07942388c0117ce2fbc5fe8383232111c61688b4f1c262d6a0f2cb5d05a22ffa04ec06f009246941478cd680df0ca418e8b970482091c0f2806f24ee0a3c9ae406f83ca2d2c693831d06522e5c12381850482012419382b9013a12e4037918105ea148436c8d830bd235f204ec1e506522e5c5a583270572027417acd731b064bac687409d863a0ca41208b4b1a4e1b1417a86b3013a11c45cd8c0b181207ac4e4447188e21eb43048ba503d6308a3d6cba303d63082238c6050c1e30a204ec379039a0bc417787e90fb61f443f383bd03d61eb4238860517da2fec6168c2b183a0cf4377809c88e32fe46128c1b184e11c45f547ad97d22fdc6078c0d180a11c619e92c685eb1a9494387ac83cb2d2c693831d06522e5c1238185064e0ae436281e50d4a4a1c17a84711af235cc3d6c7ad11122e6c60586691393180c60348898c0a18245d2866918451eb66048ba3185219a43078c2085eb0c7419381e50d4a10445cb86c5250e1b4c5a587a7065209046938247030a012415c84bd00de471c3d68d8321c6343c6bf8d7d1ace46ec2f482ad05e91eb61938329057235cc93b85210db331bc2f48c3c8a43289c17aca29139107965a58d27063a0ca45cb8247030a0904024832705721b5c36286d906560bd429084bd00de176c39684f918fa22240f28d791ae628b45128a291442287430185091b5d14865cb8b4b0d66349c18e8329048e06141208327057211c429081eb26ba1eb46c18d0f1afa359c2f482ad17451eb60f58b4b1a4e35cc5cd8ba30c122e943f487db19f514865a58b97063a0ca412382411a4e061423886b3064e0ae46bc85210fd2367417882ef1a2a36346c382a90bd22fec5f9837b17d914860248c7d18d60a7436986c5064e1b64195905302b616d43d684fd0f161fb40de85211b1d11c66bf8db71a3e369c1549277015a352c0a9814120a634b469984711b652e5e5a586a1172e08dc6648d8319be02ac6914ccd809a0a3c63e4cc996961aac3508b97046e35e46648ccd19a7124c8c04cc999a60ca419382b90da61b1418e84110f0a3322669ccdd01563482664ccd91992338466982a907da1d645ff4cd98156349468883ed0eb235cc5ff4b97972e3362695c0a719f131be68380a71a452e5e6bc8b9718de34aa5cbcc6b018605040ac8b969a4f18943664b998cda1ec45454b9786520c9c15c82f105de35cc14c8b99172e12dc6938d869a7b012470248518836262a169c79710a20b4a5afc1cd0531217e5a58329064e0a9c3cb82b31692) (ReplayFast.packedGroup 6 0x44d47d78fe31ec62fcc8a3422b82ae11cc0378f39088605142d9801f004e01d436481c50d96108489491351f5e3f8c7b18bf3228e062c0c6822b17d52fce95092c913f51b2617286c897df135c7d746c98d92438a5f6c0a31c7d2fae05390e2979703a41a78511247e1c825e2cbc7178a14245e54be98d8649425f3c031074604f25f2c0df0abd2f8e117807c8ec313dc3b084f88fbf1f7c1cf4be1a1c22f7e5988f6097b7028c7184bd9814e388a5e9c3471b9a0fea5e0c0e120d614f25b6c05716da03825dfc66d0fb61e2248ec49f12390d5e1af83568f931cec37987c90f092ef61ec81b7081d2eee1ac82e525292e963a0878a97471bd42ed4b1b9636145c2918bd2974328cc3df8a2c904f1f2c6e344dd86961b843088b5882171304085882709b904360d6810c97371b7c3de8720972f18d45bd410f8a0a03a40874b9383d604a2337c66f24092e460d58106971f222c5b749c38aba270a0d7c7db035d2e2e09d83df04892e262848a34968f1bbc17d43b7876e2d1a179c3a305e52dbe16483c307f52dae0f3935285bf0d6416f841096d30b8c2094b63837a37225b0c3510752103a18bc313062e0fec91582d496bb1bd47454b5b99264c125acc5230e452d5e1a883a908211ad6144935c8ba344ec24d90708b9b173435a85d0969f437415290ac9697029c86e48d19dc22342598c2a5055242c2518c25926ba22aa513c09b2189120e05d848289b728c4513447588ea136a1abc20706ad11b62368b34961b029c7e345278e36149a55ac63f0f22128c2f4920900a529761de8ba9219528c65188bbf0f622ef2518c7b90f6a2f82513cbe517821efc5f149c986a20d640fb499988d6007c04b49358eda0a44338477d868626623b2c7650ee21a4a0f2c2930a7a4adc0f28a868edb1db43be8692916314c43ab92ac861b1bfc186464584b61912452c32d063e091a444c6e12431217e0ff82c5043d21161e18ab48fa714c425192f88f5b02ec6334795814e432a36cc0ab21951b5e3e987a68a8312ac2a084848beb097c806406180c217d48e0465b8bd2191615388fe801717a4153800a88a3012422845ffa5ee23ba2eec64104d62e521fac63f088a196a075c6e30a0603ac458872083430d2437181a114ba47e4935439f86ba1ca21b7c6e3098223321abc3e31b890d06375838905f50cae37b8794864f0d048fc810e861f011c03b430381d20432088c2ef1ef60ea41998337176204446e442f58df224d2179c13b06dd0bc637c8357061d03de07b8c7a857318e402b410b81d214140854245874e4b92116c0ab1c010646070830302d9016e0c8805d00b63b420c8c07700f208b48cb411f8112190c24f88a481ff18fc25388a4813b17a447f406f813a047c0c88d8101fe35fc0378259048a354c6b3826d04d633d4865804d199a18b48d24245823e02740c88d8100de099c6b34191813a03fc08f86a11afd047e07f806f0322047c12d86a11add047e0c8811f01fe1a8483a4191823e01bc0c8827304c235420c8cc71023e03fc04e806f04b21b4c3628327063a0bc41778db51ac23414355826f221605940ac8783082a0ef208fc11f238e1a8407f809d24ed047e08f806f032209e415c4191823e0644037825906520c9c18e82f306560bbc17a862d048a07e217ac06f04b20ca4193831d05e60cac17781f1048b013496c8d0483230274037825906520c7412383f4823f01bc12c8049234a08dc07f809d00de09646af935d1a0503fe03780ff023e097c0538d0c823f02746bc40ff8c020ca4193831d065603fc08f819119e601bc04e825906520c749ae824707ea355a0c8c245013a01bc12c8329063a098467a81911aa5091604e806f04b20ca418e8d611a0a06461fa935d048d047e07f8191023e35448e38cf08323027467a91c71aa5047e07f8cf90c020c7436286a50e520c9c348809d00de096419482b326ba091c8e38d631aca420c1538b5b0e36357207fc0ff013a01bc9528d7504c6359a07fc11f02b203fa08fc09d00de0ca4193831d065634a467a40ff8c020c7407f86a5064e1b4c34887a7013a01bc12c832905661b340e6824105e20bbc20a83bd0cce0bd417787ad03a6075c5a740ff813a01bc07f8d8104b635c207fc09d00de099c1398d66813b01bc3548245013a03fc682826719e103fe03786a9013a073413f8d4e813b091418e86b1064e1aa4037825906520cac07f8d611a0a211466e8d7104d2442c04e80af1a9903fe35886a90da61b141cf8783073e091435486af00de096436c884507ea0b6c2ff815100de096435486b1013a058c12280ff19e2333c0578d3681ff0cac18e811f048a0c9c34e806f04da341c6638ce919ca03fc671819119ce0ab4586439f848a1aa4357806f04b20bc4177839f07ea0b941de85dd04da19122eeccf1050235aa1fac6d70d8a0bbc2ed801c873f091436c806e848b4d246ab92590d5e01bc1338d6f0d5e01bc12c934924b22cc435486c50dae1774194831d26ba09143588729064e1b4c34e87a70d9a0bbc5b784bd073e08640e88ce1187e30dc3db8c3a873f01bc92c827d04ce1abc12c934916621aa436286d70bba0ca418e935d048a1ac439483270da61a743d386cd057a0bc41778b8b16c62d845c48b8f17020d0c1cf8e6f079a19d43db887516ae221416e83f516d11b66676826d1aa1))) (q (q (ReplayFast.packedGroup 6 0x11cc2108c2d0c2221a4389873b030e1db490081f91876312634185f6987711ac00f8c3b13fd21a6037822b18ba1ee43db8c4910d2109421087150bf61db4633c32123893176212842115f648f44ed4c49884a1084541923d137930b6333806f045610942108ae70e2a17dc2fd86830eda0c841968af508221ee454046d7821e0eb4300842508421b5c6168c378d2217da616c22b15ee2be430a87bd153621a625e8ad28daf043c1d686010d5208ac36b8af718362be44e887b10f7a0d6457d8ad303824a5236bc42508421b5c2fb47df884a1084573923d139d1b5e2128421247a1a0c4ea89d90f62276a087c601084a108408785fb06421cba1cfc9d90f6a276a087c60112061c4403783ad0066007c524810f0cda199c8f686f30eda07d44ff89d10fbe07446608a82821f18041d6822b15f2043c57d87b523662a0a087c3ad15f21804354810f15060e7c1ed86bf0d221b5a087c90314921bac115801f084600c4210833d0f820e245698b7b0cc225a40708aaf24d6031c4348f9b0ff20fc40878ac5144715dc27a460d8e261cec34943ad944618343008c2d0ce247b41d68c0d18921aa434882cf187d3036543860315010eb65118c2d0c1a180433891ed18923034019801f03f2179c35483ad18fa317461b4c2d944608ac3368c2d0e32319c25e8c2886830cf41a04c7d85b2470c7fd4c2d981a0a44336860d14461aa41158691187e30dc1f68c2d032e30a2302caf10c0a2a82616cc2d032e2c02616c4bd0456065c63e8ad8981b183451186a9181a1a446164c7d950e1ecc8e18b0698cf180c56887bd15e13126501860313f930b661f8601185a498c6338a250c0628b2614cc2918922a62614c605185130360cb860d944618043548033003e31f43368c0d0c0e182c57589030cc207dc3038aad0c1a2a64578847b08d61a4425e8c3f15a2157c10b854920e13036300801f004e273c3028603138230344ea4c7d944601bc30086a90066007c33881f518fa32fc4e7860313aa1c44481924f0eda26d41ae81d7137a33061c39068997f1804303860b15d6240c9278a4706ba074454082cb20c131f64fe8607135d288e2f386010d5208ac3348667144630ac6108c7d13b227543de86091396324e25e89c098fb0b343488c3e98f7031c7ca410b818e042a638c9d50f7a272a637c60b0c1a2a72511c691144530ee04b93031d563a6c1378e869447253c33386690bce1aa41158c23187e317461b8a231876097c6164c6b8486091c19285d298cf0a9c5f04c659742285a62ecc3f003e09d48c78c3a987f108487085e921a9308e6118a07140627b43de84bd13f130f660e89d89877108475885e91d7930de21091010bd24432616c421214a17a48584c2b884a00cc00f931f0dea1782614c6031539309e019801f1206253c0f84c25a29642b41568f5c9837306c57c4c23940618244ff4c21940627fc30589ae983b26f43df89d498372bdc3df8a82981f29c454e87bf1541095e23d8031036a095a418ca430f76293a146c83110a64662115c28d181e08ac81d428d851a3afa5f3c47b17cd303e0528f62981b2dec03a8c3098171bfc0fb4a23803e1262184c55901b6138a146c01f004e302c9ae8c0d21c604d49a4828d0512288c7d7907b02524544887914d05f217245238cbd061201d2606c22b207602b47b14c0b9ec638fc11580a920753026604837d06fe281a604c9eb070a2a2a603cbf713d60e0451d4bf786fa0dec4f14a9592a20df44a1438f871e279c1c68a68871f0e041c18a0684a311ac00f83af012d076e1b481c7071e0b4416481db04a220fa364c56109f908ae3648bf7045600cc00f8421225238fc89a8447152a2a445fd845523ba0e743178a3f138a07dc6038aac952b10848949135045638fc22386c917ee007c0188a9508aa302460585170a3a040c56c8faf23ba0382605d1350066007c4b1851512da47741ce862f129207dc49f8c0712cd302611584210d9244d48948e3f088e2a5422a8423267a302427f85030c662b62604d1350066007c55f8515158e47741ce862f148207dc4e38ac3180f075483d4a95952a13fc28b8a9326b62552602c46b08e6300661884be8d9308ac6008e3f0d923afa600c5ad0b6608ac2108141225238fc89a913f228e3f8c7268f6297ef2fe475f822b1c7e1b260518f628457108c210822b0d9216cc2d684f5226a2fdc5fc84e309c23b1476f80df0dfa13bc0aa81c114822b24887838914f12fde21184210d9216b427a85b3045644a475f913f228e054c2778faf09ae2a8a364c22b08d611cc25f84530d922fdc75f913517f22fee5548bef15652fe60a9815b09c52fde00f8027262d2fbe21184210a4614244ad933d15451b2e37d85da8d9308ac75f913502b6054c5f7913e845711ec00f8423004e11cc0188421045644d489f86c90d962fdc26884d71f5e055408b80e100ea477444f84f9031607148e1858497ef08ac89f848b08d611cc25f84531ec62fac8a6913f226a108489484250d521a748a885f722a617a42c78aaf0a6a138c09f8fe28d9744d42109129084613d48a384ef0b1a2afa364c01f004e49ea115c47b08d616cc0ae81570456157c3a7910f00de11ec235802d08e636847d78663007e4544140843f0c8242ca115c4731e72110c0ab81450b6611ec2118421045606d499e85812252) (ReplayFast.packedGroup 6 0xb74172810b15d2041450189df135e27f430885fa8d17029c0598f08882b0774128802d082a3ae401b91b304563b74501871b1d65105675c80370066007c17182e5021607d4082933713f9086e75d881320ed0776016822b08d600cc00f8037082a086c171809700da26bc0ee890306ba2d74927931f185a281c3ac906883bb086c235801f05c6025c16e802d00da277c2fd8415140630840ee85d5141517ee34e8c248bab10942108c4883bb00b410d82e308d6007c04b806d04561ec43db8a0703ba27e210dc02d04363ab420a801f004e0d6c03a846b08e64a04600421b884a108463385fb005a1acc2098415006e08ac23e801f004e11cc34583db0fb210441ad80752502175436b821b21963cec3ac80a30d19086e016822b043602c44ea89cb1c921ef40ad878913b11b5e209802d0456388c7158ddb0eb2029c346ce4902b606dc3c489a7013628ca2eac02d082a007c013847d08e61acc212842118ce17ec34583db08220d6c03a90dd1eba02ac71c4415884a108491e8c7d05ca1aca036c06d1de209b47de909a83cb27645508af111862932085c4250066007c09485db060a07c2016c6a103ca2f840858213005a007c0138f5d082a02ac71c85cd837a01d220ac6a117c200b47ae80ad20690eb61d6841515c61ec456f44158f6e1ef458543ad96022c1c3d98ad88623031c26b872312d9079635081e4852326343d48a7883cb07941888291169e042c0169075075a28ec0ea866915010eb60f283b506232f845a7810b059a27aa0f2cbe1169e042c10986a903ca27ac18883ad082a09bc12e9056875b00cc00f85d486232d3c5f081e513d600b41d6910883cb1aa40f28297169e2f840858311058e285a188c02d039a19345a7831103de2a042e688d911c219b4545810b04560c4c54189010ce61a8488489030eb62a1c43491390f7a1cfc2d38a7c86271094210868522fd0c4608582130066007c188866903ed0c460f286a9052d07961498b4f021600b4354822b08f600c43368a8b062628ec29e81e5150e21a452987bd14fa1a340a3813d06220f9c2bd891a8d1b1a8454643138cd22a0414981d520ea1a3415a86d6844f07545074221844e0c4c1104c2da4a607440e98a4697c31aa45f04c278c5618a46074b4f8d522d3c5f0c02d0d4243725efc3e124652eee3e087c316012e663948b010f862b7a5a7c2d102152cc62818abe9597031c7cf4935960e1ed45804869950e2e64547476d87ce371a3a3c22b0e521efc3da911b160d1b5e50b867197c219c459882ad211d19c679782a71e75174e33680968b97026c79d4415a196426c12d906885b3028c7114187821e432c1f89026821f0fb41f7901682171a8401686a921ba36546cb822b05b2042c3b6866d221210541f689ea82170b640c386710216253c615410b845600b435490dd021e172c338833b064236542128423187a0d4c1af87ab0ba62a1c51d89eb0dbe1ec43de838d151e29f488483bd130647a43a385770e0231ac53c8a7500c6140c08545d38f7e0b3c50145cb95160b3c503418785b2043c19d8323030e00b435490dd0c9a08ac21086690ba60d841a9835f18361b5c5808a8b15e229344b886e507da16e42e588df116e1fec487926b12ee2adc2888cd115911b5e08782d90cd2174c1b0822b0dae1ca454387bd14f91ca63df87c115b11b5e11582d9021e19a42e9836106a600b435490dd0e521b5a3d5c96d0f7e2542394c42508460fb43ad8a87147644e43d88383151e294c2ac870723d11b5e01686a921ba442414a87aa8ba7043c19d8187005a1aa486e864d0456274461e89bd13b2273c481836307da16e437389b5127e172c33088df138a1fec93542d9821e00b4115801f004e0d741ac835b13aa24fc16c89d90f7a272c03a8e3900ce324a16cc66d082a26ba087c187005a1aa486e8d951b2e08ac087876d22120fb43368415135e27ac4ff8c7d05b2470c8a589df0cea282a20ac02d1b2a365c3b691090d5243741d6c25d2159043e0878691005a1aa486e8d951b2e08ac1d684150e52174c36b83ed2212056414889351d72309c26d825f21591ca6354802d22960eb486e822b118a065c7ae82a9146628dc3d88a2c8ba700b4354847b0062174c16c910908220f641ea813d184a165c50945d39b2a365c23e847b084624d42e9839b0e99105601686a921ba36546cb822b08fa11ec211903507e21b5c2098415065a0f54120874d0ba624d236bc22b151e2a2c3d8872f150d0eb6016914b0d5243741158729075a40d45dd83f10dae285a1d6c6a90e5200b48a590dd075a1aa401690dd238605643d5cec91d711ca61f29094875b0eb436bc2a91eb90eb6115872f18c9043e01686a9045627641d68c3d137a1ca41cf86bf1596043a1d6c6910759043e08789b2875b00b435490dd030e1b5c1d6822b10d2276c3d387ab0d7e16b43948c7090d308ac3d8872f13a91b5e4e883d707b626cc4ed8ffb0cea2f7a1d6c187005a1aa486e822b206a0fc44de929521323fec61289b2830f1094210923d0bf608344d9802d0d52043e5a78f5c805b1aa421284210c020eb408786d70cda199c0c38c2d005a18443078a9b247a27020c3c4250066007c2108af715d6280c2fb923d0d0a27540fa8a2d03a60afc830402d8dae199c336806f075a1804354847d08d61094019801f005a)) (q (ReplayFast.packedGroup 6 0xb4205822b006e1d5c838810f0766194c61689ce821f41c4016840b135e4774616410b84561efc0168a03006e1d5c854826720e10416115802d1fe61efc02d8033003e0414491810b021e307450182cb0d5e478a087c033003e4c7a082c033003e04144a7924703f1041611587bf0e9e00b45018935006e492c3ab8ba121520b0413691e326923ad206bc02d0066007c082810f0f120ee41dd82ff01ae068690181f881af00b43c483bb07720de4115836303ba280c4f187c30f7227e450580d70f9a48844be86fd13be27c40d08943037e0b921b1c02d0f120eec4cc42ff821e00b43c483bb00660ee41bc81050456007c0f88b2705fe00cc00f81f108050bfe50189e3135e27f41a487b90dca30b43088a0b05f6488443389df109a217a087c10500b600b4115847b00622eec5808adf006e1ee458583630c720bfc188810f05060a140b692b7027a1a7488d410f93b209640e68033003e043c0c383b507460a3c4918a4d14d2321c2e080fd0782116443088ef10e622fc16890d91d361544993853286232eec56f81bf075a25c217fc1cd16020d245dd8adf084a10840f381eb24720b845268af118361b9430185b90b9e237c45b87fb121e0bec17f810f07da030c0df90d909c60c4455b463984562c043dc8b0b005a00dc5dd8adf140e18c49258ba1058218e434e908f038609ac12590cb14d205345ef46398456016c21284212472306c3388231184a12f43048c0e8c63281c0e6822b16021ee4585871306921c2402d806f17762b7c01684250066007c21189d903ea07c416587030bb61a4c8f486010c3e1cc45348c1b05d60f046048201043e2124425887310da221c1b6836b07e631940ba86892236269a1b1c02d08d6007c1b183ff87fe281a2e5c7030bc50d8e1158b010f722c2c0cc82e106c615ee1f2868921290d8e115819905c22c043dc8b0b17762b7c5d083630372269c16485ca86c70b944d3857b0b6d06661158b010f722c2c5dd8adf005a0d8c4b881bf06ba2e8417289a707ce03bc2bd819886bb0b5c1898689193e0d7435943638456016c1d680fb13b2007c013807503560d8a1d6c0fb13b22eec56f801f004e18c2195cbbb15be007c01383b5197a25c419589d903560eb4318c1b900ea269c16880651bb6026c71182d718c90eb64ec8971003e009c03a836380ca37fa195c3b5197a25c45b582e10542054c0d5810f204d041608283ad0c620cac1da853c865718c4526832b06c20d8c3954627818e10ac7d04363805a102c578801f00621bdc55b836312e21a2c5e080c71f5617247d486391f46146c55043638dee2adc1b0842308421cbc99e839d0c4e2b245508af90a0210ac88e432b949a00b42058af1084610844ec81d50d1a0d8c1958ab70e5e4cf48378ac90a0218cc550468d88461a2c37b84e08d1725c400f8031156e2f0463d440b884a102a318c02d084a18c432ac6f50c52176a318c033003e00c48ee8a4d03ee0d8442d839d156e2a845cb897101c2031c28d8fa2875b00cc00f83ad0c6207e492381f48c6300cc00f894f263d102e37a85e2876714f4178815f03b90eb60828a07005a100a082c02d0066007c21187890de61e0c3a083b907760eb41d981f9020a102c5238ad113fa48dc3ee81dd139e259c0af81d109ce3e540638aac88170ee41dd8033003e1bcc1d981f908d6102c1ff89e288170ee41dd8033003e1bcc1d981f906f20cf437780370806279c91b89af185a41c482b82fb09121904430865d10e623bc4b988bf2665100e235801f07ff025c0ee43b3884a176c2f1863115d10416379802d0f061cec3c483b9149e0eec50580330e3208ac212801f0f8a24bc01b923711764c7c4ed81050bc607440a68af51f8241c432a9332875b1bcc016878300661e241dd873b045611ac00f87bb141600dc91b931f012e0412172c1a501363c2216ec06f0ede1f2211ac0651c55086e019801f0df6302a0eec105043501b61188ae880b7016c036805b03ba1abc955805b05ca42641ac8313005a077416e86af082608ac019801f038608d450183b3140e1ef43d889f91416327c1aec4bd12a618ea172c05b005a077435792ab03861a3216ec1dd0d5e016c036835d2132077431a86210c5200b401b8033003e104c8498ffb1dba19c470389de80db11ac00f825116d2025a02dc1dd08d611cc036863300b60b8c16e8251250212fa16ec05b005a01b4171829d00660774314801f0c6a381a02dc1dd0d5e00b40ee806d0e2218cc31a805b133200cc00f931f0c420d7445587d91d5a277c7fd867080b72664037840b07fe070c4d789ed1332007c02d80691c46372c0538dda80db00b401b822b075a2664345806c83873b7401b406d875a26640ee802d0456007c01386d705ba0b9434b840300da280c4ef89af0e4627e40dd81c312fa01d44a1809b00ca376a391c7b70f7a282c4138a068daf077463386d70d2a268236bc3ad13320774016806d0d1b277c34a8670875b00b417183af075a1e2420ac15b0539104639d9210875b0ebc0ee802d03820b8c115846b0066007c23983ad07b6104425f862b13920a620eec02d0456077412891b3006e1054345c40b075e0ecc0e08edd1406281c3de89f8882b00b401b91b303ba094411583af076610543468edd1406281c34587b121ba282c2ea8c228d1b0ebc1d5803704a2) (q (ReplayFast.packedGroup 6 0x416212855b020a3fbc085cad10f862baa082c42508461c442058ad10f760b7457a40e780da005411580e715e21f043da8ad115ea156408784bd15322b0c5568213003e009c221850100d201e471940e780da084c02d802d0456007c01389530252102c61385bd01ce24d464f8ba1058a01e403486af1c45039e115802d0252016c036840b184e180421285e30e02084c3df8a4d03322adc5038519241d01b602d802d0456109403680e70bc6254c094840b0df61c0c3808601184e2a1c5458a3b14ea14643d8862d068625dc54789bd122a327c4268c2f142d039e03680150a8e016c115842508461084540806f01ce2a2c2ad855d14fa29d4376810b137a48e491b8a83150e30343db8515151e1c4c3b78105147625dc48786b924860c5417c91028217016c54080e7151600b401b806f00da0054212842302160eec096876f185a3562085c05b002a039c545855d14ea1bb42ad8a7d00da151c0828a3b03aa068454385150c22042a0d0c06d00b6039c54580150ab629f40828a3b03aa41a401686f30f0a1d045298c07053e053c25b410580b600b411586ff0a7a1e14543873b0f6e2a3a073c02d006e01b400a805b0456108437387590ea2194c4f581a1150e1c243d887bd151e29f42ac8a75039e26f41ae8611069a285c0ff810520d236142e281d5147632f44a8909d121a243c073836f0521073e0368015005a0b840e781650535073e170806d002a00b486582a102b63d2405690268343016c016803704561d6403680150342065c4de41a1820a41a429e81d51475041601b815d02ca1a2c06bd0011a163a1a036c03300da007c06b892306f2016c540802d006e04b451d86ef03422a1c08291be825b0ee41da8a8b0ca627aa06bc05b00da2a040e680150a8e00b411580d715161b9c01b87590ca627ac0968a870f7a29f42ac8a750342079c4de86112212073c541862314e2146435c83c8839f179c25e863a83432a040e684250066007c2108a3b03ee03f491c88671506236c301812f8b72173a096c0d700da005423d846b0066007c096855f0dee477494f81f6825b08ac02d80d7151600b401b875900da005400f80310ab229d4096890316f628ec4a880e1159504b6019801f0c6a416206bc06d002a151c02d855b0aba29f453a805b15020734019801f01ae04b454391ed217904b6376805b005a08ac3db8515151e1cec2ea878515061bfc3018a3b02171ae44bb40d780b62a0437681cd005a08ac30080d7150e1edc28a8a8f0d721cec4bb87850dfe28ea06bc60115021bb40e68033003e48dc310863303ee2a0c53882f50b72144c06185cf115a0c52036c01500b600b4115842500da035c2ad86fb0f0a29f42ed873b151e1edc3148a8681af016c545802d045610942118421006e1d643aa91011b12035c30085d7184e18b4314861f137a2a1c54187b10f7a0d34100842b151e29f453c91e90aee1ea456d853314a5035e54580370eb2109488485db0dea2a1c38d910280db073400a805b005a08ac23d846b084a0de403683bb076a07ac5458a3b137a1bac19f82fb10c6243c06b85db239a1bd453a855f097a2a1c1e48a7081af2a2c6138105150e1ef41e48a7d0ab229d2036c01502ca054402d802d045610944f5806d1516035c18281ed0bb626f461381c3057a18040e68037020a187c3aa8a8715061ef41008a7d21f2156428c8a7481af2a2c1158033003e0ef40f8894f150e1ec45ef8a8e80db05942128781077201b40e1401580b600b4019801f01ae0054545878907720eec08581a103e1042e02d8015151600b43c483bb080627aa00ac05b005a08ac085801502522a042e88757006d0056115802d02160d8c7f9805b002a102c5408635137a07540e983b2802b08ac016810b06c60bfc7f9805b1266109420c8421150e1ec401b8a8f0eae0eb491c86370c5a2a0c5388a81085610a421686530c9e194453c89eb0f520ed41d18be7131a28ec5298fd903b2073c096812f00290eb602d822b150e1ef453e87b1151e00b43a78037183a1a2c5408c270c3e0eb4541468b8ca607541d9c9eb076a28ea1d6c44300b600b421184210bce10ac31d8a7912a64952085c22b005a0bfc7f9874f00b61094019801f084610840858a870e121ec436f87bd006e2a3c53e8757075a18041d98923183a309c2eb861f069a47a45418a53040210ac53c85770f522b6c299c98d10e225421d9c637046e29c471a844722550eb6115802d00b600dc3ab8a870f7a29f43d88a8f227217545418609097a29c2085c22b005a3fcc2128105174608ac0168ff30066007c0cb8922820b00cc00f86290c6a248a06bc22b005a035c7f98105076a0eb40858283051e00dc3ab9358875b0414115802d1fe61efc3a78729006e1d5c1d691e305ae0a247ac8ba11d6a026c05289a303724c2a1d6c22b005a00dc3ab8ff307e24c2c0ac90f286c741dc3ab907085ff10848928757223d043e21184211445042e016840b04561ed43e0874f0846108401b8757223e41c40cb810b0ba21884319810f03aa0e7c4e589d1138210ac51189c6821f108c2108a43149e292451e842b14462902085c421223e108c5688af5139e042c310863315ce2a642158a231585042e00f802722722dec10c80751c690416115802d020a042c205810f006e18d43ab9071093627f413390a8821f) (ReplayFast.packedGroup 6 0x2c5a11ac03f20a908c601f900a843f122447b421b850241720ffc4892055079620d8e6c834309bc53f4199985a273c4da81d7135d061e0ff8201145105d60c08fba825f282c527838d130d04b6161824b1d19041621188fa81af035c4a786291855035e33480d681cf10942108a9b24722702062c6f709c901b60d091bc80d31c4c39d805b80de1a4a016c6fd0846138200ac05b005a08ac2128033003e108c00a806d018a0414073812d00d2156c0d087130e7601bc3b786932422086c0fc823102e901a630081cd0066007c5cc80370ab204bc61e81f7068a309c30f8c1b040201a43df8ab7149a1b8c28c90f907da235a034ca4b15662c04374875900d24bea097c601084a108431686372472303c60d812f11be22dc3fd890f030e292c1a08b00830f1efc55b8a4d0a3225da097c12f0f7e2adc57885b90dc6173a097caeb16021b9c097412d81ce041406281cd00da005402d802d0456109409685db0d7e1bec5cc8037030e292c5808935067a1d643a883410baa327c430886718362e84439884d033230f40f58a0306d6299495b83e102a20dda0ccc85f097a31ba0c3c02d0456041402d812d084a176c37d803700da1afc36e91cd0b8203140e684210f7e1ee431c8ab7161609640f585d5193e116461e8c1b174223a4168860b0ad2223c8918f5d0a32140c218412d81ce0414062806d002a016c11584250066007c21081f703f248f409687bf030e2e6460d8af105c2180c86e85b307e240d20c3c7c3084a108491e855b0776042c56982e10c060792096c0e7018a00cc00f81f903ee01b400a802d045604b41dd82e102eb10540c3412d884a1084062801f01ce00cc0fb923d020a2bdc57585b914961bbc0e6806d04562e64580834110ce12f446d8c290b9d039e08280c500da005402d802d045600cc00f80e7006e066461e812d02ea1efc3ac89350baa306c0ec892315d6181c88441d9884a24b20bac12d0456041402d802d002a01b40738199187a03145808631076a07bc1888af1030e184416b85fb174104b60cc822b00da0414016801501ce016c0628033003e05d4381830503ea0764188812c83b308ac036810500b600b400a80e7018a06640ba83050d7e30f401b87bf0eb224d464f82d117423d24865809b0d2e07620ccc02d0456041400a806d01ce00dc06281ed03ce18e43df8aeb0ca6280a0bac601005a08ac082805b002a01b40738037018a07342128423187a0d140cc81ef0c3e18c460d87bf0eb21d443868201126a280c8f482cb14ca087c17583c11092212c439886d110e462c1b683f318ca05d434481d98e8e268a0cccb990066007c49185b3025b1abc0c34105818a00b4019801f032e416406bc4250ca9031600a80c501ae14f40b182f081af0314036801500b600b4115846b003e035c3df80e706560ffa073c22b0ab60ee408240d7818a01b400a802d0456039c06b855b020b1bfc90d81a081cf05941da81dd1405035e115802d00b600dc580875900da031400a8cbd0f56035c60e801f004e01d411a40d7806e2c041099353025a055c329818705c2280a062c06d002a016c016822b01ce04140ec803703322c0452586530eb2280c062906903aa0b7461e40c582ba05940628c1d03aa035a0ccc10501ce17040ec8015045601b45cc85590e0e016c016842508461efc3dc8a4d161647a4534837b052205941de80c503310a4683481d503ae276416e8a0683b308ac0368105002a156c0d087130aba039c0168425084601bc3b781d90f86292c14881d503ae043c50182dd85c20a840ad81868523068483483ef06f640045328145230d0766037822b03421c4c39d86930dba48845218aa915b228840ec89cb03aa184416285690a3a140c4b1935b157d07661158425084248e4569860303b21a7434a81e5a2120fb486e41d9a4422884016847b0062209c3b683e1027a296c59d86af0ce106860d08ae30f722b620d0c7c30f762c1a087c9cb0f862752082c06d002a00b411581050ab61bcc08781a10f924a7c0e7c9cb0f76276a0d0c711002a1094211876f063a29ba087c1050de600542ad80e70b8201b4016822b021e1b4c6ab8785077630b2087c6f30e221094211876f0d261f243a0883103aa41a41bd8a5b0f7629b2082c0e70b8201b41158105149a0cf4377810f1542065c4ec81e503aa184c3108af9040216e42e788df0ff6213c17d83ed043d043e087839d13b1043e00a81d5021e18cc83a410f88f611ac3008661097a157a082c0e700da0054016822b08f611ac3e08105006e194c32887590342157c521810f0c0219820d0c22b005a00dc3ac80e70ca2194c109806d002a007c01384bd034228f40ea810f00f241a478f8e0d0c0205740548b648343039c109806d003e009c309807905a201a471186af1c71043e3738419084207548369069068205740b1815102ca219c8008f951f82485c74388db109a0fc404380bb012a173c11088050b761fba082c0e70dce01b411587c1002a151c01680370ea2065c4da89cb073e0ba42ac84bd021e27144e089c70a021c3c26084d9115222bc3fe87fb0b8a0d02073c06d002a016c016822b084a007c0188421020a039c096840b15e2291c4e787c10f6a2b4457a92390c6a156425e810f15ce2dec5568a991586259c0708626825b30f40968af10f7e2baa096c62d0251)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a655f8517154507f63f487d703c6079e0f38327157e148c56341e792c625b4284895e83c711ec2118473084213d427c80f50b0905a62118421064e06b42918f09145a2b1c04d84f901ea268a09dc12f010200541de8425084248e4037836b06ee0f241ac87e90fae04ec4528247081e07f4103837905d606b41cd83af15a62b8c51089f9055e296a09dc015025e0ddc1e487d70fd20d6404084730d321a941de8425084248e4037836b08f600c4031813b03ce08a40b4840f07b20f542c2813d03c6268c4cf899b063226aa114c063002a1f5c3f486a5084a108491c806f1462280c4fc89ff0632282a0b4c12f06ee0f2400a840106d60ef43528699010211ac212842124721fa43eb813b03ce018c1da83590f5e01bc23d8033003e00c411482eb07560e6c0fc91cd0abe03840b4813d159e06b456c8abf1552290c0638bca83cf0d647108401053904ee1ac846b08e611ec00f809704a239142078585065a0f5c1ea840b048204ec0f581e703c60f8c1c6899b1356158c8834377810240ba097c46b08e612fc1de839e81f30d0c9738a34810311ac23984bf077a1084040807308a9020623980150d321a941de8425084248e41b5847b01020d643f487d7080a10341da83e70b0a425420580f9220e0e8c5668abf0ace265a07cc36b077a11cc040835908f600543eb83e70b0a102c34c8405212a03e435287e9076a1034212842124720ddc09783e3172627d2097c3b5002a10341ac83a3025e093c1c28bf905390e161c789e286ef11ac00f8259139a0e1404b8e97129a0ddc52b43e786d602041ac8015081a2ef21e9c423084203d427e413b88f600c45de813c81f30ef400a86a501021fa41da840d080a1f5c34c87af084a108491c836b01f242541f390ff0806102c5628acd12be2afc5638a1d0e66148c09d88eb07a5102e211842109e90f9e1b580150102103407c87d70fd21a941de8425084248e421186bf0bb60f9c0a0840309ea0a745628ac713ea2b0c3018eae880711ec23981890b090f9e00a8081080a10345bb43e3958a2b3455f8ac7143a2b0c4cb86750c06159c8bb40f9877a005435280810fd20ed4202869906d6425407c43b5884a1b7436f86e70bb62baa07cc47308f6005404087d709d615fc20687e906b21a94212842124720dac21183a3220e04bc07c93110d7e46dc0ab84e4825f11ec235855f113e45743af916681f3020412783bd002a1a9423d847301021f5c275857f06d61094210923906b21fa420683a3220e050442e8d9300de03e4121829700c604bc501894313f227fc288831887470ddc4ba856312c50dde1b080150f5e0c9c09d890d124e0ddc5698ae314421ccc1e943778ac615945de89aa86c32c1c2b18ad881f30504239802708f6005404087d709d615fc20684050d4a01bc1b58031220e06dc0a280f91bee393c3af8f7485d725a44ba8963076a25b209dc34f0e4102060ce80150d321094210923900de0dac21181c501021fb41d1871307ce32ac09d83610ac21e740c490950db61b741bb80150f5e0f8c074832708060bac39089171232235444585a314fa2dbc510436186d6005434c819d01021fb40e283a3027611ac23984bf0d4a0ef4212842124724a3c97e86bf0bb615ec1f1840306c21b7c3738aea88070d3c1a38a8686c306741f1832701d207141d18cab002a1ebc1b0872105d72bdc5438a65145a0bac16482030bbd0d86193819d0842245c3fc836087c725444b1896d129a251c284837f10890d86181806308a90c9e288850b15b104ee00a87af12be2afc5638a79068e1b7c29187211232222c5b7857b143902060e2819d08d611cc25f80150f5e0ef4037836b08fa11ec212842308421c441b081250fa2157c040874d0db61b7437c813b065e0cb41f185af09f209040e68419064e2aec554895b0a16102a193c415064e100c0748974827711ac23984bf1862071400a86990d4a01bc23e842308520904462813b066605040a181890ec228c414b8a0b128627d44f88505081510a60e2819d002a1ebc0e682291bee2b3c071818b212a0c9c20ccacd12be29e45518a41018e0e2449c4327864e1054554850b12b5105628284ff12c50c9e205897515760c9c527440b880629d45548a1b0ac60b248754403a1ae0ffc53e82c914410ffe2b1854922b904ee23d842308e61084120833309f215fc0cd4081838a0f7c09d837706c202021f2cc290fbe2a6c3078af687c309445b1431986b20ed40d68318876b1b7c00a87af084a0ed449592290e3a28d4301894912ce07b475143b58e6600543d780ed12760f4c4a383b515c219cc4af85630f250f4e33a931886331ccc00a87af084610841a78b9b121a245c49387f9021a0c0c07183190e164c3c2b086730cea13f450e820713410f261e481ab035a29f21e4c9510362258a1dec6ab00290ed610391b8876748ac1fd43ad884243521d1c423084240921cfc07318610e364c4838313090e2e4da838913790dbe755875f1d690dae35880148523010c148436388fe11da11ac28104690d761f28c46868314545f7433f84ba366a195c48911610c761a78b58862b108c2a043118912177208fc41b023d0c162448c3885ff0e2c4d4421b807e086a076c7b307a5035607680d485e3081c591406189620182174c3db0f9d0b76131918c852309ec6ee424ba35a) (ReplayFast.packedGroup 6 0x11ac2398603021a273c3eb91cd0afe276c4e2855f07fd044683a90850bd241f2077c421084a17dc4e881cd225e16f40d640ed85a20d3404980c50dbe00543d78067003e009c09d807500f2018c1b580ef02d21804311862b056e245442682cd058e03b44fc8ad315a2091c99081d507ae07340888a4281db00543d780c50dbe05a430082b7122a2134033801f004e04ec03c862b0c461a7c049807501de0d34031836b058e03b41008223039a061c04c812f053627f2097c1cd002a1f5c38c80c50f5e0dac0ea812f087a278a0c3c1cd13be28940f7822681db031400a80ed145105a6049847b08e6019c00f8027027601d49ad801501de1f5c2bf842508421a642fb81690c162b4c57d8ac50ac6142489641698842109400a813b0d3217dc077834d0126031436f87af00c60adc48a884d02d2088c100818715a60b340764169802a019c00f8027027601e435287d701261c6406287af00ea0dac0e690c7225e05a456882cd03aa04bc5214169a6b6108c2848341158623ec0ea8a4081df0d340498067003e009c09d807526b6031403c806314fa29e41638509142e2e6c189891515062134100860b044644bc53e847b08d6108c3158a8103aa28ec47d855f14ea1524895409380ce007c013809302750316033801f004e04ec03c84bd00ce007c013813b00ea108c56f8169022e4d6c56480ef0a1213fc58080c5156d03be03389d901de2a2c168836b21ad05a656f80ef151606c403389d905a2005400f8027027601d41b581690fa22c0480d935b0a122b220b4cadf01de2a2c0d8806713b20b441b5847b08e62c2c0fe81e30afe407a077cadf00ce276400a87af003e009c09d807506d61f5c3f4835b16162c040fe824102d206ac207837903b203bc7bd8a4d146a2434487892710c625fc07e8a6903a20e6450341d982d200543eb87e91602090456f8b0b03fa11ec2398585134e069c82141ab95be00543eb8b0b03fa019c4ec836b08f611cc1eb83d9146616144d382c701363d020b4c067003e009c2e6813b802a04ec30081ab02761804033846b08e6300421084250c021a642fb89d10fce12f44ea8609138104364de89d90c0227541da83490c061c844e7890f0b7a076443181cd136a043417d413b86d6019c0b481eb0276276434c86ab058639446ef82a9056a26ca161c0b5016202ac7898f811cbe05640ad8f4f0ebe3dda15cc5610ac60f4c4e3424794421fac50b40ed8f5e0c4c54189ff0fae1fa457d8af70dbe0adc486892701da267c123897f05e62982123c5610ac60f4c562424195be14240f18ac883fb15842b38563134e0f4c564413b83fa05a416884210d5604ec25e865914e107f63f5813a825f07bc4fc8a0314160b54486892701da25f41d5812e83df0ea414c41eb8d4a00520c1cd35006d05a600a836b030605a4033836b084a108430086990bee30fc4e841ad8c06273a0c1c1830c0206ae6188421084a180434c85f708d611cc25f87e718de2a6c30a8af683070dac0b4c6ab21b904ee3558c04825f0d445de408183de0202092cad90ad2288208ac01f004e01d408a8f7a821b0e2c4ec4105945a2a1c17289a281eb10942f091c70bb5039e37a801f004e01e403a862f0b7d02de4f18307140502661eb83e0810310942e54073a21626fc5928ea680cf020403383bd08461084618806300e612f44b88adf035a026456484f509f203d40f1856101c6269c9258a33079e026c0c18f091076071440c91c3016e0ebc1618a068133019c04083bd084212f456f8c3100e625c40d68063084a48e457c842301d2142c04c8b01069e0434416891901ce0494301810515e240f438084e502ae1382092cadf08f611ac211831d12ee1b7452684e517ca1382082c425084617a43018af1239a1c0434884e509c2055c82340e796020d3c56f8ab7120e03663d78014813330c40398971003e00c409282b916da2adc52680c71f45020603383bd084a108491c836b1542020404c8ac90a1e1434280897116024d1455b4099803e108c01380988103019c5508425084248e457c83bd06d6007c2118027010210ac5648099a6b6427c03b812e81032a8421091570c0a18248e78b0080cf0ef42128421247201bc109836b003e108c01380150d4a020425e87e70fd616c42da85ab09ea039c04c807702d203640338e3281b329c40d5902e8133108421184f5076a00543d7835f020a07ac09d8a71205e0d240d287211322243c55588630186036404c8a3c83d700543d78a83205e0d240d28721133e243c55588630186036452480998712026209dc609225d0416109842115ee2a745438ac7205e10ac0d28da322ae43944d183e5059e0b241ab812903d6277a073c0150fce04ec0b480e7153a2b1c28083091565039e00a87eb0fce1ebc212824101ce29c45498503152204148e684e3147a30a40fe4241802a1ebc286851914f22b145518609020a138c52081fd81860e243be4169803e009c210807712d225b44aa86090cb104ee09d8a9d0a1e2b1a09dc5110a4a2a4a097c3230666091a040c0150d320dac235842308e6108425f8081025e04ec0fe824109ea13e407a81e30f421f4484a82af02d2254449d82e5128d0abe53e8a2105ca266a128cbfb04a2147428b8ad884a3258c1a0896c8483079c09282298452257c20a895a845308a420a850b1551)) (q (ReplayFast.packedGroup 6 0x280c50589f112fa27d40f4c34901d502de019801f03e208ac212842306f21ddc3b488ab0e2a308405b416d81b205c409d81d90066007c0f8822b00ae1f6c0b680278126007c013825700ea09447078f2101463a220ecc0d90456024c235801f08e600c421080e1022e12fc355845481cf1094073417182e2015a06fc0df021902661e3890d1232249c445870b07f60b4404c41d388e6108c23d858515b60d240d68721121a2464493888b03b2074c5b78a3683a70d241e3856303a61e645578675143507665b78a1c83a7158c0758799133e19d44c0412d80ae04b40b8c3bb242504b606c822b00ae10940b8812d0307199c35585da825b019c4f580d90456015c019801f025a0ee43bb81f9115504b606c822b0d4a0364115817100ce27ac04980570066007c5d28a53115627340fa81f9025a257450b89d323e505c603389eb00ae00cc00f86fb0dfe1dd43b88a81147607e40398e99137e075c07ec2771d0503e61dd922e81270364049822b01f2015c03787db03d205c207cc22b0126015c03787db03d207649098a0281d30f4c56340938126015c07e822b01f201bc0b881d901d2484c4fc4171884a108c6a0876881d3024c07e822b01f201bc02b860d03a6076410080e913ce05b63528ba481d3282c1e38171018605b4095834900ae11ec1b3873918da060c43a897317ee257406f894313e2042448380e9121a27d449383d30ac21c2a100d21300ad060e1a48929121e241c0c18a6d078e1c2c2b0856303fb0f4c52b4183910a24a402b83c107ee0fec1bd81e303fa25fc2b18183148107f652780df1575074e02b822b00ce074c0ec921313d507be2b083d3030d07660ec8d391ce2432c3b28281204507662fa8ceb1ce61d9413b903683a7019c02b842508460eec3b489eb1a7217d467540fd8e3201a207cc05700ce0f240888719035a25743d781d3036229d451d81a70dc60d0c51a898d121e2e2c4318a5301fa05c406180f905fa073414b8c0681fb019c02b837907761ddc07e89eb039a22aa0e9c05700ce0f240888719035a257453e8a43034a28d44cd890f12322e2c431888b14b617ac1bd82cf01fa27e40e683bb0cda0a82049c06700ae1b7437e86fb0de61bfc0e983c903d206b40ec87af0eea1dc40b880c303de06c45688a43012607340eb82a113f107be5408a3b01f207340eb82a113d507a60338a8703622b620ecc22b03a6015c37e86f300ce0f240d681d90b3a43a40598ec683b3019c53e83f121ad074e02b86f30dfa074c0ec81e903d709440d6cbfb26b606b20f4c0570de6074c0ec8067045601b40f48a7d24422884164901a83d308ac02b86ff0df6019c3e18a811476488450b8f09013626343b686730d062a0c301820312ee238c0f441d980ce08ac0368057150e2b649108a2d059240742cc901a83a7015c37f86f30dfa007c018877502e203848178bfb26b606b40e8cad909fe2b1a0d6c515166106ae37086030e3d01a6033805700d201b20ccc7110e2601b20c3ca790ac62a3a0c1c2d1059e02641db89f50ac6282a04cc09913b505a602b87870f161a3c3b28335056504ee01680568223036c08841158fc62da2088c6fd021b108c2ae84e681df084c019801f03e21094076c1990df6039e33385e2818b07342128a4b03aa07445758a030df64ad2033c0d900cd026615c856712f1024e5688ad914861b8407c406780ae1f8c1154057818a0054033801f004e04ec03a807900c60dac23d846b08424d6c07680ef01261f9c3f480e70c664d1402b85bf0abe1b7434c810d0132152427f8f35138e0b4453c409993962b445218a7d0402181c0ea8098821b019c00f8027027601d403c80930c6616fc36e8057268a039c00a87e901da1a94062806306d6271453a8aad147e08041688607030602661c48c78812703bc0498067003e009c09d8079002a1a9403a935b084a2b1c04c84bd0c562b648e684ff156502660498067003e009c09d807526b62b1c4ea80ef01da031400a80630066108c5758607013207340fb88fb021a2acc11084ff10922b6447089270fd61f542f68a87160e13bc1c9409981da019c04989d50c0e0314100801f004e04ec03a935b158e03bc00a86a500c60dac2118099022207541d681d3149613bc50188fb03de2acc54384ff068a2b6411287d510922c1c493839282231aac83a409980ce024c4ea80ed0c0e03143738201003e009c09d80150d4a01d4031836b059a0b1c168810d140628b45438a4b0132075463c8379054103be00a86ab01de44ba086c13b00ce0dac16682c705a2280c5168a8707ae04545b040ef802a1a6489980ed084217a488e40ed8126019c00f8027027601e400a81690d4a0dac01989d115ee1fa4073863315062b9c02b82d1030607dc830409380ce007c013813b00f200540b4807526b603143d7806306d61b7c04980ed01de044408690d682d310942108623025f1a642fb4111869a08043058471044904365698509158903be076809300ce007c013813b00ea4d6c062801500f20dac4e389cb0a120ef408690ec81db024c0628067003e009c09d8079002a01d407686ab13964d6c4e385090d4a1094019801f0846108434c85f713a203bc088810d025e23ec8e681f6825f272c23d846b138a157c2a4915e821b108421286990bee27444e589c70a121c6435287af08f6) (ReplayFast.packedGroup 6 0x29b438585610ace158c0fe89888127015c00f846b004e025c1dd8bbe805b078c016822880db1c8451a87250dc2180407a8a46806300cc115807300ae007c2358027012e0eec21280310842270c337878b01c21b74379806d05921aac34c85f7012628b45078a251436251c51480c70c063ea2049c22b00e6015c00f846b004e025c1dd803313861e2c36e86f300da1a6415e82b480db2c8412881b100da0fe405b83fb110e48a4390806880db2c8400f803101c20314443922901261c840368ab3149625b417080c71f3503161fd8b6f078e28da049cb21245220a43908ab3149625b40638b9080db26cc4da89d5024e2dba034ca4b00d22992019c07300da00ca039c057003e11ac2e9802680db06c402b801f08d6009c04b83bb177e01cc0368069149501b63a080b70da61b1c0d8834901fa243448c892711162dbc1fd83f705a201b2039c057003e11ac013809707762efc3a080b70e62108c5328a39012629b451a890d124e1c2c2b0856315b6295a019c1b100ae007c2358027012e0eec033878b0de600cc525806914ca2e2c1fc810502824742034c33d160e0dec9848883124e25fc126856106c203a44d1403380ae1bcc36e811103620d240f58721121a2464493888b16de00cc05b83fb07ee0b4403486c50d7a01b61bd89b5149e283c1268357130901a62358473142626e417884be80670d240d8805708d6007c013811103d61c8448c888b16de025c212842117160fe40e989812472460c16889b2804f009c02b8069006601cc36e86fd0df61bcc37f80e304260af403380570f5e01b491082e7245e0de41d280d703620d143e18bf5149603144bd40d7950e2a0451d81eb176501ce037802700ae183435886af00ce08ac393806c806701bc013806700ae00cc3068073137a073c071407380de015c3068067246e01b4071403380d2009c0338057084a00cc00f84210dfa1bec37986ff00e62a1c53a8a81137a28ec28a82e1247227ac0fc8a8303ae303446b907506f21ab4351878880e7015c37f86f30dfa1b740348027036201cc51f8a4b136a1f0c1a485150e420b6c48c8b8f141d01ce02b86f3004e01cc08780e280e70cf403481b100ae1bfc37986fb004e0af417082db01ae08ac3e1810b140601cc516917d0786439a071c6b10455035e358802680d3009c15e806700ae1094019801f0842038c06b83c9171625740888a5b148603944e582e1246e48e44fc8ad900d22b4c37d8ad103f21abc0eb860320e903960338a7d057a015c07281af00d3019c53e8ad900d207ac09385ea81cb2aa437886fb0de62b4456c81d503d6039a06bc06714fa009c02b80ef1486035c36e86fd0df61bcc5688ad903d603944e581d501cd039617082db13f228841e180e481cf2b6415e8611241e049416b89f881af019c53e833d00de0af402b84250846183457183c701da1b6c3a08a5b06f60fcc44388650212039c115806d246e035c4e58ad103aa2d1a084c66d0cce27e48be8ad081df01bc013806700ae1bfc30680ef0d4e1a8c115890300d903be03780570dfe18340338a7d004e039c115806d0d5e240a073c06f0c1a2b8c1e382bd084a10843d7869b0d5a1f6c2ed85f715b22b440738ad281db29f415e84250e2a1c440cc8ad315b208ac1a486a70d5a0fec2ed888715a248a40d540e380ce29f40138057133606941e280e30e8203b415783f905b603bc37f83a125322e92077c9cb13f201bc2128033003e108c52181f101de039467786dd0db503b602b874100ce29f44cd83c5034a00cc00f81c5074e04444ae8aa914861bc407289f905c20b5c917866d0cde07dc51086ad144e2b42072c33d057a10941c380ec81c7019c53e899b078a069401382bd00ae1094071837901ca07141dd83b9022227e45218aa9067a1bc4076c3f3110e21948be82fb15a2073437d90c281cb00c423d813d00ce29f44cd81a508e6015c78482af1f7648840c085852065038e23d8c6d14b6019c53e899b078a009c15e8057038a095c088895d01862aa452186f1067a0dec87382fc8127078c0168a5709fe2952039ca4b070e280a013c0d90456024c02b8425084201bc3ed87cb025a05c4013923900e6038c07280b701da292c501838721961ddc0e140ed833a0d241fd8887245203f4016825101d903f608881ad01db28d439086e3147d0396033805708f6108c2398b8b074e07142c290cb02222b6c10083871496293c51f898503d22902071c19d00ce015c23d842308e6038c5c581c50b0a044456d82cf0401038e05b82cf0592280c50589e713be2fdc39c834907ee0ad44418673051501ce0ce806700ae1bfc1dc895d06a6039406f81c5061a07b45c580c3016e038c03982cf05920cc4363816913bd038e86580e314ca297c53080e786920ecc0d540e386fa2a5450189f1068e0ecc15540b7878e0f045364073833a0b3c1648a0313e2250c4ef8109040e274c0718338804f05c409680d90456015c049819d084a00cc00f80270dfe0ee4039818303e901ce02b86ff04561f2c3ed806f084a108c18580e7064a0cec3b286db11561cc450189af141627e44fe809905a9009e0b88057084a00cc00f81f101da024c06c812d02e204ec0ec8033003e07c411580570f961f6c0378067084602dc0b7816d08061afc3b8802716e2071456d8201137e01cc07e8e988403))) (q (q (ReplayFast.packedGroup 6 0x96c32d401da35e0072017c489005d00ce4358032822b0ec408a41db84ba076a0c8c04f032107b6037866283d7098c58a40ff810a03fa0f4c4a7106d079e1338b1e83c71c0443d401b80361c1c80384ce83c3157c5f28a1e83bf077c0f089ad058226c20f0c2cb058a27720efc9e913760afc50a401d920646fc00e41d9894a44520eacb1d08ba2f3a0bcc1791eb640cc0bb8fda82f305d478481791ded04761198301081204741b241d3814638e201ac4cb006907465528ad50a3a25820e7c717088106c60d88ba905fe30cc1c08c4083630fa47428ba8835f1d2c1b841ada1c643d438d90e883571f041bf910e827304e400480a080db010426b806c834f011c05f412586d20492098c2690261049612e8391202221e2036c2f908660a440368808821f010c17c81a11042033a044c089021d031e12d80c6821f010c0e3836904c6043c05d812482f715e4067417582f605d2075c0eb09f5069611e91b0833306343d14195a1a227ea05fc08d017e00d20c3d2a72651060e5bf90ca82e308bc542416d84ea097c85141698e36398a017c53503f5006e00d802e821b191c086413d89aa134c466413b9f2a04fc7e04137a66a05cc2c1412d82ba38aa093c5e901b104963f9846526ad047e70685c91c750446022849902d5043e05d8087038e0da43f888331241041e2598106821b150c06f410b8ebe443a084cff3227d041e2a1864901bd041640e924881eb03d487183ef219503f602182dc81f303cc09e40c58ebe031207bc585159e15fa07ac3eb124903be13782f90eb60e52076c08725d1036602c80d8802b00545ad40eb802a03da074c0150871039e00a849481cb005439e40e3802a4bfa070c0150d0d037e00a848481a700540694035802a00d206cc2ad0c86247206bc263233d0316320826301890276156809c81a314dc10240138026118c94481de819b1d2c1ba40c780860be40ed40c59ad2078205bc8bd0133207c00140978c8614d41b48137023d024e13181e08103098481b40739f5a3e6494e8ee880db207c6654069a1d204d47634067877e435a02dc05b00ce31a42838c6280cf147c2868c5e80b731546288509189d000e06880030199015e2758762806700549688495130500c600a820b041e00d2016c41b0a62489a013c05d0421007e24692ae802b005402b87e100ce015c01380d904561f6c5438067004e03641158057003e1d9c3b98a7d08f61094211847300de1f2c36d8717160629e40c3802c804f036400f8057084a108c11587730ece01bc36d855d004d00b62848dac804f08ac016802700ae11ec2398717066e0cc43888713160600c40198a4315522b8c55f8ad9067a28d4075890d133621cc5c581b514b606541bd9014806708ac388802d004e007c2a38057036200cc1a485a501f900ce23d847316061c4c38883310e2e2c1c56380690ac609140a28d4880631c4438b81ad03a22fea016c02d00621c5c388889f1b2100c602b801f0ece1dcc02d402d803e157402b402780ae007c3b387730ef2019c212842305de1b6c192830d12ba0f24388871703ce055c6a3401f80ce015c235801f004e025c1dd803105de1bfc4ae80df076e18341e4802d006601b40398ba5016e020457189751576276c1a382d100ca0fec5e98887018648a417a8907160d0206036803105de015c37f860d003e11ac0138097077600cc0398ba5016e02044ae802d00ce0f241db809312c6272c52d8ad105a2019406283171111024e02b801f08d6009c04b83bb00621bfc019806d00e61e2c39882ef0c1a2e9405b808112ba00b403383c9076e037c06383470126026452a8aad138a137406240c7929a24fc168834507f6220c493824d12fe24ec2b0856307a6257a049c057003e11ac0138097077600c437f803300da01cc3c5873105de18345d280b712ba00b403383c9076e0d1c04c8907018e0b4403280c517a6024c53240c780ae00c4235801f004e025c1db83bb177e2752062c34708461084168806507f62f4c4438883018620a4493830d05ea0c0c4bf83230d922b1a036c03300ae00c417786ff0c1a11ac00f802712ba00b403383c9012e0edc06f83bb14fa01b44a88a75137a2a3c529834b018a24ac9148829120e041c543809381860bd2018c0670062007c2358027012e015c1dd8093151e01cc3e587888127007c2358027012e015c336878f00ce00c40368a53147629f402b801f08d6009c04b83bb0f121ebc062892b2452078c53c809317122a1a062c739079a1e3c126870b03de2632036c06714fa015c00f846b004e025c1dd874117160fe44c68a17034e026c784814106e900c602b801f08d6009c04b83bb0062290c19e803300e62efc56c86e500da270c0f58721121e2464431888b018a296c5c583f9133628840d28b6e818b0cf41bd85eb05f60af45af406d806200cc115805714861f2c57183c7003e11ac013809707762efc56c86e5067a1afc398874114b60dec06281eb00da2434487891910e6218c445836d05fa0fdc09580c3033a05aa062c06700ae043408880c3079224e2019c057003e11ac0138033012d00c602b801f08d6009c04b803100671ebc07c403180ae08ac3e581b1004e015c01980310d7e1cc43a080b7005a024c590806900da243448c892711160fdc062837b149e1c2c12685610ac626141e98a40818b) (ReplayFast.packedGroup 6 0x76e1f68eaa80d7372c7438e611d7e00dc90b80510206076a034c67300d201ac0fe82551e1e39ec0458135203a02ac701805f030a113c20b80d3061d09560a98eb483fb01ac0b08e7502ae01aa0baccb915aa07f2035c0690ce601ac0ba8255059e00d426f42cf9c6a02ac7ac425580d201ac75a817582ea056c26f8dff01563c220bace75057a02264738e4880d701a4044817500d6436201ac08b0952011402f844f028200d2035c24d206244e49a48fa520e23d648958e3500860864225810300a201ac400885302b20504167424d808a4d741708baa82eb01a40448eb481b3172404940898112056c26f90170d5203620b9cf911e124004813809320190366358934920763e446ff902f206a3c2480090370e36014401d844b02060d1a044ce7501121aa474d40899cb23a6c25486b111ce3aec6e58ebf00a23a441568089028a3a440ae8e6904aa3aaa044c63f11ea02245608eb681434b441b98b088113129c40888f50142117c0b9878f161101a60448069049a05d4787904b207e41042f4844501b2404a0bac1611ca639dc73f8e79094e0aa402c85e9088a247c44b889911fa205c33e933b0f1e05cc0a591c902ea39f2126c08902ae054c72e8ed51d8e3b0c2f4844505b503f63b6857e80d3022407e80691cf604d480e406981fa02240a98ea10d5203f404481531d863b5403484450ce60b7476b40fd811203f40b086a91d3e3a9472b8e9d0d5211140d041db8e360d1a07ec08902c20cf2044c0fd049a0c9419391c7011240fc7d8907f02b2010c88982f902823f940ed90b48113471c15e849f0112412c80285e90619022624f91c701123ddc79181ef1e6502260ac841b238e01641a09075028202221a0c5e92256111406c90a8864f03f41268eb5064b0c940b291c7064e056c7c990032052010c17c814f1f76076c807432782b640d424f91c7200207bc80643259d62396473a8eb9064a111475943258bd20aa424f8b51112e226447e88170cfa4cec3c7817323923adc0c081451cd1093607e824d223e44e41928f791ed211140058f32864b0aa42f4912b088a08ac1a0424d864e03f4192815b206a056c81b8f09049a40ba192ceb901fa0b1675d8eb3049a396207ec0fd064a447c75a90d9238e4cc471a90711f4a44e4162912a864b0c9c07e832506920d0c0ad90168687471c998815b1bfe400481782c51f210c9674d86a901fb0c941a18345223e436481881590282106c9a48fa51eb23f6488290712152016407e43459d42397476a8ed71d8e3b0c7698b35112e225447e88cb068a1ac476d434982b640d21a3c2190b9201ac401861c868b18fc2b9809b15810d0e19e815b206e3c24816902f206a08ac156900c867b3acc75d8eb91d620c7e222831e864b0c9419e434181b2430219ed13b22723d6488f912b0677111417543378b4e12ac29c91c90afe062c66884f902ba2fa443b4331a05e056c759432596e600dc2218325064f40b40ad8eb0864b0c7c0ad8f09201a2bbc81a431f9cb23ae45778e90863b0ab41154319a46a432a18bc0a721b50c4e5a681a6861b4074322901286170f7467f428ba1960a2c871430989c6325a183d105060a443a17dc36f05f63aaa181d0cb056e423a180c2af1fa90bfe7ee82af21590bf626b88f685f709f422c42f5a0ea3f7402182f385f214d405d820285bb397476c82dd1d850aee141822f06420c7c20382ba85e33ba479781eb1ded0bbe89380591ec10bae57790a8851b22d43e340b789ae0be408080b684ab0da4135864110a60a3404d825485cb42448318f9d21d648d47e4409381ae1cdc04942dd95de3a52044d119217e3fc40448fb685b7036474a42d78a8a037a16ac36904d6116a15bc641056d0b461408b7c826702ec0c08133119e15c2067c0bb00860be44828833103e033c28d80c8859f3f6488290cd21510b3601e803b1f290b0e10c82c285971c6c60f42c582061ffa161c0bb05f22eb215bc53504d60ada09bc53501060b0a004c41b0a6a020c31f8467106a079447a88910bd232542178677001213ac3c781368587190c134836908c246a2160c63f055a099c0e38ca7001a464a0d7c3710e9206ba04cc09910a90afe20d80888427084c54242b7856e4d1a10fc54d25824ac205bc0b7043d0ae68eb875d0ea61aea15bc3690e090ace81382af84d64982155cecf100a275a087c0bb021d0a5e3af880d101623c445f926d1b850a460248df700e90a2e3ac875b21ed09c633280de827314dc0c0813884df131c2af425d88ae49a212bc75f0bfe370a002c27705f2085c2e4800484a3466c4b2424d855208aa123cb7b23ba46fc8d792b2848b18fc11842418b9249c2119c75712ca08c44058465216d081676788e91cb506862f480d91d1900d621d8b4d0069043e22285c90342085c087883f1082223c47284310a061872076c75f083614d407687f7112222e4102422b888a121a114c0bb14d5089e0208271012908962778c8c844709fc7c7422184e609e47434211893a4b7463f420f9bf622e20c3c1870f59081e8a085c920e5001679388470009081601792cb0aa5080e0678201a582154a0feca730f4a1d1406f41fb948a423a0fac64303ea1e5a0fcc1811cd107d6295867a83e3129c0c08571167a02820eacb1b03a907060e0855e835f06bc5bb808d01bd002e130800a83df)) (q (ReplayFast.packedGroup 6 0x163c83691d5063d04ce838913b190e126c13f9139255e23a4051888f1c6a0b748ea911e80e70d8435483650d6204cc1b38673006e18fc13f8b45046223a48d68072826741ec83990771f2a166410d853120d204cc0a18fc086cb1aa4838913b190e126c13f92af11d246b485c90a886c31ac41b085ad0d524854271836506ce00dc31f875704fe10fa1b3c037229a1dfc7d74365a0ea41ec01b8f950b321c6c3ab84d7193a26dc64d43618d5241c489d863f093609fc4848fa483fb09fc119406b803e01ac35481fc85f71c6c85041fd850e3a1c17d86af1d723aec0fe8c811b9608641a7835f8d623afa1a7c71b069d0bee8ea807f1d0e05547588eb905ba224475d85890b920bea1a7c4e91f7101ae354801f00d60c32079c18902864cac2c280f325710d2620d834881f34cac07c8584861b1abc75c406b861a07f4358806a861b18049a884e3061a3ac422786b1179a18040948ebb269e47d475f430d8c020c321a4c7570fa50d0e24584328573129c042841b25ba0b7213dc55508ae153a132c63f0912135c25387ad0a6a206c40f882501fe264c4c788bd083e10741e582b90aa5094613282512539016e38d8616803f09ec00f86af02ae0d2200fc27b0a8e016c1a790890d52151c02d80a316ca400481a854700b619cc81b8dff04fe007c18788e9068640b21a7c15704f50d1686e834521bd09ee2a3805b0146151c02d834f17b2151c02d827b069e422424784530ad605744738145014e033a1a7c6af04f7151c02d827b069e0d6e0518bd8869f1aa41a74357814637921a7c27b0a8e016c0e9834f0a8e016c0518e3b023e09fc00f88e9235a4a7470b434f8a8e016c18fc0a31c190b4624682d084f7151c02d827b26960c7c1a4c5472112016a18fc8e71696057418f434584fe172400f88e921aa0d0e44782dc863f029c1a1427b863e09ec354854700b605741a2427b863e151c02d827b0d520d1681a8f910efe40da13dc8e70d5209ec8848fa92292086c358914c84f70d247cf827b1f420d147d543498efe00da1a2c48d0b9201641fa431f8a8e016c800815d063d0c7682b831d20d90c7e83a88e724b612347ca906920da0b44172d19d05b9089614089a483d701a41438105029e08940b0834502ca440c0548df31bce07ac70c4225809a114c0a786af16e60594056816105ca440a082c069050e013408286af069d07be2ca8224820b013462c8453029e1abc0b08b7302ca02b4067d0cb1f8e0b6c8308f9b019e436a026c10503de3d5c0f78f5d03de3fd41ab804d011619cc8e3831f1e763d7c7978f5505e3111400541ef83de4d241a741ef809a125c045867311ba471c18f8349015a435c0f790df045643520f7c6730ce1041608282f103de0d5e1ab8f3a86b3112c6ed4357816a376a0f7cf5d008a022c339831f1e3e3cec7aa849f03de3cba1a9c49f03dd0bc608282f1069d0d4605680a91c490d3e056834d8152388a178c105011619cc0228165063e0bc41a4c0ad21b90bc61788349069702b486b4349815a0d0e86590d505ba224442980d7211d0bc60569060820b1aa40828165029e058478f82f11e9104160828342868f02a47194343829e05941a3813506860d242e480a91c563794049887f0d62387a1a4c0a91c750d1e0548e0c868b02a47074343868602a47174343815237a46fa81eb1c350416082824d214e44bc898911d013a41ba082c161029e05941268105068641d48568fa9221207ac7ee4343867a036483b910b1fbe07ac7d540d9845641b47d080d922010cf6857822b214904161568673184a415c84d8f991f8a429416e810101760414448428780d20a1c72c80a91b963964056833d1d3506860d08ea4867b1aa472c86af067a3aca1a0ceb1088a3ae20f8c1f11d710cf675c882b03e307c4758428780d20a1c832432783fa3ae207cd2d101f10a1e0348e8f050e3962187c0470ec6061402f844f17560c3c5b98325a5ea45ea18fc4a90ec606142278b4d16e603a2186cebb063e3ae2143c6af03bb077414342dd888a2d42143c4a71d963a2474982ad050e3b040c285e70d5223fc1338ecc850f390c04ec4a704ce02720eec2dd0d52129c7588e871d2207740c282ad050d0b763548eb903e311147488aef1d75026617c809901ad01a602d903100d2016c16e830d1eb207c486c80ab1c6907c60a98c5908a60504829832508a6414c0a08c590d5644dc88f805921b23f640f8913e864b43a47d9915522ba120c7f341f18552164c0f8430d8d5e01a203fc45300fd0b7675a805b80d2016c73a830d1e12316435782dc861b39d43578f09061a2dcc0b0814f1f7640b480b8f91090640ca075c0eb20590c3622982dda02e03c60558dfe81d73e445f9903280b7056c72c806901d6016c8ef8eb31b96111c758405b9d66239c22185b30d5e2dcc35582dd1d0e08dc024893d1cce468c07891a702ba016a16ec44316e63adc0ae8157028a398473480cf1d55016e221805a81d7056c07542dba1ae0b3e86d8f9b1f8e2fcc86a40eb81d601a207ec0fd0b0103ae07586af1c91076e0558e9a81d7056c75984530b661a843578f3908f22dcc47386ab02b60b3c11b8049127a399c8d180eb234e057402dc1bd00b63afc0ed8e9a859f16cc5b9815d05423afc75b88ab0b262f1a161c077169a034a12ac103058507f6759844b1b95) (q (ReplayFast.packedGroup 6 0x24a06cc49311ba388a049c00f000a054c71c8de51c56047c70680931c2d003e0ce800f014e00140ce812d001d00160ce80f3011e01a406c82a90b5a1adc0a0815920a6110c2298005238e129c01b817b05fe44220bdc4a7059608ac1809100800b067407980d9057a414c229844302b6054c2718159028216b435b849309560aa40478069011619cc0028037021a1a9415a837502f644247d4859709ae2fc20bdc17b024e41b47d08fd5018e44020bdd057214a0bec8594005894e021431f80052212448c7ee80ed80b203b2002c2a9045641b488080051f4103660ce80f301b2471c2d686b720a64d24221845321be423c86a8aef21b903660ce80f302b616b435b815302820564829844308a60364830806721aa3e6c86e8fc721962d4402182f9017605ea06cc19d01e6414c2298443008a463c12c81590282054c2d686b7011e01a435480370912036488491231fba025c85640d985960ab406c42cb891202147e290a50a6a016464a401b9c0a006a076c48901d9095e24482568583129c160429789120a5a108c41b0421094624482fc848f01241234139894a04e2077c3ed01dd08f624f8c8a805b12740164237891239aa036c48b00d907b633581ec825b04b416c8237027e1aa405184a71c76385c6f882af02aa38aa11bc6a90146122c71d8de51c2e135c13682330d6238fa096c2d924b204b40c6c15703a504b60e9863f0d62028c6f28e3f046a04b2079c00f014e03ca09bc4ab0b5a012402f8bab089e1d8c0c28af3097e11d427984910d6616bc366918881e7007c03780f3026e151c2d684ab0d5e114c3558d7b097e24f48718023022e1664033818c826f12ac35784531e724362079c06f003e003c11b848b01e604fc8ea813721ba3f1c86a85350572190c8474137822e475409f85ad0916129c11786a902aa01f42218037047a42b47ee8137221108f624584a7047a049c7ea8137220108f624590a500123f12079c4ab0b5a151c024867309c603cc7cd806704a2017c11e4251a1ba16b433990d50bd20b74448880712ca096494b8c990b32438c35281c281e712ac2d6848b010a20ac354925904a2448c7d490ad007e275c4028bc90a5e14d40798fdc84a320ac31f8251024e09b47d082310d6244a2128cf99067a00fc1518a8902e2426a11bc00f003e07ec128822f24b208dc08b807d0886055c89c82eb223d094686e90d5024e423a11bc23722720cec88f42378c9a129c35883370f1e05747408237055a117c47a8807252508de7cc90b30436426a0fdc8e710564362007c01f001e384415482870a8e01242d684ab03f608dc22986ab127a468c73384bf234e045c011935109c6300c608851f182907ee339826b04a21b340c241a18b320b2a007c01f034207ec74d82870d520c7c09f81430a8e4d4475d8e911b96398475582ad0076040c007431f894e021435485ad050e3aec7488e690c7e14d41578eab02aa0a0c2a393510d62151c6438eb91d7e00742cc87570e362b5c97c426b9d723a440938eb0834301bc00f81a104a3114402f84af009219cc2d6882b047b113c3b1818517562bcc2b5847509e6462424885af0d6506860d081fb8d5e3a6a0d0c34103e2068474e41f18d5207c2093c445024d068e245863f05022e5207cc1890a8a03e207fc48901fd061e0c08186801f0c4413588e911da46b440f800e819712243af8553117222f43fb881f0022032a00fc05b003e068c03541f58156405a0d1c6af2111007e00f805b00d640040d186a92111068e5b290310916010481b827f063d01ae73a805b803e01ac02d81fb014e068c74386ab0552129c75b8ebf0f2207d474841fb803e01ac02d8e9b05b2068c74d90d920c21aac87185990916436c298879103f643548ea86a11f36088c86f41fba1b6129c277856d03f6231a0d1c1a306d6068c053828705523a1c75c8eb70a6216340098ebb06da1d8c0c284eb0bce1a9447c87911d7d068e1b28e9b21ba418486c90db047a068c86a91d504a1068e2c684a709de068c16e423da1b641841a290df23aa09fc7c78f9a80b701ac02d823d06d6114c35586a1014e12ac2d684bf00460aa414388ab1d7e166414d8b9e847b016c035801f0d561a8487183711d3506362718c1101362d040c5818d047a06d403e4371a1be418486c88ab06cf18fc3ab8041087d016e00f805b06ce0dae0538e0a86cf029c743836723aa0dac1b6c6a506823ae47588ebf05f7085c16e85e905f50dae75882c51d710d9e1548287095616b49a884e306ce124425f844f0d4a19cc75c8eb11d7e17a42cc8c991ffa30421b3c4e326a20aa474381291d720b1475d8eb11902113c60980230ad5016e035801f00b60d9616c8e9a80b712ac2d68e9b20c243641b28491097e113c352825121aa110c0aa805b21b909467cd8251211d0d96830834523aa00dc86e877f1f35068e2988895119615b43c881a28027085c2538085091209cc2e48aed000e004a039c5350f5a4b042a5406b803e01ac357807283a7028c71a413b814638da099c0a31c7501ce03986a9026604ec020848b0d5204fc042836522923f7413f8535012a20145e4912323aa074a1b2c6a906c9016e020848b05ba17a44488897100e1fd41a1809500b6443a1b2c041091600dc1b0c27f0b920c7e95788f3101e269209dc48b018641d483b813b0a6a) (ReplayFast.packedGroup 6 0x41cc86d80c71fb501ce8528f99126e3f1201ac6a9000d0076003819d00d20074354835a803b067403480070d520074053815721b1007600386a10ce60014003819d00d2023c02d86a9014e003486e90d921aa11140a282ce8027001c00286a9062d003e62c8034801b01242288076800f00140ce8007001a023c0a98069001e38ec8a18fab030e05047ef400f801a001c00786af02b20072007c19d001a023c034854702a6138c00380050ce6003c00e8cd304860ad433880130156418403390dd04322d4a009ce371c72388c7068531002500760ce808f00d2054c00280850ce60074028858d056a19c436c85310a8e138c244863f0ebe154446088b911e2161c99780671431014605590da803b18fc71b8e2b1c463794298858d09ae095a007c00d000e4d24094815926920674047806902a60014042800f003a0504042800502a6067404780692692003c02886b100e6112c7ee81871f5100762a384e320e6441c7d3820709ae040c17c8b2f176230d2007c4890c7e38dc7158de51c1a1d7c007400d800e00340998eba801b00740068092803b00340038e48801b1abc003800d06b6076c6e5400d801a001c002801d0d6204ec051858d091238e471f87570f221c6c3e2892f117635da00ec00d091218fc0ce805b000e001425380850ce63adc1938eb90a62163404b82830d623afc00e87570f221c6c3e2892f11362bfc9228b04812f001475b858d0a6212242a3863f094e02141b786b11d7e1e243c8871b0f8a24bc44d8add097a2a7a006c00d033a01a4049c00706b50036006819d00d2016c00380930952025c14186b1003a074c00286730b66123c0518e3901b238fa04bc00d033a01a4003818d012d03663c885930e3605d204bc19d00d2001c358809702f6051489f910504363e9204bc097091a0a045318356812700340038093033a01a40ae81d28127001c358819d00d22f6c0ce8069112627ec4488093012f028c71540938b124a8c5f6400d833a01a400380050275001e002819d000e023c0a980690282003404b8c590125025e006800702820674047806902a6001433980350127450c7d58fdf126e4492006c00702b205040ce808f00d2056c0a98005094e021431f800d0d56316435780930a6216340d1809722023e8426b80d8812f14c4244863f094e021420d8591046e22e41834093810a44847ed80ed220d00360ce8007011e01a40ac814102a600143398035091218fc9ae8259001a14c42c68d2f030500368908fdb220e025c8554007801a001c33c8eba8023114c49e4007801a001c0ce805b000a021431f80110d56114c228893d022e024c098858d014e068e244863f0a8e4354033834921c504c686d91471f4e09e41184093891218fc2a38eb71d624d4475f9049069100460ce805b00920014339801100ef113c02f8763030a2eac19280768023001c244800d000a024c18b85310021024e7588eb9058a3a6a006c007033a016c002882b0d5e003475d9143224a45242458531212e0ae2006c0070126122431f819d00b620ac00284a7026205c41518155025a0034890822b228104c600380930912067402d882b000a04c4298858d03064d1c46088f10345060e880858f221104c68839121228211145a8927d0345024e244819d00b620ac0028eb71d6214c42c7830c800f067403480070cf2001c0ce80690126029c0ae90d88127067402d80690262001418b80930d56114c49e81170f2a029c7cd821b21c505ee7e98fe304363e2a049c093027e029c5e190cb21ba435417282d08263029c0fd4093826214dc7e382a9012504c62468011814e43742c790d4800f00dc0ce805b105601a4253848d0c7e0044003817105461abc0aa812d001b00340a18092825b3e841158fa881273f541158fdc800f0674034848d00b620ac00391010d5e44240bd858e800f067402d882b0d5e04b40ce805b00d2123400882810d5e05ec41584a70126298c0c182030262001c437420382ae42a20c1cf991f42106c437417b8022067402d882b0a6e024c096c12d055a051488f822b227104b60a290a88127067402d882b1faa1abc7ee822b055a3f12008c19d00b620ac00291210d5e450411582ad2155003e2c6853109ae010c17c87d30022080a006c18119b64a840069264800b06743398005001e023c03480930b5a054c82981410d52471c352815925c61a8409682a9056a060c0558e1702f637c20c1d10f030616645aa417b94d6049405d8dea825b0674007808f00d2024c354815921961a94871875b0b321a848298443000a0504711812d09ae040c13d80f3117a3f3c451852c825b003c04986a902a63e6a079c4d70f5a4b0413d4093812600dc00780050282054c055819d011e01a46f28df109ae14d406c81591c550366244932f0ebe3efa049c19d001e023c0348547094e0214049815320a6050422686ab0d5e435401b90e300ce3f1c20d863f09121d5c2cc93228127003c0499053088605040ac819d011e01a425380d92692432c01b8fc7055e423a06cc153033a023c0348547094e021406c90cb006e3e6c03382cd1f8e18fc0818535019503660a98051033a023c03486b1006e01ce244807301b244247d4875f09ae0bd206cc5c904320d3c8878fe304aa3eba039c48920d241ec7e08f950ebe166426b80728127003c00280d902b2))))) (q (q (q (ReplayFast.packedGroup 6 0x27409c8035029e4d2409a869100c604840c9860102522d940bc8f9102062c4204ec139006a04f404e813902c2053c01a8fbb01d604f66ff813b82c2137a09cc005006a03a481c4133888a149a098c0fb09a2145c0e8412d811a14fc06f40e981d21a7401a908881d300d473a409d888a40b2049c44f169a1d8c0748184806b04b401a8093000a1aa4056809c812700d40989331025a02b40494131825a00d400280ad014a1aa4754412d8d2200d60568034824f113c93a412589ae44f2082c49301161adc0c287630aea19fc91240ff966e31ca071c6991d7d001e2568007097d033e070857e80b7169c29c908d239100d601a805b01270014870405b806a0d3402d8093006a1a549ae816521ba033c2d3869921c64aac07a82990b3e1c6c1238c68819f00d402d809302c2137c34a814f21ba038c16d4093812600d602d80050d3a033c01a80051fea05840b2814f049a449c17790791f5a03b68868fe1057e42c2067c69d014a02f60028ebc80ef1c6c625405b80b6436402d800500ee02f4870869521ba437c2cd869921c6033c7cd84df003e038e22290d481b329dc62b40cf828e057c1818fc6817b016c1a6409d815238a203bc09300b7016c002869d2279016e01b805b014a01da00fc4d70202007a03bc59b000a01dc9a481350d6a1a7483c8fad016e443203bc0050d3a3af202dc69d000a00d60548e3c803f14b49068c56803b038c33f8184800f1a642db4005803a001403480a7003d001600e8005019e00d403b84df000e40b402d9034800f1a8400e8005206e033c2a38005006a01dc05e80070552124c8c0816b09be022c00e84a7010a18fc244902d083608ac7c884d725e202742299034813b02748134007806a124c03b80bd2302033c00284df0ce6001c15a8547003a3e3481190092032432c26b82ad04561d7c2719021182e1aac3c440bd800a007481b8005000e00740678077006a137c9ae8299029a3eec06c82a90a6a096425380850c7e1224816841b03ca2dd407f898b113a2cac40888f50b7220e43a987570eba1c3499d890b05da06040bf831b125204f446680bd09da131206ccf8d2046402480c817d1ffd027699788ef117e0944819858b08de0272067c01d000a007c1548035019e057c0a38fbb201a409c06bc1250d4a40ea03bc01d00ee00146ff40cf806a007400284a7028e057c7dd900d056640da065c04b01163164254844f00be0b0a04bc4a9089e017c1894035803a007c00280a71ce9007e002801d000e405a00ec0ad006a025c047801d00ee001c7118f9b26ba0404149829520c2007c865908f0133019c04c4035815a025c00e8077000e00143398e2321be3e6c26f90d5006a01340a784531f8e2dcc05d8671232a436a01ac007012e007400280771c46137c86a841b26ba096431f8f9b094e19cc04290d909c6019c2cd848925e200d486d8fc7029a432c12888c111e20ad4338916b1572304204bc0ad012d00760568077000e025c00e815f2196388c9ae8293028e0584830908f1f8e4364063c0d706d2215c41a9362803b025c003801d02c2436200ec097000e129c2cd90df0c7e12240a3815f1f8e0074865409d89560b5a04bc0070127029474d4077800a02a400381f4803f151c0824007800e029400f4073a3b201f200fc0070146001400f806b8d5e40d200fc007011e007c0028dff105640b402dc1272019001e35480070152001481b800701520014003805b00d201cc03b8093012e05347dd8d3b1a7e01aa04bc005204d024e9a4900080ef04d40028f9080e704d42a384e300c604841bc875f1f22040c26b8c61166501ae081803b09ae18fc25380850a6a1eb4065882304ca216485c405b800e02a40028e74802715147a98ae4800f1abc00393490026372a003c6af000e04d40ee8dca806b05dc91d854c803b00bc0bb923a800f001c9a48dcb0d5e4d24009c82b03e1003e1288a770621001e00280070a8e003c09084e31bfe379426b81010d5e1aa471c8129023e2cba007c005001e4cc412686b50d5e004c00e80351f563e64156812c806b166c01a9125016e440201ac035215e049c8a440358b3602dc84d809d2211007683b831d20e9004e5b28172801f1aa400f8e6102023a1c2a393511d7612241af863f0eae315c46088bd11e2207c5a2865703ae000a003c287020a38d4998824d223e42a4838913b013a4142002c00f01460014007803517b1001600e80130a620674007808f00b6001c0028673001a1a840538035001e0074245908f21ba435432182b880a3029c03340138026003e0038051238e003c01a81da80a306740358141001e02ac00e80510b1a067403581530a8e138c3398035056a056400780052196019c03982ad182216d487187910eb630649228c1680a300d4007800500a101ce7cb81871f85003e003800f238e372c0078007238e0014339800d0d4209aa007c19d00d6050403b800f0ce600d40ce806b056a05640a980731c2e38340638e2a80e738246f18e15063237ba007c673006a067403582b502b2054c0078141012600740398097018e44047cf89371fa5031e3cb8859102a215c41a82a9003a151c27180c71f160da409c40c78f2e215c43e858d09ae48d40778c110b6a3f8a04bd06d1f8224dc7ca4093800a033a03bc035033a01ac0ac8005220e054c0a090ab1f4e) (ReplayFast.packedGroup 6 0x3160028035018a44f435786b12296454c38d87570b3232dc98980a3030a38f2062c035000e001447380668023045c00840bd855e42c203bc035000e001403b85b30b6a12f404d913d006e454c8938757017a1abc05340bd806a00148a9914b088a1c6c64880a3179a38f2053c0a721c1026e01a80bc80ef001c2d68005006a001c2d98077018a00d400380050b6a16cc25e80770d6612a425d91d50ec6061400686251d7a2eac03e801915b6132406f863d21c244f401b91531f5a08841184077806a001c00280770135031675e8035000a029c0518e288137019c75e4077a3aa20ac75e8fad227a453c8a2822320f1019e0518e3c806b1a4401a405183a20144558852312ad0146098851512d500d601b869500ee019c04d800700a2054c07080c5008600d2062c0ab1bc9019e34a80cd0a8e01440038699018a054c03b869d02521e2427180670516418486e85c91945026e028935d00ee031404d403581c202ac70b8e39023e085c01a40cd80ee014434c80cd018a041434a8789057a04a40838243128a17440848b8c820f001c0a98141008a41c47d291052272447c0878fd8808b011409381bf0d6d041602880f182b6001a062c0c500a103860558e0c819b01dc02880070d32054c062815b09c61e2434e905b05320a2c0338bd4818b0564003409b8d3a0a6203bc051000e03140558077000e01440a9815b09c6334c0a086990f12472c12c80cd0b5a1a54070875f01e2026c70b90b3215a091c09c40f19f8a3f8c7c58599001d038688787570b32327426b8f9e819b01dc0038051018a054c0ad84e319a61a643c491cb04b203343af80e101361a5470b90ad1f3242cc123871b09ae3292070c051000e054c34c8cd30282031403b80cd1f8a3e2c7ed8fe30b26003a066c489220e443c1828757118223c472d909a80ef001c02880c50156014400380e1011612b42498cd3028203340ad86990f1244140848695227201dc1238e3481c3001c0ad81411fb103160a9815b09c6022c256849319a6050406686990f124d2487190cb0516019c0628c4501c216647cd80f31f8d03867fc8fca819b399406680de80ef42a489f836900ed03160a9815b09c61a64669878902824d24871828b00ce03142cc8c9d0b5a06e41588b42818b4d247138695048e06b4652409f89ae08043d6409d89ae0bca04dc09f055d022695487ac81030da44a5406184e60902028c08101e2020434e86790d3a001c02886990102022403092df020a070c04d880d11e22fac3ab8dcf014e423a04dc4a10836001c0428965178604fc053848d21c6423c7e386410a6a4b34621406180de1a5434c85ad095a475402f844f0ec6138c0e78061013a2f34279919705224d0c14d81d481130204246869d000e070c0448891100e2df40ab8bc281130204003869d11ce014434c80e1095a14e419b8689020a016425081c300561a0c79c844300de16b45818e1d0d2a10c4275823b031602244fb92cb0a1227bc3308a0081130a6c14e8247023a0312028c69501021a7433c869d011202040288105088a2d2a028c69d0112020408392df00a20c5c0038105043a04fc5864051820e4b7c18b848d020a27ec44888bb0d32026c028832a820f001c0ab8317000e04140a28bc317e62c32082c0a721a9026e89481951f5d022604080890d3a19e434e835b01361a7400391d50ec613ac96f80a721b6163400390db1f363e3c0ec899d02863f1a04dc007088612b479c40898102022404d85ef01e31a741ad409b8d3a026c1ad40e3868603468d593468137001c8ea844f0d3a2d2c34c8bcd014e138c8718067175d022634e8081014e001c47382d88103020404d869501a2001c34e808101123a6c7248ebb1d723ad42d686991d7e16643ab871b01e2091c07184b9190903c675c8ebb1d0e4d3c0948217170246fc65640e3848e2b5465b81070f121e0c37e815526a2326a068c6950d3a3a6c04080891d220a940038eb903861a6475f833701c21c6c34489dd14561f9414d40898112026e34a834081133ac475b800713f6225445380891d6a087473486951d6e3ac475c813f26a204cc07140899d6e3ac407180070b2605140688e688103001c044809b01021a5422185ad1d6a0c9c75c91d50d32138c9a88ebf179a4a12040c0890d3a392475a8e9b01021a642cc8ebe81373aec0448c871d6a1a7474d8e491d6e14c42c684a5000e47543b18e6109d63a4453d800f118e3aac2b7814303f1020600391d5089e138c9a8808118ea026c1648b3f03763132044c69d0112001a075c0c309ae0c22070c48f0a72038419b40e984f208ca062cdf7004e0ce2040c8e7089e06142718080813b16b423a819881031a14601403584e6071c905873725b5001e0038035000a40e2003c691006a031480b80f1006a40dc0629017201a0204320809d206212240748007205a106c250869920761664985925f040a23bc29a88bf1f7609ec0a3813c818b00d4806809d206203a409a934909c63e4409e80eb206e400413384890c0247c40948bd1051203148134007892604142278006827b135c7c841398b32392a04ec005006a40e409c8161006a04f409c809d006a37fc2d3808b01ce14e4259849709be05940b9c69901c2016c2bf8be9098e21da09ec69d03e9027604e803501d71a5481a409d81d6027401a81f481d7)) (q (ReplayFast.packedGroup 6 0x1dc00b80072692026204dc0a3026101de042801700ee05940e68059000e01140028003029e07ac0988fed2206079c85d408580ee056c00b4077808a000c8954059802e026c06680c5010a0734022800503d601dc998805880ef0214003809b000601140e6800503d601dc062c09b010a0734022800503d6026c00b80a98006001c0ad90468137026c0668017008a00140018e412662001c8749163015a01a204dc0a9008a000c04d800722c5026e022800500d102160428017238e026a05ec045000a02ae02680688137005c9a480030136056c87780ad2089026e022809a813301140028003210207ac8424085808a0014001908103d6001c842407f86c602142bf40778152391a022c045023901660568003000e43c2022c045033a005c2a38059025601dc09a807f0d6a05aa03fc04500060d1a03bc05900fe011400b8003015a418c03b815f2206031c8484077800601fc02280ad20c6005c1a8805902ee14d4095819d0a8e044487784890189016603f8045002e151c0018077015602f48318fc906a24cb40a3935d006a440c7ce8259212243940e3805903d2067c04c40bd8d5202ae03b80ab019a01fc001906f017a000c86b40c58582424205ec017000605348818003008a005c09a86b11f4609f43af848905f244d49208e548157000c7eb40a3815a43c2042c5430e86037a03fc003008a005c9a4834a80ef02b4022c077008a000c350913080ef01dc001912e808b047400b812702b2049c03f80bd014602ac253848900ee005c2a38003010a38b488b935d008a1aac12c911101c22142051c07f002e049c03b80030a6a14c40558493014502f603f8017024e01dc2498003015602f429a85310147050405140bda65e23a405580170912000c0428bc91c66011488e40a39fd637cc7f484530ad501fe03b8003225e1abc86b4077800602f403b902f00b2128400b8003010a0474051844320a644b40ac807f2205028e00b80590912000c48f88910b1203143af80a32205031631f860120be197412c91cb096901de05e8003024e447400b8003008a043c0628076821f005c022864d0a8e000c0ac91030d621e24719864d0c02005c9a48129000612d43af906f04fa08645ee82e1171902f608e8003017a44c400b8003238e1aa485390d70bd2129c001864520dd02f6066810f0179032e0658034821f005c001902f223a01140558e32817b000c08f40a382b2005a03fc5e90a62122431f875f1792079445c889111ea154493384348027063c009401780063acc002c0050145004e0a48012800b000c0878005000602f2002c1330c860ab400b8005094e000c03f811723aa44bc88e80590bd2094c48e906f08862f8a099c003214d005e00b80031f45029600180a48263000c0039046814b001c7da40a38006028c7194017814a005c093c003205d0496247855e802f028c00b411f8d52435a00bc01700061aa49b04017800e005c0019132802f000c8988017000638cc002863f00061ac489a90a704da08c489588e70d5e4474577912e802f000c2218077000a1ac408e80cd226a086c881811f0b821abc25a822f0506005a08fc00316f2033208ec003021f001c899410b8b360ada084c537042103460688224820f1e5c8cd8226810f021c29a823681c3193455e810b22c9019e0018067000602b4116406786a2406a003c00700ce03840a980031d65038634e800301c10416348803681fb07fc232906681e323442d140ed85aa0aba070d0d7015a40ba033c69100cd0336001913080cf019c001869d018b02ac86b40bd814a40ba033c00322621a74001936100ce1a7405e800306624474759902f225612840ac814122063f5c15790a6817b000c1a540a78c8209b4118409b80064582013c5f1004d01de0018e3280cf001c033401d891e0072033c0031c66000c7598035808a137a003c69d000b4d84001c003006a001403380bc8007019c01a8005014e000c00381530135000e01a800500ee38f401a800500ce029c01a80051f5a001c0018035000a031404d8141265a0bbc89380ed20f103160228ebc80ef019c0668003238e026a033c6a9000700d4003800500ce453c0a98fad00ee38f4062913d024a02f424481531f5a38f4081934902b241e4886875f05f2000c40f88bd0aa614d40a08fe0818b03c403340bd8156438203bc035000a001c0ad8045028244f40ac91271fc2443425080bc80cf026c03b8005006a019a03bc09b006a00140538005006a03848938007018a01dc08280fd02aa3182082c4450d5e452a07ec005006a03147d68125227a026c27180e1224e453c2468077000e06548a285ad0d621abc8a989b7250a452a070c0c5000a00d404d8007019a47547d68125229e123489e882b0d6241e40fe9152818b026c01a800500ce026c01a8005014e001c4738005006a449c2d9807702ae1abc0629145095614e4358833701fa371c0ae832f17d213e2062c035000a452c2228fad000e2fcc0a28fe080ef01dc04d8037006a001406280a7006a001435886af22a6452c38d80e1227a1d5c2cc8cb726264c340cb8cb3195e181c5c340e1800a00d4893800701c2055c7d640e1806a0014003848f028a3f848a5844522a61c6c5f99145095614e443b815d0cc2443411a87590c7a2bf406f40c5806e00d400280c5014d033601a8005014d) (ReplayFast.packedGroup 6 0x3860a286a9033e0384119419f84d205143548673056a0444102819586d204cc0a6c48f095614e40db91c907b60052099c5390b5212ac5818133176e2ed43e081ed177104ce24784ab0a7209c2088c15d0b521aa42478539011a044409982690302065410082a707da05344ee8a15245a0704517824f070628320cac2690d520da40a689e514b20654528866d035106563e0922d14cd06064b7886b2391053615383ed142247ec50a4133a19606b415386a104c6067c38d8a2a82230234119910f01c3438c07081570439032e00580ca821f2fa413740f38b3203ca07ac4a903e503be05981ce81c30da401f82a7067e09741aa40d784f2201c4d240cb8162073a063c369048502ae0c58241255d0266473818680d3073409a8016807b00f4348818a807b1aa401e404b8116073a01ec03d26ba061c01e80690096463a034c673056a471c00b803d26ba073433881f503d2063c12d821502062d2411f8b18807b0a54149803d02a601a40f890cb030608440a0815b21b208041b4824d219901a601e819d011e01a401e819d05260a540558141013102ae352803d052a054c0fa879710ae06640e6818d10fa03ba04cc1e503ce076c11481fe807b00f400b80990ce6032c14980cd030204e41a986a101c1026600b803d0132001c33980cb05260a5435086a50cda104c07a80ab018e1d6c06b40c7818e04aa06bc2b50ce22ffa055c0ab03c9031e063810f06a604ca055c1f9033e0d4c0d140998d42010e2a3808f015500f6149803d019a07740f8403d852a00f40cb90cb016a07aa01ec017007a085c10a86a1022100f601e82a7030202d4093403d84b200f40ec812707d60b4a01ec03d016a06043cb88551086094c17c821902c2051c0ca80d71f75002e021800b002e04d40e681ef00860134244824b029a081404c818e84970664021804d03de09f417c86b1031a49045a241ef83de07a49a4801683df010c005c0b50016061a021c0670282010a04ec6ab0319010e04e8017269207a40338153039a01341028067008607ba0ebc6b103ad07be0ac8198813b02740338153039902760f7824b03d20664102804d0087010c244875f013a063a125c15900cd07be6698199009a4cbc47481f504960812026c04d0016023c03480d9830e02de05a8016809b001c04780690d5e0132007c045040a232402c400b8c7e07bc00380b7001612249ae818f039a003c0cc828f029a05640f482050132019a007c4d709124d7412c875f0cbe23bc45f82510aa6166c29a806702820812005c0b70ce6032c9ae864d001e110c2298241050a011400b800b01fd02de0f780070ce6032c0af8147026a021e0228199040a005c20d849f010d003e0f7935d04b2124c00784ab20a612fc2d58067031e001c0e6818d09ae0362007c1ef000e122433980cb0c7e003c0c7804500b20734033926f028222e45948204801f07bc0038493016e07a48c0818f0b3607340fa800f033102de244818f039a166c04c80b7040a05340cc41ef8ce6032c047854702c2053c034804d08a62dcc0c7804500b20734102849f03dd05f60be86b102d5077605a81dc83b703340a981da84d7073c05581d08017002c0fa4267996e12f4648426589ea13ec36183230e59098e33089b710ed095e13c826d0305095614b819884a7098c1cb40d981b22d12126d1e11261090e32083110a6a1daa001c00306b1090600190c48477000c87e42378006346211ac0031df108ce0018efe8463000c7bc422d80063d12115c0031e29088e0018dd68443000c79f421f8006345a10ec0031ddd086e0018eea8433000c771421180063b9a103c0031ea108160018ef68407000c77e420180063bd20ffc0031de507f60018efa83f7000c7a141f980063cb20fac0031e5d07c60018f1a83d7000c6ec41e980063c7a0f3c0031e3107960018f1c83bb000c6e941db80063b920ecc0031ba1075e0018f1683ab000c78241d380063c320e8c0031eed073e0018e58839b000c77441c780063bb20e1c0031e8d06ee0018f888373000c7b841ad80063d320d1c0031e95067e0018f4e8333000c7a4419780063c1a0cac0031e1d063e0018f56831b000c7b1418b80063d820c3c0031bb5060e0018f2a8303000c781417f80063daa0bec0031e8105ee0018f1082ef000c7be416b80063dfa0a4c0031e7904f60018f648273000c785413380063d9a098c0031f0904ae0018f36824f000c6ea411f80063cc208ec0031ed904460018dde821f000c7c140ff80063d72070c0031e2503360018f00818f000c79440c580063dba05ec0031f0d02b60018de08153000c79240a580063dca051c0031a25026e07f8bc48133166c080804309ae087a03fc2d1100a223c40688fd11e200fc140848d088a020c31f8469093e17a49518bc9255e2cd4217843f0cee1cd426185c30b8e0f44440407780062f247aa406780063c2202cc0031eb501160018f54802f000c79d400780063d62002c07f01bd000e02280032256001c022800500d202b40228005000e01a40ce8017017a125c03b800300b243ac25585a700ce021622984be80b301140028007002e4d240f54007802e01640038003010a43c409a816526921ac405286af220602648b6916902b6172443f9046810b005c05680a880ef0214003800300ee026c03b8045000a000c1a5806880ef))) (q (q (ReplayFast.packedGroup 6 0x2c400b818b030e014c44b88fd08d20a8c22486190fea22442c485e9015e02c400e86b1011e2ad40c6408f82fe02a40be871b2546186c10980a4809b02c4057817b03aa08ac09c8ab503ad007601c818b030e001400e80bd0c0200f402680430461007605380050072062c00e81fb209e09aa00ec0050316061c350808f0016073c00e818703161a84065808f800a02440c340398072023a05ec1cf015e019a047c187011e073c05780b580b202b60028066815302a400280cc814b441c00281968073062c04f808f039e061c2988039031e163406881990c7e128c057806702aa0292053c6af01fd02960c7858d0916020c2a384e3039a135c08192f1154e06fc4ac409f830e023c0e79259013d028605881fa813f02c400b409198a608b2047c0870315022625e8b2c810f002c01e8036810302d40c3406d82c2073a032c0af030d0056191832f0666005407b400989160022011c6a9000a00f484581ce8043074c0598220803b02bc0ea4005803a008424885ad095600140c78023030e1a8407a86a50d2212fc07f8045031a062c2f485990e36018465882491ffa2e1416381a080c303fc1ce8247262607a410b8b828047008401e81cf0162007600e80168043007400b8021006e063c0a081cf04f204fc00281cd12ca135c0a18254804308140108153039e02c40c7802102a6073c01b8279000a00742a3818723aa008c03280ff00c207a40aa8199010e1d7c0c58699031a091c3c485990e36099a030c005091601041b082270316203434c88f100c20632032c153039e001434a86ab0022062c0c6836703d1008e01091d5008a00140a981cf0916111407f86950022062c0f4810703e9008601b80210045014634a818a8043001405881cf02b200840cc4023839a0014244854709c6008c0c784d7030e03fc3558453031a414c07481ce8047063c00284890a6a135c0118553118223c472d81f48047001426b8601003a1d5c0fa8261030e063434c82b5031619c400582f1173a011409b829a804309dc06381f4803b00740c385ad0d3a1ac435480050a8e00840e781530d6a138c3c4818b001606340628b671f9a442a010c0210d3a1ac425585ad01ea03e425f84430d5e1aa4002848b01fe00dc0c58045040a002624f800880431aa40028037004600843ab80338d620632011c493039e00740c3813f02aa08140cc802303d201040194023822e08bc25c807c8043001435486af003a124c0e78187006e063c0118547039a138c01f802102e207d40cc80a71512063434c818a8043135c0f48129048209fc651806d17a20eec0cc401d80421aa40028051039e1ac40a9869d0282081400e800b017a0314885821b0eb603ca00ec547026206e410381c7091208ec00e40518d5200e40028021033200dc544818b0066081409f879f039a063405381f480671aa401b8225100a20bc4068859000a00ae07681f4804305640e78005028608143548037031e00e40fa815513ae02240e6401d8a6a027a002c007003a001401086b1002d00860c78021006e02c40c380330056001c0ae88e702ae087c0518199039a062c03f80448067001435580fe80571a6400240218d4a00160038005003b056c0e740058142001400e802100ca0574740402196e60014019808f05c20084028802b003205740da8091053e472420881f680a300ac00c887702ba055c04881e32445008617182e10b521a743578263000a023400c802102ba01d40e2818102ae014448882330256029488780ad043a040c04040518aba1db402891bb014901962d4869d0d5e098c0328a01128227dc29180a50f861edc90389e905d22822032c15d012206f40c089e113d227941bd8198803b00140508033011e16a412b815d03020a744fb89e500ca27a40d58a050aba27bc00e81b5012247244f0921d06f6277416490ca803b27a44fb819d0ac207144a085170b42234c45984f113e615f400e8a0880cb057400c8021036e06f463391c912820d748e189dd00ea26b403282c70445016e8f381f0803b1eec0784005891e001402d869504c600cc00e80e1095614e406f869d0c7a0284047868102ba3a0414e814d087e1d3c26d818c80b7033c255848f0a72037c00285a900660574087868100b5033e255848f0a7200142d480ce800b16a42478033095614e400280df01ca192c36091e501cd039624784ab0d7e0394073c87702ae1e32070c039030d028601b80338066057405081f90b521aa40c1827502560fb407089e90d4248b4131891081c300640108183036e06f48e491c300ea02c4093403382ba02840fc84ab0b5200cc29c848f01be039c0868363029a12ac247853901be2c0c0f681e10cca06c2050c15d0066051425586a9091e0284070811101ce04340dd81c3040e05b410187a706d20f6c0994111814205740888691040d0446354815d0066051405080e10d2209a40dd81c304060fb41b48a5113ca0f6c16f8b5724610386050815d0066051435491c901c21a4410381bb0386080c1f68369036e2942070c0a102ba00cc0a286a901ce06ec0e1820702da06541014033891e12ac01981af07be4722050c15d09561aa42478673056a0444086819f01c200cc05081892391067e255848f0a72044406f815d0b521aa458190cb221e097c1538665173e07b43508ba704c605343de87c117f9) (ReplayFast.packedGroup 6 0x2284015856d0f221a940c6402b89d613bc3b180448037063c02c81cd020a006c0e7848924de230445c8859116a20bc01580670d3a1a6434a8017031a05a407f402b82b206640a0802b0409006e2449279007e006a018c82b03d1002e0c5801700ce00dc00580ee802b00f402981ce801b00c4006801500b2073401a80670d3a062c01b800b039e018c01b869d0316002c0e7848d0146087c0c3818f01321abc02280ff08da01fc59a82a3033222440b8858903d209fc05540358d5200c601a80370d4200d401b800d00ce005c00a805901fe00c4473818f0d2201140c58b35112e23f411e81f4806300d40188036806b0734006801500b200d40e78067002e00ec0c5804301fe014c01f88e7031e011459a80d71121010e0c584a3002e00fc355818d01ae1e4447a867108bd00ee0068015039a00d40e780670d2a123400b8279007e016407f8699031e06342c9871b02ba02540cc880d07da1d64146403582b6019a018c03d039e1a44029402781660522006c00d006e1aa401e9087039d003600680ff0d5e005c077801980160142006c00d039e073400a8059033a063c2ca81010032061c090803b029e01640ce8205032605e405d92d3161e20cc41781650ab6207c41e8199162603241c481b2803306740a7813b040a0bdc022400d8c9a0734051821f002a016400c818b0efe07a40c7804d001a011417b807f040a05440cc401b93ae07d200ac0ad0036005400cc69d210d005600e801901fe02b400d81cd0316028c10f806f003a169c29c84ab000a123c0c7810116e6113c02280b3002e1ac4354803704c606343bf807f0b3e1c6c0f4819915aa2ce415d80150245006e2d384ab091e073c00d801d010a010c0c5401b839e00f4056869d01b2022c01a81650b4e14e4255848f02e500662298b72801f003c03340098032011c104820b00ba01d4004804b01a5002600c805d0412046403380471756011410581a7065a01d467e8335065246c42218205004e03fc19982f700b212ac00d86990b561a940c585f7006e1b5400484f92682001a00dc02700320cd41968329041246c40238bab00ba046403380ff0416069c102804505ee016403a8cfd0666422c34e85f70daa1b3c27c87a7097a160a00cc209003601f4018848f003600640398027009212f42278333113e10dc27d86d5062a19fc2fb4049889e0152018c01b00e6009c1048321066601f42278031000a13ec02491ee8063001c104801b00fa073400d80730061015619080498e5e1cb4360812e8063135c033859b0202022200dc073004e082402e8321066647640028055003601e4024803100b62b6c27d86c30daa03d42f0872d0922001c12081cd09ae03ac63b851f1941016e3b1805b0d321cbc0e68c7309ae001a02dc5f7000e1b043968c7309ae0732018c05d041201e40248fd1039e11d40028073004e0c8419988e7024a13ec048815d243e059c04d401b803201c401880b9089e476400280fb004e0ccc00d808f00b6073c0a0808c811f0514046c69924b9006e00c80710062113c02a91d900e6009c199801b028a14ec06081250daa057461b8be880370c84013872f003201c401880b923b20014199844f09f603ec039820900ba0cd402d81cf007a05640a0878901aa030436186d10daa13348fe85f700361a74290405b800e073402c848b09ae00fc961926e80ab06fc8ec40198412017400c8079097a082402d808f23b200141998019175613ec046832d0336022c013820b064205bc0de80550e5e029202ac01917561a64352823900aa248c12040a5a60e26548dd816a811f0064047405b80320824196832106520cd402d85b323b246d202dc481003201cc0138209041a082c1908125011e47640de895d0122179405480a50d52199c33681f703be016a052c01923fa0292054c0190df61dec052c05503ee0902048c6f30e59023e196832106520cd48da407384120174039804701b601d2039c02700e60294227832104120cb4194833523b2023c8da85f70032138c256848f0cfe0242052c44f0412083402e832d0232138c047848f02b617dc0e784ad0d3a1a4433f80a500ea04b42ae8557037a057406f8b7701ba0a744e681df14b9029600c80918aae037a039c02700ba01cc44684e31e7212b404788e70bed023e36a86c109c901ce0398209065a0ca419a91b123b101ce104807c804f1abc039805d0412114c7e8820b041a009c04786ab111a1e6c35081cf031600dc455818d048a0732039c0910412001c02e84531fa217cc350862100e61abc0e7845300ba0ccc00285b309f61e6c0ae93030542026a048c20b041a0824013800708a617cc196833319a21aac310808f000a16cc983818b000a063402c85930f2232a4644850d1971023e2298073865a0ca419a8333034a01ca035c263236619841328b7b136e4c748df9313011e316c03587c10f763312047c4bd00fa014a035cc5b19661ed465a406380c6014e0c380b1002e1aa4026c1870162007401c818b009a12a40298007002e123c30080af006e1ac40338059031e06342d987910b261c6c0ae8175033226dc98e87591975014e05880af000e014c8ef80fe80a701ac0ea404d830e02bc00e8039031601340338045000e00dc0588017091a020c31f86af02ee0474084814503f901360228187031600740268037030e)) (q (ReplayFast.packedGroup 5 0x4002800d23aa00e435081d0801b000c006400f80060114000803d039e003447386a10d5202840c3400d80021aa43508001007a4132001c00303161a440004003808a12a400680030ce61804000803d039e1934002809f0046011c04986a90ec6017c0c2844f012e00a400780090041003e0028047000200f42fc86d51fee2b6c27b807b032237f2006c00500164754022400b8ce600540004003800a055c3398601000200f40e7800500a60c3c3548027027100060c780010006029c00b4001800200140368001057a00140ab908a80030004003400380060004003806702ae0012001c6010002001400584450006001c0228011002e000c2228045033a04ec077400b801600040028007006e003400781630331003e00280c300d2073c00b82810b4e067430086b104c606343ac859f0e360fbc1338bd7022a31a2006c00b000a030c03481cf0002001c00b819d0c020034007806500231a74187400d8002001c0a58004801703bc000800502c2001a000c0370002073c0028147001600340a980670332081408581f4801b00040e780c5000a054c0e9813504420204002800b26ba06b40a38259046a031c08f4001831e0034000869d007100060008037002219040fa4011833a02d400291d5008a1634298848b0106164445c93470021000601b801900ce019400680370916020c415804503ea106c320801b0d5e004c02c8531093a00b400082aa802701bc00281f5045e166c11b801f1226044c08d80250392072c19c801305060ff454b82e70d960c2a009c4ab01fe166c2a3800503321d7c15b801d040a06342d58012804b001402780bf0bb2081415b8198803f03fc1178547000a00942ec81990ebe00cc00ec7af0e36091c3c48266803720ac0228445014d006603381e90082122c13f8095101a23c400680190d3a062c5a2809c8033122c0f4804104fe025440688f1101622fc12080ab01fa1a640c6400da10e00dc006818f000a019c05a81e90a621634071801182aa0662006d08700ce063c0068155000900368438037000a37b48ea8011001a03fc29a80b5033201142c680d1005e1114107400d800a04fc102400b82be0016002800d000d001600d800b003a1a740c38005016e019a005c01b0046006434c801b0d6200140054019831e00dc0e684d70032006c2b080b5031a03fc2cd810118ae007c38d88bd088a228c02280570a5100660158019039e02cc3578016805702b400d4019807a006401b401b801a001c0c78059039a14c400d818b0072021c0e7808309163e3c93788b9005600dc13c827f00ee00c400b402b80b216342518531010e073c245926f1172) (q (ReplayFast.packedGroup 2 0x62c0c78017031a17a422280b100d61c6c0c38005191e12f4004859f0b2602d2003c0ff0006000434886a50316001c0c7800b031a17a4222871b0b32001400484bd179a323a004c0010d22063c00286a9002e1a946418061196100160018427001217f2001c0010d22000c002813d0d420002002c00f0006) (ReplayFast.packedGroup 0 0x435080010d4a1aa434880070006109c01e81cf01fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33281 : (runProg 6 (evenMask 217) (s33281,get4 s33281 0) p33281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h71 h78 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7401 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4358,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,Z5541,Z1636,Z1636⟩,⟨Z2647,(R Z6786 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3613,(R Z7546 u108 108),Z194⟩,⟨Z1115,Z4532,Z1115,Z1115⟩,⟨(R u101 Z1902 101),Z5765,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2834 120),Z6943,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z578,Z3830,(R (R Z7688 u34 34) u98 98),Z578⟩,⟨Z1344,Z4724,Z1344,Z1344⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨(R u121 Z2980 121),(R Z7068 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4200,Z739,Z739⟩,⟨Z1505,Z5397,Z1505,Z1505⟩,⟨Z2430,Z6482,Z2430,Z2430⟩,⟨Z3204,(R Z7167 u71 71),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3417,Z7430,(R u65 Z24 65)⟩,⟨Z1012,Z4396,Z1012,Z1012⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5572,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2678 120),Z6818,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z326,Z3666,(R Z7585 u85 85),Z326⟩,⟨Z1147,Z4584,Z1147,Z1147⟩,⟨(R u37 Z1971 37),Z5804,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6976,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z613 u108 108),Z3875,(R (R Z7736 u34 34) u98 98),(R Z613 u108 108)⟩,⟨(R u91 Z1380 91),Z4988,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2241,(R Z6158 u71 71),Z2241,Z2241⟩,⟨Z3075,(R (R Z7088 u71 71) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z783,Z4242,Z783,Z783⟩,⟨Z1533,Z5425,Z1533,Z1533⟩,⟨(R Z2457 u40 40),(R (R Z6568 u34 34) u98 98),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3247,(R (R Z7248 u34 34) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7468 u108 108),(R u1 Z41 1)⟩,⟨Z1037,Z4440,Z1037,Z1037⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨(R u37 Z2710 37),(R Z6863 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z455,Z3747,(R Z7620 u85 85),Z455⟩,⟨Z1203,Z4626,Z1203,Z1203⟩,⟨(R u57 Z2067 57),Z5861,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R Z7002 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4062,(R (R Z7759 u34 34) u98 98),(R u78 Z699 78)⟩,⟨(R u27 Z1397 27),Z5278,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R Z6312 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),(R Z7113 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u78 Z819 78),Z4276,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u27 Z1554 27),Z5463,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z6710,Z2541,Z2541⟩,⟨Z3280,(R (R Z7310 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R (R Z7502 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1099,Z4496,Z1099,Z1099⟩,⟨(R u37 Z1882 37),Z5727,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2779 u56 56),(R (R Z6907 u34 34) u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z509,Z3784,(R (R Z7650 u34 34) u98 98),Z509⟩,⟨(R u120 Z1240 120),Z4670,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6026,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z7031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z715 78),Z4094,(R Z7820 u108 108),(R u78 Z715 78)⟩,⟨(R u91 Z1429 91),Z5346,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z6390,Z2382,Z2382⟩,⟨Z3180,(R (R (R Z7135 u34 34) u71 71) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z908,Z4318,Z908,Z908⟩,⟨(R u91 Z1592 91),Z5506,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),(R Z6747 u71 71),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u120 Z3304 120),(R (R Z7360 u34 34) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7411 u85 85),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z4366,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z5546,Z1644,Z1644⟩,⟨Z2655,Z6794,Z2655,Z2655⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3617,Z7556,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1135,Z4546,Z1135,Z1135⟩,⟨(R u37 Z1913 37),Z5773,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2841 120),(R Z6952 u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z588,Z3841,(R (R Z7693 u34 34) u98 98),Z588⟩,⟨Z1354,Z4730,Z1354,Z1354⟩,⟨Z2229,(R Z6114 u71 71),Z2229,Z2229⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7072 u34 34) u71 71) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z754,Z4208,Z754,Z754⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨Z2434,(R (R Z6495 u34 34) u98 98),Z2434,Z2434⟩,⟨Z3208,(R Z7172 u71 71),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z7435,(R u65 Z28 65)⟩,⟨Z1018,Z4404,Z1018,Z1018⟩,⟨Z1771,Z5578,Z1771,Z1771⟩,⟨(R u120 Z2684 120),Z6827,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u8 Z358 8),Z3707,(R (R (R Z7591 u34 34) u85 85) u98 98),(R u8 Z358 8)⟩,⟨Z1158,Z4596,Z1158,Z1158⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5822,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6980,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3882,(R (R Z7740 u34 34) u98 98),(R Z617 u108 108)⟩,⟨(R u91 Z1384 91),Z5018,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2246,(R Z6182 u85 85),Z2246,Z2246⟩,⟨Z3100,(R Z7094 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z787,Z4250,Z787,Z787⟩,⟨Z1537,Z5431,Z1537,Z1537⟩,⟨Z2465,Z6590,Z2465,Z2465⟩,⟨Z3260,(R (R Z7253 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3508,(R Z7473 u108 108),(R u65 Z64 65)⟩,⟨Z1041,Z4452,Z1041,Z1041⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨(R u101 Z2740 101),(R Z6868 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z480 u14 14),Z3753,(R Z7632 u85 85),(R Z480 u14 14)⟩,⟨(R u8 Z1209 8),Z4644,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2102 121),(R Z5958 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2936 121),(R Z7017 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4072,(R (R Z7763 u34 34) u98 98),(R u78 Z703 78)⟩,⟨(R u27 Z1401 27),Z5313,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z6332,Z2341,Z2341⟩,⟨(R u121 Z3149 121),(R (R (R Z7118 u34 34) u71 71) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4286,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5467,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2554,Z6719,Z2554,Z2554⟩,⟨Z3291,(R Z7336 u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3569,(R (R Z7512 u34 34) u98 98),(R u8 Z160 8)⟩,⟨Z1103,Z4508,Z1103,Z1103⟩,⟨(R u101 Z1889 101),Z5735,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2792 120),(R (R Z6922 u34 34) u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3810,(R Z7667 u108 108),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4682,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6042,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7043 u34 34) u71 71) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z719 78),Z4104,(R Z7828 u108 108),(R u78 Z719 78)⟩,⟨Z1455,Z5367,Z1455,Z1455⟩,⟨Z2401,(R Z6404 u85 85),Z2401,Z2401⟩,⟨Z3188,(R (R Z7152 u71 71) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z921,Z4326,Z921,Z921⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨Z2600,Z6760,Z2600,Z2600⟩,⟨(R u120 Z3308 120),(R Z7378 u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R (R Z7416 u85 85) u108 108),(R u1 Z16 1)⟩,⟨Z985,Z4374,Z985,Z985⟩,⟨Z1654,Z5552,Z1654,Z1654⟩,⟨Z2662,Z6800,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z259 8),Z3644,(R (R Z7571 u85 85) u108 108),(R u8 Z259 8)⟩,⟨Z1139,Z4556,Z1139,Z1139⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5786,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z592,Z3860,(R Z7698 u108 108),Z592⟩,⟨Z1358,Z4931,Z1358,Z1358⟩,⟨Z2233,(R Z6126 u71 71),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7077 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4216,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1524 u14 14),Z5409,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2439,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2439,Z2439⟩,⟨Z3219,(R (R Z7192 u34 34) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,(R (R Z7447 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z1028,Z4415,Z1028,Z1028⟩,⟨Z1787,Z5596,Z1787,Z1787⟩,⟨Z2688,(R (R Z6839 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u8 Z365 8),Z3716,(R (R (R Z7595 u34 34) u85 85) u98 98),(R u8 Z365 8)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4610,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1996 101),Z5844,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z6992 u34 34) u98 98),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z639 u14 14),Z3891,(R (R (R Z7751 u34 34) u98 98) u108 108),(R Z639 u14 14)⟩,⟨(R u91 Z1389 91),Z5026,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6258,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3105,(R (R (R Z7100 u71 71) u85 85) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z797 8),Z4258,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1541,Z5440,Z1541,Z1541⟩,⟨(R u104 Z2475 104),(R Z6646 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3265,Z7259,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7487,(R u1 Z89 1)⟩,⟨Z1063,Z4470,Z1063,Z1063⟩,⟨Z1854,Z5710,Z1854,Z1854⟩,⟨Z2770,Z6879,Z2770,Z2770⟩⟩,⟨⟨(R Z485 u14 14),Z3758,Z7640,(R Z485 u14 14)⟩,⟨(R u8 Z1218 8),Z4652,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2117,Z5984,Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R Z7021 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z707 78),Z4080,(R (R Z7767 u34 34) u98 98),(R u78 Z707 78)⟩,⟨(R u91 Z1421 91),Z5329,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u14 14),(R Z6350 u85 85),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨Z3160,(R Z7126 u71 71),Z3160,Z3160⟩⟩,⟨⟨Z894,Z4296,Z894,Z894⟩,⟨(R u27 Z1571 27),Z5475,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u34 34),(R Z6733 u71 71),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R u120 Z3295 120),Z7341,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z182,Z3579,(R (R Z7525 u34 34) u98 98),Z182⟩,⟨Z1107,Z4516,Z1107,Z1107⟩,⟨(R u101 Z1893 101),Z5750,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2804,Z6934,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z548 91),Z3816,(R Z7671 u108 108),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4688,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2193,(R Z6050 u85 85),Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R Z7053 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z723 78),Z4116,Z7840,(R u78 Z723 78)⟩,⟨(R Z1495 u85 85),Z5377,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,(R Z6438 u85 85),Z2406,Z2406⟩,⟨Z3195,(R (R Z7156 u71 71) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z930,Z4336,Z930,Z930⟩,⟨Z1626,Z5523,Z1626,Z1626⟩,⟨Z2627,(R (R Z6769 u34 34) u98 98),Z2627,Z2627⟩,⟨Z3321,Z7384,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7425,(R u65 Z20 65)⟩,⟨Z1005,Z4387,Z1005,Z1005⟩,⟨Z1659,Z5558,Z1659,Z1659⟩,⟨(R Z2670 u56 56),(R (R Z6811 u85 85) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u8 Z305 8),Z3651,(R Z7575 u85 85),(R u8 Z305 8)⟩,⟨(R Z1143 u85 85),Z4568,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1941 101),Z5797,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6971,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z603,Z3864,Z7719,Z603⟩,⟨(R u27 Z1372 27),Z4952,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2237,(R (R (R Z6132 u34 34) u71 71) u98 98),Z2237,Z2237⟩,⟨Z3052,(R (R Z7082 u71 71) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z775 u71 71),Z4226,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1528,Z5419,Z1528,Z1528⟩,⟨Z2447,(R (R Z6558 u34 34) u98 98),Z2447,Z2447⟩,⟨Z3236,(R (R (R Z7217 u34 34) u85 85) u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3449,(R (R Z7451 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1032,Z4424,Z1032,Z1032⟩,⟨Z1811,Z5636,Z1811,Z1811⟩,⟨Z2693,(R (R Z6844 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z406,Z3742,(R (R Z7615 u85 85) u108 108),Z406⟩,⟨(R Z1199 u71 71),Z4618,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5851,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 Z2926 57),(R (R Z6997 u34 34) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z644,Z4054,(R (R Z7755 u34 34) u98 98),Z644⟩,⟨(R u91 Z1393 91),Z5039,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z6304,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3118 57),(R Z7107 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u78 Z807 78),Z4268,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u78 Z1545 78),Z5452,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 Z2490 57),Z6698,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,Z7295,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R (R Z7494 u85 85) u108 108),(R u1 Z101 1)⟩,⟨Z1095,Z4486,Z1095,Z1095⟩,⟨(R u37 Z1876 37),Z5718,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2775 u56 56),(R (R (R Z6891 u34 34) u71 71) u98 98),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u78 Z497 78),Z3775,(R (R Z7646 u34 34) u98 98),(R u78 Z497 78)⟩,⟨Z1232,Z4664,Z1232,Z1232⟩,⟨(R Z2138 u34 34),Z6014,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u121 Z2944 121),Z7025,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z711 78),Z4087,Z7784,(R u78 Z711 78)⟩,⟨(R u91 Z1425 91),Z5335,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u78 Z2368 78),(R (R Z6364 u34 34) u98 98),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3173,(R (R (R Z7131 u34 34) u71 71) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z903,Z4308,Z903,Z903⟩,⟨(R u91 Z1585 91),Z5494,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R Z6737 u71 71),Z2585,Z2585⟩,⟨Z3300,(R (R Z7356 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3598,(R (R Z7529 u34 34) u98 98),(R Z190 u72 72)⟩,⟨Z1111,Z4524,Z1111,Z1111⟩,⟨(R u101 Z1897 101),Z5758,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2829 u56 56),(R Z6939 u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z560,Z3822,Z7676,Z560⟩,⟨Z1324,Z4704,Z1324,Z1324⟩,⟨(R Z2220 u108 108),(R (R Z6062 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7061 u71 71) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z728,Z4192,Z7852,Z728⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨Z2415,(R (R Z6454 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3200,(R Z7160 u71 71),Z3200,Z3200⟩⟩,⟨⟨Z934,Z4344,Z934,Z934⟩,⟨Z1630,Z5536,Z1630,Z1630⟩,⟨Z2642,(R Z6780 u85 85),Z2642,Z2642⟩,⟨Z3337,Z7396,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7402,(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4360,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z5542,Z1640,Z1640⟩,⟨Z2649,Z6787,Z2649,Z2649⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R Z7549 u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,Z4536,Z1132,Z1132⟩,⟨(R u101 Z1903 101),Z5769,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2837 120),Z6947,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z580,Z3833,(R (R (R Z7690 u34 34) u98 98) u108 108),Z580⟩,⟨Z1350,Z4726,Z1350,Z1350⟩,⟨Z2226,Z6086,Z2226,Z2226⟩,⟨(R u121 Z2981 121),(R (R Z7069 u71 71) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z749,Z4202,Z749,Z749⟩,⟨Z1507,Z5398,Z1507,Z1507⟩,⟨Z2431,Z6486,Z2431,Z2431⟩,⟨Z3205,(R Z7169 u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,Z7431,(R u65 Z25 65)⟩,⟨Z1013,Z4398,Z1013,Z1013⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5574,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2679 120),(R (R Z6819 u34 34) u98 98),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u8 Z354 8),Z3668,(R Z7586 u85 85),(R u8 Z354 8)⟩,⟨Z1148,Z4592,Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z5805,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2898 120),Z6977,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3879,(R (R Z7737 u34 34) u98 98),(R Z614 u108 108)⟩,⟨(R u91 Z1381 91),Z5000,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,(R Z6162 u71 71),Z2242,Z2242⟩,⟨Z3076,(R Z7089 u71 71),Z3076,Z3076⟩⟩,⟨⟨Z784,Z4244,Z784,Z784⟩,⟨(R u78 Z1534 78),Z5426,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2460 u40 40),(R Z6576 u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3257,(R (R (R Z7250 u34 34) u98 98) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R Z7469 u108 108),(R u1 Z43 1)⟩,⟨Z1038,Z4444,Z1038,Z1038⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R u37 Z2716 37),(R Z6864 u108 108),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z459,Z3749,(R Z7622 u85 85),Z459⟩,⟨(R u8 Z1204 8),Z4628,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u57 Z2076 57),Z5862,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),Z7003,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4064,(R (R Z7760 u34 34) u98 98),(R u78 Z700 78)⟩,⟨(R u27 Z1398 27),Z5283,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z6314,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),(R Z7114 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z822,Z4278,Z822,Z822⟩,⟨(R u27 Z1558 27),Z5464,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2542,Z6716,Z2542,Z2542⟩,⟨Z3283,(R Z7320 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R Z7505 u108 108),Z141⟩,⟨Z1100,Z4502,Z1100,Z1100⟩,⟨(R u37 Z1883 37),Z5729,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2781 120),Z6917,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z512,Z3789,(R (R Z7651 u34 34) u98 98),Z512⟩,⟨(R u120 Z1242 120),Z4672,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6030 u71 71),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R Z7038 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z716 78),Z4096,(R Z7821 u108 108),(R u78 Z716 78)⟩,⟨(R u91 Z1430 91),Z5357,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,Z6394,Z2388,Z2388⟩,⟨Z3181,(R (R (R Z7136 u34 34) u71 71) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z909,Z4320,Z909,Z909⟩,⟨(R u91 Z1596 91),Z5507,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),Z6752,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R u120 Z3305 120),(R (R Z7361 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R Z7412 u85 85),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z4368,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z5548,Z1646,Z1646⟩,⟨Z2656,Z6795,Z2656,Z2656⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3619,Z7565,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1136,Z4548,Z1136,Z1136⟩,⟨(R u37 Z1914 37),Z5774,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2858,Z6956,Z2858,Z2858⟩⟩,⟨⟨Z589,Z3854,(R (R Z7694 u34 34) u98 98),Z589⟩,⟨Z1355,Z4732,Z1355,Z1355⟩,⟨Z2230,(R Z6116 u71 71),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7073 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z757,Z4210,Z757,Z757⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨Z2435,Z6498,Z2435,Z2435⟩,⟨Z3209,(R (R Z7178 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z7441,(R u65 Z29 65)⟩,⟨Z1021,Z4410,Z1021,Z1021⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨(R u120 Z2685 120),(R (R Z6829 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u8 Z359 8),Z3708,(R (R (R Z7592 u34 34) u85 85) u98 98),(R u8 Z359 8)⟩,⟨Z1160,Z4598,Z1160,Z1160⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5829,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6982 u34 34) u98 98),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z618,Z3883,(R (R (R Z7748 u34 34) u98 98) u108 108),Z618⟩,⟨(R u91 Z1385 91),Z5021,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2248,(R (R Z6194 u34 34) u98 98),Z2248,Z2248⟩,⟨(R Z3101 u108 108),(R (R Z7095 u71 71) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z794 8),Z4252,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u78 Z1538 78),Z5432,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u104 Z2469 104),Z6598,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3262,(R (R Z7254 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3510,Z7475,(R u65 Z66 65)⟩,⟨Z1044,Z4460,Z1044,Z1044⟩,⟨Z1838,Z5705,Z1838,Z1838⟩,⟨(R Z2748 u85 85),Z6870,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z481 u14 14),Z3754,(R (R Z7633 u34 34) u98 98),(R Z481 u14 14)⟩,⟨Z1212,Z4646,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z5971,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R Z7018 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4074,(R (R Z7764 u34 34) u98 98),(R u78 Z704 78)⟩,⟨(R u27 Z1402 27),Z5321,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2350,Z6334,Z2350,Z2350⟩,⟨(R u121 Z3150 121),(R Z7119 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4288,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5470,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2562 u34 34),(R (R Z6721 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R u120 Z3292 120),Z7337,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z165,Z3570,Z7519,Z165⟩,⟨Z1104,Z4510,Z1104,Z1104⟩,⟨(R u101 Z1890 101),Z5741,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2793 120),(R Z6925 u108 108),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3811,(R Z7668 u108 108),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4684,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨(R u57 Z2953 57),(R Z7050 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z720 78),Z4110,(R Z7831 u108 108),(R u78 Z720 78)⟩,⟨Z1469,Z5370,Z1469,Z1469⟩,⟨Z2402,(R Z6406 u85 85),Z2402,Z2402⟩,⟨Z3192,(R (R Z7153 u71 71) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z922,Z4328,Z922,Z922⟩,⟨Z1620,Z5515,Z1620,Z1620⟩,⟨Z2616,Z6763,Z2616,Z2616⟩,⟨(R u120 Z3310 120),(R Z7379 u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R Z7417 u85 85),(R u1 Z17 1)⟩,⟨Z989,Z4376,Z989,Z989⟩,⟨Z1656,Z5553,Z1656,Z1656⟩,⟨Z2663,Z6803,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z263 8),Z3645,(R Z7572 u85 85),(R u8 Z263 8)⟩,⟨Z1140,Z4560,Z1140,Z1140⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5789,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2890 120),(R (R Z6964 u85 85) u108 108),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z593,Z3861,Z7699,Z593⟩,⟨(R u27 Z1364 27),Z4935,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2234,(R (R (R Z6129 u34 34) u71 71) u98 98),Z2234,Z2234⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7078 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4218,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1525 u14 14),Z5415,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2441,(R (R Z6552 u34 34) u98 98),Z2441,Z2441⟩,⟨Z3232,Z7193,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,(R (R Z7448 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z1029,Z4416,Z1029,Z1029⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R u120 Z2690 120),(R (R (R Z6841 u34 34) u98 98) u108 108),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u8 Z367 8),Z3719,(R (R (R Z7596 u34 34) u85 85) u98 98),(R u8 Z367 8)⟩,⟨(R Z1196 u85 85),Z4612,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z5845,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2907 120),(R (R (R Z6994 u34 34) u98 98) u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z640 u14 14),Z3930,(R (R (R Z7752 u34 34) u98 98) u108 108),(R Z640 u14 14)⟩,⟨(R u91 Z1390 91),Z5027,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z6278,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),(R (R Z7101 u71 71) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z800 u14 14),Z4260,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u78 Z1542 78),Z5441,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u104 Z2476 104),Z6674,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3267,(R Z7272 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R Z7489 u85 85),(R u1 Z92 1)⟩,⟨Z1065,Z4472,Z1065,Z1065⟩,⟨(R u104 Z1863 104),Z5712,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2771,(R Z6886 u71 71),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z486 78),Z3760,Z7641,(R u78 Z486 78)⟩,⟨(R Z1223 u56 56),Z4656,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2118,Z5986,Z2118,Z2118⟩,⟨(R u121 Z2941 121),Z7022,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z708 78),Z4082,(R (R Z7768 u34 34) u98 98),(R u78 Z708 78)⟩,⟨(R u91 Z1422 91),Z5331,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u14 14),Z6354,(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨Z3166,(R Z7127 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z896,Z4302,Z896,Z896⟩,⟨(R u27 Z1572 27),Z5478,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R Z6734 u71 71),Z2574,Z2574⟩,⟨Z3297,(R (R Z7343 u34 34) u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z187,Z3589,(R (R Z7526 u34 34) u98 98),Z187⟩,⟨Z1108,Z4518,Z1108,Z1108⟩,⟨(R u101 Z1894 101),Z5753,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z6935,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3817,Z7673,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4690,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,(R Z6052 u85 85),Z2214,Z2214⟩,⟨(R u121 Z2973 121),(R Z7054 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,Z4118,Z7841,Z724⟩,⟨Z1496,Z5379,Z1496,Z1496⟩,⟨Z2407,(R Z6442 u85 85),Z2407,Z2407⟩,⟨Z3196,(R (R Z7157 u71 71) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z931,Z4338,Z931,Z931⟩,⟨Z1627,Z5527,Z1627,Z1627⟩,⟨Z2630,(R Z6772 u108 108),Z2630,Z2630⟩,⟨Z3325,Z7385,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7427 u108 108),(R u65 Z21 65)⟩,⟨Z1008,Z4388,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5566,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2672 u56 56),(R Z6814 u85 85),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z3661,(R (R (R Z7578 u34 34) u85 85) u98 98),(R u8 Z308 8)⟩,⟨(R Z1144 u85 85),Z4572,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1958,Z5799,Z1958,Z1958⟩,⟨(R u120 Z2894 120),(R (R Z6972 u34 34) u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z605,Z3866,Z7727,Z605⟩,⟨(R u27 Z1377 27),Z4957,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2238,(R Z6134 u71 71),Z2238,Z2238⟩,⟨Z3069,(R Z7083 u71 71),Z3069,Z3069⟩⟩,⟨⟨(R Z776 u71 71),Z4228,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u78 Z1529 78),Z5421,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2448,(R (R Z6560 u34 34) u98 98),Z2448,Z2448⟩,⟨Z3237,(R (R Z7228 u34 34) u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7452 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1034,Z4428,Z1034,Z1034⟩,⟨Z1813,Z5640,Z1813,Z1813⟩,⟨Z2697,(R (R Z6845 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z411 1),Z3743,(R (R Z7616 u85 85) u108 108),(R u1 Z411 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4620,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5852,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 Z2929 57),(R (R Z6998 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z647 78),Z4056,(R (R Z7756 u34 34) u98 98),(R u78 Z647 78)⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z6309 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z7108 u34 34) u71 71) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z813,Z4270,Z813,Z813⟩,⟨(R u78 Z1546 78),Z5458,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 Z2497 57),Z6702,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3274,(R (R Z7297 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7495 u85 85),(R u65 Z116 65)⟩,⟨Z1096,Z4488,Z1096,Z1096⟩,⟨(R u37 Z1879 37),Z5720,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2776 u56 56),(R (R Z6894 u71 71) u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),Z3776,(R (R Z7647 u34 34) u98 98),(R u78 Z498 78)⟩,⟨(R u120 Z1234 120),Z4666,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2139 u34 34),Z6016,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z2945 121),Z7026,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z712 78),Z4088,Z7786,(R u78 Z712 78)⟩,⟨(R u91 Z1426 91),Z5337,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u78 Z2371 78),Z6366,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3174,(R (R (R Z7132 u34 34) u71 71) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z904,Z4312,Z904,Z904⟩,⟨(R u91 Z1586 91),Z5496,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),(R (R (R Z6738 u34 34) u71 71) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u120 Z3301 120),(R (R Z7357 u34 34) u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z191,Z3601,(R (R Z7530 u34 34) u98 98),Z191⟩,⟨Z1112,Z4526,Z1112,Z1112⟩,⟨(R u101 Z1898 101),Z5761,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2830 u56 56),Z6940,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z565,Z3823,Z7679,Z565⟩,⟨Z1329,Z4708,Z1329,Z1329⟩,⟨(R Z2221 u108 108),Z6066,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7064 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z733,Z4194,Z733,Z733⟩,⟨Z1501,Z5387,Z1501,Z1501⟩,⟨Z2418,(R (R Z6456 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3201,(R Z7162 u71 71),Z3201,Z3201⟩⟩,⟨⟨Z935,Z4346,Z935,Z935⟩,⟨Z1631,Z5537,Z1631,Z1631⟩,⟨Z2644,Z6781,Z2644,Z2644⟩,⟨Z3339,Z7397,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,Z7405,(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4362,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z5544,Z1642,Z1642⟩,⟨Z2650,Z6790,Z2650,Z2650⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R Z7550 u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,Z4542,Z1133,Z1133⟩,⟨(R u101 Z1904 101),Z5771,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2839 120),Z6948,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z586,Z3835,(R (R Z7691 u34 34) u98 98),Z586⟩,⟨Z1351,Z4727,Z1351,Z1351⟩,⟨Z2227,Z6090,Z2227,Z2227⟩,⟨(R u121 Z2982 121),(R Z7070 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4204,Z751,Z751⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨Z2432,(R (R Z6493 u34 34) u98 98),Z2432,Z2432⟩,⟨Z3206,(R Z7170 u71 71),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,Z7432,(R u65 Z26 65)⟩,⟨Z1014,Z4400,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5575,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2680 120),(R Z6822 u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u8 Z355 8),Z3670,(R (R (R Z7588 u34 34) u85 85) u98 98),(R u8 Z355 8)⟩,⟨Z1151,Z4594,Z1151,Z1151⟩,⟨(R u37 Z1973 37),Z5814,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6978,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3880,(R (R Z7738 u34 34) u98 98),(R Z615 u108 108)⟩,⟨(R u91 Z1382 91),Z5013,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2243,(R Z6166 u71 71),Z2243,Z2243⟩,⟨Z3077,(R Z7090 u71 71),Z3077,Z3077⟩⟩,⟨⟨(R u8 Z785 8),Z4246,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1535,Z5428,Z1535,Z1535⟩,⟨(R Z2461 u40 40),Z6578,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3258,(R (R Z7251 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7471 u108 108),(R u65 Z62 65)⟩,⟨Z1039,Z4446,Z1039,Z1039⟩,⟨Z1826,Z5678,Z1826,Z1826⟩,⟨(R u101 Z2729 101),(R Z6866 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z462,Z3750,(R Z7627 u85 85),Z462⟩,⟨Z1206,Z4632,Z1206,Z1206⟩,⟨Z2086,Z5868,Z2086,Z2086⟩,⟨(R u121 Z2934 121),Z7008,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4066,(R (R Z7761 u34 34) u98 98),(R u78 Z701 78)⟩,⟨(R u27 Z1399 27),Z5295,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z6322 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),(R Z7115 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4280,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),Z5465,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2548,Z6717,Z2548,Z2548⟩,⟨(R Z3285 u56 56),(R (R (R Z7322 u34 34) u85 85) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3566,Z7506,(R u8 Z158 8)⟩,⟨Z1101,Z4504,Z1101,Z1101⟩,⟨(R u37 Z1885 37),Z5732,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2783 120),Z6918,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3794,(R Z7653 u108 108),(R u27 Z515 27)⟩,⟨(R u120 Z1245 120),Z4674,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6034,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z7039 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z717 78),Z4098,(R Z7822 u108 108),(R u78 Z717 78)⟩,⟨Z1446,Z5361,Z1446,Z1446⟩,⟨Z2389,Z6398,Z2389,Z2389⟩,⟨Z3186,(R Z7141 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z910,Z4322,Z910,Z910⟩,⟨(R u91 Z1597 91),Z5508,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),(R (R Z6754 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3306,Z7364,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R (R (R Z7413 u34 34) u85 85) u98 98),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z4370,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,Z5549,Z1648,Z1648⟩,⟨Z2657,(R (R Z6796 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3620,(R Z7567 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,Z4550,Z1137,Z1137⟩,⟨(R u37 Z1915 37),Z5776,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2886 120),(R Z6959 u85 85),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z590,Z3858,(R (R Z7695 u34 34) u98 98),Z590⟩,⟨Z1356,Z4923,Z1356,Z1356⟩,⟨Z2231,(R (R Z6118 u71 71) u85 85),Z2231,Z2231⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7075 u71 71) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z760,Z4212,Z760,Z760⟩,⟨Z1518,Z5406,Z1518,Z1518⟩,⟨Z2436,(R (R Z6534 u34 34) u98 98),Z2436,Z2436⟩,⟨Z3210,Z7190,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R (R Z7444 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z1025,Z4412,Z1025,Z1025⟩,⟨Z1775,Z5580,Z1775,Z1775⟩,⟨(R u120 Z2686 120),(R Z6832 u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3712,(R (R (R Z7593 u34 34) u85 85) u98 98),(R u8 Z361 8)⟩,⟨Z1164,Z4600,Z1164,Z1164⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5840,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2903 120),(R Z6985 u108 108),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z630,Z3886,(R (R (R Z7749 u34 34) u98 98) u108 108),Z630⟩,⟨(R u91 Z1387 91),Z5022,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z6218,Z2249,Z2249⟩,⟨(R Z3102 u108 108),(R (R Z7096 u71 71) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),Z4254,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1539,Z5433,Z1539,Z1539⟩,⟨(R u104 Z2470 104),(R Z6636 u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3263,(R (R Z7255 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,Z7476,(R u65 Z67 65)⟩,⟨Z1047,Z4464,Z1047,Z1047⟩,⟨(R u104 Z1850 104),Z5708,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6873,Z2753,Z2753⟩⟩,⟨⟨(R Z482 u14 14),Z3756,(R Z7636 u108 108),(R Z482 u14 14)⟩,⟨(R u8 Z1213 8),Z4648,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2109 121),Z5974,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2938 121),(R Z7019 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z705 78),Z4076,(R (R Z7765 u34 34) u98 98),(R u78 Z705 78)⟩,⟨(R u27 Z1403 27),Z5324,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2351 u14 14),Z6338,(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨Z3155,(R (R Z7121 u71 71) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z883,Z4290,Z883,Z883⟩,⟨(R u27 Z1566 27),Z5471,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2564 u34 34),(R Z6724 u108 108),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3293,Z7338,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z176,Z3572,(R (R Z7522 u34 34) u98 98),Z176⟩,⟨Z1105,Z4512,Z1105,Z1105⟩,⟨(R u101 Z1891 101),Z5744,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2794 120),Z6932,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3813,(R Z7669 u108 108),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4686,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2172,Z6046,Z2172,Z2172⟩,⟨(R u57 Z2954 57),(R Z7051 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z721 78),Z4112,(R Z7832 u108 108),(R u78 Z721 78)⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨Z2403,(R Z6414 u85 85),Z2403,Z2403⟩,⟨Z3193,(R (R Z7154 u71 71) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z924,Z4332,Z924,Z924⟩,⟨Z1621,Z5516,Z1621,Z1621⟩,⟨Z2618,Z6764,Z2618,Z2618⟩,⟨Z3313,(R Z7381 u108 108),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R Z7420 u85 85),(R u1 Z18 1)⟩,⟨Z1001,Z4378,Z1001,Z1001⟩,⟨Z1657,Z5556,Z1657,Z1657⟩,⟨Z2667,(R Z6806 u85 85),Z2667,Z2667⟩⟩,⟨⟨(R Z272 u14 14),Z3647,(R Z7573 u85 85),(R Z272 u14 14)⟩,⟨Z1141,Z4564,Z1141,Z1141⟩,⟨(R u101 Z1939 101),Z5793,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6965 u85 85),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z596,Z3862,(R Z7712 u108 108),Z596⟩,⟨(R u27 Z1365 27),Z4942,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2235,(R (R (R Z6130 u34 34) u71 71) u98 98),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7079 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z773,Z4222,Z773,Z773⟩,⟨(R Z1526 u14 14),Z5417,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2442,(R (R Z6554 u34 34) u98 98),Z2442,Z2442⟩,⟨Z3233,(R (R Z7205 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,(R (R Z7449 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z1030,Z4418,Z1030,Z1030⟩,⟨Z1791,Z5619,Z1791,Z1791⟩,⟨(R u120 Z2691 120),(R (R Z6842 u34 34) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u8 Z370 8),Z3727,(R Z7599 u85 85),(R u8 Z370 8)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4614,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5846,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u57 Z2916 57),(R (R Z6995 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z642 u14 14),Z3947,(R (R (R Z7753 u34 34) u98 98) u108 108),(R Z642 u14 14)⟩,⟨(R u91 Z1391 91),Z5029,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z6296,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3111 57),(R (R Z7104 u71 71) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u78 Z804 78),Z4264,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u78 Z1543 78),Z5443,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u104 Z2481 104),Z6690,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3268,(R Z7276 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R Z7490 u85 85),(R u1 Z99 1)⟩,⟨Z1066,Z4480,Z1066,Z1066⟩,⟨(R (R Z1868 u98 98) u108 108),Z5714,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2772,(R Z6887 u71 71),Z2772,Z2772⟩⟩,⟨⟨Z488,Z3762,(R (R Z7643 u34 34) u98 98),Z488⟩,⟨Z1229,Z4662,Z1229,Z1229⟩,⟨Z2129,(R (R Z5990 u34 34) u98 98),Z2129,Z2129⟩,⟨(R u121 Z2942 121),Z7023,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z709 78),Z4084,(R Z7776 u108 108),(R u78 Z709 78)⟩,⟨(R u91 Z1423 91),Z5333,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u14 14),Z6358,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨Z3169,(R (R (R Z7128 u34 34) u71 71) u98 98),Z3169,Z3169⟩⟩,⟨⟨Z898,Z4304,Z898,Z898⟩,⟨(R u91 Z1580 91),Z5479,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,(R (R Z6735 u71 71) u85 85),Z2580,Z2580⟩,⟨(R u120 Z3298 120),(R (R Z7353 u34 34) u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3591,(R (R Z7527 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1109,Z4520,Z1109,Z1109⟩,⟨(R u101 Z1895 101),Z5754,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,(R (R Z6936 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3820,Z7674,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4692,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z6054,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7056 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z725,Z4120,Z7842,Z725⟩,⟨(R Z1498 u85 85),Z5382,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2409,Z6450,Z2409,Z2409⟩,⟨Z3197,(R Z7158 u71 71),Z3197,Z3197⟩⟩,⟨⟨Z932,Z4340,Z932,Z932⟩,⟨Z1628,Z5529,Z1628,Z1628⟩,⟨Z2639,Z6775,Z2639,Z2639⟩,⟨Z3326,Z7387,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7428,(R u65 Z22 65)⟩,⟨Z1010,Z4392,Z1010,Z1010⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5567,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2673 u56 56),(R Z6815 u85 85),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u8 Z309 8),Z3663,(R (R Z7581 u85 85) u108 108),(R u8 Z309 8)⟩,⟨(R Z1145 u85 85),Z4580,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),Z5800,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6973,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z608,Z3868,(R (R (R Z7734 u34 34) u98 98) u108 108),Z608⟩,⟨(R u91 Z1378 91),Z4959,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,(R Z6146 u71 71),Z2239,Z2239⟩,⟨Z3073,(R Z7084 u71 71),Z3073,Z3073⟩⟩,⟨⟨Z777,Z4230,Z777,Z777⟩,⟨Z1530,Z5422,Z1530,Z1530⟩,⟨Z2451,(R (R Z6562 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3240,(R Z7231 u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3469,(R Z7454 u108 108),(R u1 Z38 1)⟩,⟨Z1035,Z4432,Z1035,Z1035⟩,⟨Z1814,Z5641,Z1814,Z1814⟩,⟨Z2700,(R (R Z6846 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z424 1),Z3745,(R (R Z7617 u85 85) u108 108),(R u1 Z424 1)⟩,⟨Z1201,Z4622,Z1201,Z1201⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5854,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2930 121),(R (R Z6999 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z670,Z4058,(R (R Z7757 u34 34) u98 98),Z670⟩,⟨(R u27 Z1395 27),Z5266,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R (R Z6310 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),(R Z7109 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u78 Z815 78),Z4272,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1548,Z5461,Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z6704,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,(R Z7300 u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,(R Z7498 u85 85),(R u65 Z117 65)⟩,⟨Z1097,Z4490,Z1097,Z1097⟩,⟨(R u37 Z1880 37),Z5722,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2777 u56 56),(R Z6895 u71 71),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z501,Z3780,(R (R Z7648 u34 34) u98 98),Z501⟩,⟨(R u120 Z1236 120),Z4667,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2141 u34 34),Z6018,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2946,Z7028,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z713 78),Z4090,(R Z7818 u108 108),(R u78 Z713 78)⟩,⟨(R u91 Z1427 91),Z5338,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u78 Z2374 78),(R Z6374 u108 108),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3175,(R (R (R Z7133 u34 34) u71 71) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z905,Z4314,Z905,Z905⟩,⟨(R u91 Z1590 91),Z5497,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2589,(R (R Z6741 u71 71) u108 108),Z2589,Z2589⟩,⟨Z3302,(R (R Z7358 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3602,(R Z7532 u108 108),(R Z192 u72 72)⟩,⟨Z1113,Z4528,Z1113,Z1113⟩,⟨(R u101 Z1899 101),Z5762,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2831 u56 56),Z6941,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z569,Z3824,Z7680,Z569⟩,⟨Z1330,Z4722,Z1330,Z1330⟩,⟨Z2222,(R Z6073 u108 108),Z2222,Z2222⟩,⟨(R u121 Z2978 121),(R Z7066 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z735,Z4196,Z735,Z735⟩,⟨Z1502,Z5390,Z1502,Z1502⟩,⟨Z2427,Z6458,Z2427,Z2427⟩,⟨Z3202,(R Z7163 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z936,Z4348,Z936,Z936⟩,⟨Z1634,Z5539,Z1634,Z1634⟩,⟨Z2645,Z6782,Z2645,Z2645⟩,⟨Z3341,(R Z7398 u85 85),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z7408,(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z4364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z5545,Z1643,Z1643⟩,⟨Z2651,(R Z6793 u85 85),Z2651,Z2651⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,Z7554,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,Z4544,Z1134,Z1134⟩,⟨Z1905,Z5772,Z1905,Z1905⟩,⟨(R u120 Z2840 120),(R (R Z6949 u34 34) u98 98),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z587,Z3837,(R (R Z7692 u34 34) u98 98),Z587⟩,⟨Z1352,Z4728,Z1352,Z1352⟩,⟨Z2228,Z6094,Z2228,Z2228⟩,⟨Z2998,(R Z7071 u71 71),Z2998,Z2998⟩⟩,⟨⟨Z753,Z4206,Z753,Z753⟩,⟨Z1511,Z5401,Z1511,Z1511⟩,⟨Z2433,(R (R Z6494 u34 34) u98 98),Z2433,Z2433⟩,⟨Z3207,(R Z7171 u71 71),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,(R (R Z7434 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z1015,Z4402,Z1015,Z1015⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨Z2682,Z6823,Z2682,Z2682⟩⟩,⟨⟨(R u8 Z356 8),Z3701,(R (R (R (R Z7590 u34 34) u85 85) u98 98) u108 108),(R u8 Z356 8)⟩,⟨Z1152,Z4595,Z1152,Z1152⟩,⟨(R u37 Z1974 37),Z5820,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2900 120),Z6979,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3881,(R (R Z7739 u34 34) u98 98),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),Z5014,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2244,Z6170,Z2244,Z2244⟩,⟨(R Z3099 u108 108),(R Z7092 u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z786 8),Z4248,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u78 Z1536 78),Z5429,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u104 Z2463 104),Z6586,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3259,(R (R Z7252 u34 34) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R Z7472 u108 108),(R u65 Z63 65)⟩,⟨Z1040,Z4448,Z1040,Z1040⟩,⟨Z1827,Z5691,Z1827,Z1827⟩,⟨(R u101 Z2734 101),(R Z6867 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3752,(R Z7631 u85 85),Z475⟩,⟨(R u8 Z1207 8),Z4640,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2093 121),Z5954,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R Z7016 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4068,(R (R Z7762 u34 34) u98 98),(R u78 Z702 78)⟩,⟨(R u27 Z1400 27),Z5301,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R Z6324 u108 108),Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R Z7116 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4284,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1560 27),Z5466,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2552,(R Z6718 u85 85),Z2552,Z2552⟩,⟨(R Z3290 u56 56),(R (R Z7333 u34 34) u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3568,Z7509,(R u8 Z159 8)⟩,⟨Z1102,Z4506,Z1102,Z1102⟩,⟨(R u37 Z1888 37),Z5733,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2790 120),Z6920,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3799,Z7654,(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),Z4676,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2168 u98 98),Z6038,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2951 57),(R Z7041 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z718 78),Z4100,(R Z7824 u108 108),(R u78 Z718 78)⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨Z2392,(R Z6402 u85 85),Z2392,Z2392⟩,⟨Z3187,(R Z7144 u71 71),Z3187,Z3187⟩⟩,⟨⟨Z920,Z4324,Z920,Z920⟩,⟨(R u91 Z1598 91),Z5510,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R Z6757 u108 108),Z2594,Z2594⟩,⟨(R u120 Z3307 120),(R Z7377 u108 108),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R Z7414 u85 85),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z4372,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z5550,Z1653,Z1653⟩,⟨Z2661,(R Z6799 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z247,Z3642,(R (R (R Z7568 u34 34) u85 85) u98 98),Z247⟩,⟨Z1138,Z4552,Z1138,Z1138⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5780,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2887 120),(R Z6960 u85 85),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z591,Z3859,(R (R Z7696 u34 34) u98 98),Z591⟩,⟨Z1357,Z4930,Z1357,Z1357⟩,⟨Z2232,(R Z6122 u71 71),Z2232,Z2232⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7076 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z766,Z4214,Z766,Z766⟩,⟨(R Z1521 u14 14),Z5407,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2438,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2438,Z2438⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R (R (R Z7446 u34 34) u98 98) u108 108),(R u65 Z31 65)⟩,⟨Z1027,Z4414,Z1027,Z1027⟩,⟨Z1786,Z5587,Z1786,Z1786⟩,⟨Z2687,Z6835,Z2687,Z2687⟩⟩,⟨⟨(R u8 Z364 8),Z3715,(R (R (R Z7594 u34 34) u85 85) u98 98),(R u8 Z364 8)⟩,⟨Z1170,Z4604,Z1170,Z1170⟩,⟨(R u101 Z1995 101),Z5841,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6988,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z634,Z3888,(R (R (R Z7750 u34 34) u98 98) u108 108),Z634⟩,⟨(R u91 Z1388 91),Z5023,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z6248,Z2276,Z2276⟩,⟨(R Z3103 u108 108),(R (R (R (R Z7097 u34 34) u71 71) u85 85) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z796,Z4256,Z796,Z796⟩,⟨(R u78 Z1540 78),Z5436,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2471,(R Z6638 u108 108),Z2471,Z2471⟩,⟨Z3264,(R (R Z7256 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3515,Z7478,(R u65 Z69 65)⟩,⟨Z1051,Z4468,Z1051,Z1051⟩,⟨(R u104 Z1851 104),Z5709,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2758,Z6875,Z2758,Z2758⟩⟩,⟨⟨(R Z484 u14 14),Z3757,Z7639,(R Z484 u14 14)⟩,⟨(R u8 Z1215 8),Z4650,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2112,(R Z5978 u85 85),Z2112,Z2112⟩,⟨(R u121 Z2939 121),(R Z7020 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z706 78),Z4078,(R (R Z7766 u34 34) u98 98),(R u78 Z706 78)⟩,⟨(R u27 Z1404 27),Z5327,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2352 u14 14),Z6340,(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨Z3158,(R Z7124 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z892,Z4292,Z892,Z892⟩,⟨(R u27 Z1570 27),Z5474,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u34 34),Z6728,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3294,Z7339,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z177,Z3575,(R (R (R Z7524 u34 34) u98 98) u108 108),Z177⟩,⟨Z1106,Z4514,Z1106,Z1106⟩,⟨(R u101 Z1892 101),Z5745,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,(R Z6933 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z544 91),Z3814,(R Z7670 u108 108),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4687,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2175,Z6048,Z2175,Z2175⟩,⟨(R u57 Z2955 57),(R Z7052 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z722 78),Z4114,Z7839,(R u78 Z722 78)⟩,⟨(R Z1494 u85 85),Z5376,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,(R Z6434 u85 85),Z2404,Z2404⟩,⟨Z3194,(R (R Z7155 u71 71) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z927,Z4334,Z927,Z927⟩,⟨Z1622,Z5521,Z1622,Z1622⟩,⟨Z2626,Z6767,Z2626,Z2626⟩,⟨Z3317,(R Z7382 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R (R Z7424 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1002,Z4380,Z1002,Z1002⟩,⟨Z1658,Z5557,Z1658,Z1658⟩,⟨(R Z2668 u56 56),(R (R (R Z6808 u34 34) u85 85) u98 98),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3649,(R Z7574 u85 85),(R Z296 u72 72)⟩,⟨(R Z1142 u85 85),Z4566,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1940 101),Z5796,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2892 120),(R Z6966 u85 85),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z602,Z3863,(R Z7714 u108 108),Z602⟩,⟨(R u27 Z1371 27),Z4945,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2236,(R (R (R Z6131 u34 34) u71 71) u98 98),Z2236,Z2236⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7081 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4224,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1527,Z5418,Z1527,Z1527⟩,⟨Z2445,(R (R Z6556 u34 34) u98 98),Z2445,Z2445⟩,⟨Z3234,(R Z7215 u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3447,(R (R Z7450 u34 34) u98 98),Z35⟩,⟨Z1031,Z4420,Z1031,Z1031⟩,⟨Z1799,Z5632,Z1799,Z1799⟩,⟨(R u120 Z2692 120),(R (R Z6843 u34 34) u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z3729,(R (R Z7613 u85 85) u108 108),(R (R u8 Z378 8) u40 40)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4616,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5850,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 Z2917 57),(R (R Z6996 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z643 u14 14),Z3951,(R (R Z7754 u34 34) u98 98),(R Z643 u14 14)⟩,⟨(R u91 Z1392 91),Z5033,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z6298 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),(R (R Z7106 u71 71) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u78 Z806 78),Z4266,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1544,Z5447,Z1544,Z1544⟩,⟨(R Z2484 u108 108),Z6694,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3270,Z7279,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R (R (R Z7491 u34 34) u85 85) u98 98),(R u1 Z100 1)⟩,⟨Z1067,Z4484,Z1067,Z1067⟩,⟨(R u37 Z1875 37),Z5715,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2774 u56 56),(R Z6889 u71 71),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u78 Z496 78),Z3763,(R (R (R Z7645 u34 34) u98 98) u108 108),(R u78 Z496 78)⟩,⟨(R u120 Z1231 120),Z4663,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2130,(R Z6002 u108 108),Z2130,Z2130⟩,⟨(R u121 Z2943 121),Z7024,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z710 78),Z4086,(R Z7778 u108 108),(R u78 Z710 78)⟩,⟨(R u91 Z1424 91),Z5334,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u78 Z2362 78),(R (R Z6362 u34 34) u98 98),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z3172,(R (R (R (R Z7130 u34 34) u71 71) u98 98) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z901,Z4306,Z901,Z901⟩,⟨(R u91 Z1584 91),Z5491,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,(R Z6736 u71 71),Z2582,Z2582⟩,⟨(R u120 Z3299 120),(R (R (R Z7355 u34 34) u98 98) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3596,(R (R Z7528 u34 34) u98 98),(R Z189 u72 72)⟩,⟨Z1110,Z4522,Z1110,Z1110⟩,⟨(R u101 Z1896 101),Z5755,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u56 56),Z6937,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3821,Z7675,(R u91 Z558 91)⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨(R Z2219 u108 108),Z6058,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7058 u34 34) u71 71) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z726,Z4190,Z7844,Z726⟩,⟨(R Z1499 u85 85),Z5383,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,Z6452,Z2414,Z2414⟩,⟨Z3199,(R Z7159 u71 71),Z3199,Z3199⟩⟩,⟨⟨Z933,Z4342,Z933,Z933⟩,⟨Z1629,Z5532,Z1629,Z1629⟩,⟨Z2641,Z6779,Z2641,Z2641⟩,⟨Z3327,Z7391,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7429,(R u65 Z23 65)⟩,⟨Z1011,Z4394,Z1011,Z1011⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5569,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2674 120),(R Z6817 u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u8 Z310 8),Z3665,(R Z7584 u85 85),(R u8 Z310 8)⟩,⟨(R Z1146 u85 85),Z4583,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1970 37),Z5802,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2896 120),(R Z6975 u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z612,Z3874,(R (R Z7735 u34 34) u98 98),Z612⟩,⟨(R u91 Z1379 91),Z4963,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,(R Z6154 u71 71),Z2240,Z2240⟩,⟨Z3074,(R (R (R Z7085 u34 34) u71 71) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z782 8),Z4236,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u78 Z1532 78),Z5424,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2454,(R (R Z6566 u34 34) u98 98),Z2454,Z2454⟩,⟨Z3245,(R (R Z7238 u34 34) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7455,(R u1 Z40 1)⟩,⟨Z1036,Z4436,Z1036,Z1036⟩,⟨Z1815,Z5642,Z1815,Z1815⟩,⟨(R u37 Z2703 37),(R (R Z6847 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3746,(R Z7619 u85 85),(R u65 Z437 65)⟩,⟨Z1202,Z4624,Z1202,Z1202⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5860,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2931 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4060,(R (R Z7758 u34 34) u98 98),(R u78 Z698 78)⟩,⟨(R u27 Z1396 27),Z5268,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z6311 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),(R (R Z7111 u71 71) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u78 Z816 78),Z4274,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u121 Z2529 121),Z6706,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,Z7304,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,Z7501,(R u65 Z118 65)⟩,⟨Z1098,Z4492,Z1098,Z1098⟩,⟨(R u37 Z1881 37),Z5725,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2778,(R Z6897 u71 71),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z504 78),Z3783,(R (R Z7649 u34 34) u98 98),(R u78 Z504 78)⟩,⟨Z1238,Z4668,Z1238,Z1238⟩,⟨(R Z2143 u34 34),Z6022,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z714 78),Z4092,(R Z7819 u108 108),(R u78 Z714 78)⟩,⟨(R u91 Z1428 91),Z5339,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6386,Z2376,Z2376⟩,⟨Z3178,(R (R (R Z7134 u34 34) u71 71) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z906,Z4316,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5498,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),(R Z6744 u71 71),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3303,(R (R Z7359 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3604,Z7533,(R Z193 u72 72)⟩,⟨Z1114,Z4530,Z1114,Z1114⟩,⟨(R u101 Z1901 101),Z5763,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2833 120),Z6942,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z576,Z3825,Z7683,Z576⟩,⟨Z1331,Z4723,Z1331,Z1331⟩,⟨Z2224,(R Z6075 u108 108),Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R Z7067 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z738,Z4198,Z738,Z738⟩,⟨Z1504,Z5394,Z1504,Z1504⟩,⟨Z2429,Z6478,Z2429,Z2429⟩,⟨Z3203,(R Z7166 u71 71),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z941 27),Z4352,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,Z5540,Z1635,Z1635⟩,⟨Z2646,(R (R Z6783 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3351,Z7399,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33281 ok33281)
