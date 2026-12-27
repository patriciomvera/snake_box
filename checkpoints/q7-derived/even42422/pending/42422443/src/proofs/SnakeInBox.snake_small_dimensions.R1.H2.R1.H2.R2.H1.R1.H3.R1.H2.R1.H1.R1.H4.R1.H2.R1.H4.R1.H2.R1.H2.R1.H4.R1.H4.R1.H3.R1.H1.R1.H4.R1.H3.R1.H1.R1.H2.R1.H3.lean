import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s25095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 9150485886046581620800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480269) (lf 8707854102468317904964) (lf 15906480269) (lf 15906480269)) (lf 7449976939)) (node (node (lf 5435940877) (lf 3408249) (lf 5435940877) (lf 5435940877)) (node (lf 16040452239) (lf 98417297195044) (lf 16040452239) (lf 16040452239)) (lf 15101255893) (lf 8121131109)) (node (node (lf 85232590957989897477251082) (lf 954870334929666092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 120957017227296) (lf 16711622825) (lf 16711622825)) (lf 9298154428528259072156) (lf 139104664527069)) (node (node (lf 87421577519247) (lf 1144031966183538774) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115943860034904130) (lf 8560172032700990390284) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 107598678076773038304280612) (lf 3195157))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 9371981940512506298464) (lf 57728185999397) (lf 57728185999397)) (lf 14966972559) (lf 13429788191944845590572)) (node (node (lf 83417800140907063963435012) (lf 878297595049787416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 108861046964236) (lf 1532083) (lf 1532083)) (lf 16711753881) (lf 16443547861)) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362510381) (lf 13153992772) (lf 4362510381) (lf 4362510381)) (lf 9371954918371161194702) (lf 9445881521099734106302)) (node (node (lf 6509830175) (lf 9371846792941266337816) (lf 6509830175) (lf 6509830175)) (node (lf 127008023060679) (lf 7231844334202947633172) (lf 127008023060679) (lf 127008023060679)) (lf 9003056068993060733092) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 15772115117) (lf 16577200160) (lf 15772115117) (lf 15772115117)) (lf 12544308438262509879364) (lf 13503584176538181550126)) (node (node (lf 7822230220957885309060) (lf 954870333855924252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466967) (lf 122055320911886) (lf 466967) (lf 466967)) (lf 14967087323) (lf 13872528070710259515448)) (node (node (lf 88521223397525) (lf 1026927929907249210) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341791) (lf 15570108496) (lf 4228341791) (lf 4228341791)) (lf 70925010214945) (lf 14167680482238421270592)) (node (node (lf 864779649745649816) (lf 8412490003615593103390) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 745549) (lf 7231844337501482516506) (lf 745549) (lf 745549)) (lf 9076870068535266394278) (lf 3522869))) (node (node (node (lf 3020136461) (lf 3309933) (lf 3020136461) (lf 3020136461)) (node (lf 15906218125) (lf 16577708126) (lf 15906218125) (lf 15906218125)) (lf 16443416725) (lf 958547)) (node (node (lf 1261025489527685140) (lf 1134993975838007326) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1515577) (lf 140747421515796) (lf 1515577) (lf 1515577)) (lf 68725987057693) (lf 17114816747)) (node (node (lf 18144022454287) (lf 1026930679290298440) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806492703664705568800) (lf 130857722298476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 15504023779) (lf 3318163)) (node (node (lf 55528357437477) (lf 9298167914032467279916) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398220994) (lf 1062937480238071840) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 13282128667113555558440) (lf 3522881)))) (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 3154452519) (lf 9371900862525073948744) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 1044943972181082182) (lf 7449747535) (lf 7449747535)) (lf 16846266603)) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 12953444525) (lf 108863664291910) (lf 12953444525) (lf 12953444525)) (lf 15101255833) (lf 8389566549)) (node (node (lf 120409073885339) (lf 1116999921515298860) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 130852622024736) (lf 12819325083) (lf 12819325083)) (lf 69825498701911) (lf 1153060609606910172)) (node (node (lf 122606218043535) (lf 1135030264486920288) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377215173) (lf 5682263785514463297550) (lf 125908377215173) (lf 125908377215173)) (lf 130307497681093) (lf 3375385))) (node (node (node (lf 1597603) (lf 3195229) (lf 1597603) (lf 1597603)) (node (lf 10920940896786378440740) (lf 9396215820) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 12396644407632502292552) (lf 13429788191944442740780)) (node (node (lf 83418980840616371656237060) (lf 954870333587488792) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3557072917) (lf 127552744914956) (lf 3557072917) (lf 3557072917)) (lf 1117010369560772760) (lf 991351)) (node (node (lf 51129237069837) (lf 900827139937992756) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389140525) (lf 129755526299716) (lf 8389140525) (lf 8389140525)) (lf 9371954918370892693662) (lf 2105473)) (node (node (lf 6509830173) (lf 9297933718055750565916) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 8117450179329202356244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61029942616135) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3457381) (lf 4764852231) (lf 4764852231)) (node (lf 128655344107682) (lf 13288128563) (lf 128655344107682) (lf 128655344107682)) (lf 12544308438262509764628) (lf 140203773485287)) (node (node (lf 5838659603) (lf 1116999920441557020) (lf 5838659603) (lf 5838659603)) (node (lf 1515699) (lf 140747018862606) (lf 1515699) (lf 1515699)) (lf 14967070931) (lf 17249018089)) (node (node (lf 121506572230805) (lf 900827140743299136) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 122060555403356) (lf 12953575611) (lf 12953575611)) (lf 141302345490653) (lf 141304359002337)) (node (node (lf 1008911880453079192) (lf 8412616109902717845544) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876635) (lf 891797393983979546) (lf 876635) (lf 876635)) (lf 1908841) (lf 3473719))) (node (node (node (lf 112161729912964) (lf 3244399) (lf 112161729912964) (lf 112161729912964)) (node (lf 130303739076749) (lf 16577822828) (lf 130303739076749) (lf 130303739076749)) (lf 9003002017000365523092) (lf 2056437)) (node (node (lf 1261038684137005076) (lf 900827139132686376) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120639541) (lf 108861986488346) (lf 8120639541) (lf 8120639541)) (lf 105181121531399715726917660) (lf 9372081034554964132026)) (node (node (lf 52228882915343) (lf 1144024269602144328) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197695649) (lf 5682263784414951669772) (lf 141300197695649) (lf 141300197695649)) (lf 8634112179769926238370) (lf 3178765)) (node (node (lf 88255274414894044227608610) (lf 7896071253637961613364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436448781) (lf 8191237164420267802660) (lf 5436448781) (lf 5436448781)) (lf 16712016103) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 9298167929425630068808) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 8707908146763358076998) (lf 5302181903) (lf 5302181903)) (lf 1958123)) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 1417385) (lf 130853897093200) (lf 1417385) (lf 1417385)) (lf 16711950549) (lf 7852433461)) (node (node (lf 981886983952629915) (lf 878304193596047406) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362559533) (lf 11006509092) (lf 4362559533) (lf 4362559533)) (lf 69825364418591) (lf 70927023726687)) (node (node (lf 8191210140627843104918) (lf 1135032463510175844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 882783597659455502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 134705812644005) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3342685) (lf 2483134469) (lf 2483134469)) (node (lf 15637749927) (lf 9530433550) (lf 15637749927) (lf 15637749927)) (lf 14430150867) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 81373390077966) (lf 134702322458773) (lf 134702322458773)) (lf 6376104027) (lf 2040055)) (node (node (lf 51129505521685) (lf 1026927929504596020) (lf 51129505521685) (lf 51129505521685)) (node (lf 11658900736126495326236) (lf 120959567364166) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 70925010329693) (lf 70927023808609)) (node (node (lf 6510092321) (lf 9150449837458353291292) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 1044916484390387732) (lf 57729259987013) (lf 57729259987013)) (lf 108203214782563847118569510) (lf 3522857))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 1466448) (lf 7315234853) (lf 7315234853)) (lf 121510330785989) (lf 1958125)) (node (node (lf 14429642899) (lf 878297595452440606) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 107762072190996) (lf 1564851) (lf 1564851)) (lf 16846119067) (lf 2056315)) (node (node (lf 121506840682637) (lf 1026927930309902400) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325103) (lf 140752253354076) (lf 12819325103) (lf 12819325103)) (lf 141302345490593) (lf 141304224751809)) (node (node (lf 6644080675) (lf 8412526040109193527340) (lf 6644080675) (lf 6644080675)) (node (lf 1794253) (lf 1071941381092147226) (lf 1794253) (lf 1794253)) (lf 66527500755017) (lf 3178813))) (node (node (node (lf 3154370575) (lf 3482023) (lf 3154370575) (lf 3154370575)) (node (lf 1360147564766552078) (lf 1112511163147206668) (lf 1360147564766552078) (lf 1360147564766552078)) (lf 12618104419007622332438) (lf 2023603)) (node (node (lf 101715631349909) (lf 1035935127954047016) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825541145) (lf 127553684439066) (lf 3825541145) (lf 3825541145)) (lf 139103322218709) (lf 8658067565)) (node (node (lf 88521357615247) (lf 1035944475614822484) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 7231817308207136849932) (lf 581699) (lf 581699)) (lf 59930162520101) (lf 3293453)) (node (node (lf 99517413531813) (lf 9371846808334429126708) (lf 99517413531813) (lf 99517413531813)) (node (lf 7315628109) (lf 1062939679261327396) (lf 7315628109) (lf 7315628109)) (lf 15638241481) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 9371972920119112007752) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 1062971565098647632) (lf 14966972615) (lf 14966972615)) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 3309953) (lf 29139004497941) (lf 29139004497941)) (node (lf 434227) (lf 84671790792716) (lf 434227) (lf 434227)) (lf 16711852185) (lf 16712114357)) (node (node (lf 18143888236565) (lf 1008913530592428078) (lf 18143888236565) (lf 18143888236565)) (node (lf 3959857181) (lf 129753378816036) (lf 3959857181) (lf 3959857181)) (lf 123710025162911) (lf 141304358887647)) (node (node (lf 1318945) (lf 1144040762276560998) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 8707908115977032499214) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 134705543946405) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3293535) (lf 4630814725) (lf 4630814725)) (node (lf 15637881001) (lf 16577151002) (lf 15637881001) (lf 15637881001)) (lf 1744981) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 878300893853155356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 107761669537806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6376087635) (lf 2039929)) (node (node (lf 1946329101) (lf 878307492936286266) (lf 1946329101) (lf 1946329101)) (node (lf 4362592303) (lf 130855172161606) (lf 4362592303) (lf 4362592303)) (lf 70925010329633) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 9298167905236374257692) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 8560280123490093989908) (lf 128106595147973) (lf 128106595147973)) (lf 128108608413863) (lf 3506479))) (node (node (node (lf 106507) (lf 3178861) (lf 106507) (lf 106507)) (node (lf 1417357) (lf 16577691740) (lf 1417357) (lf 1417357)) (lf 16443482325) (lf 2105581)) (node (node (lf 7895918115861830975622) (lf 963877533244899358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 122055723565076) (lf 2023615) (lf 2023615)) (lf 51133398294557) (lf 17114833147)) (node (node (lf 990879889489084556) (lf 1144021520621748288) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325167) (lf 140752387571806) (lf 17114325167) (lf 17114325167)) (lf 17248821409) (lf 9482770506747171569856)) (node (node (lf 1859747) (lf 8486367059599694495788) (lf 1859747) (lf 1859747)) (node (lf 1925327) (lf 8560027928508030550048) (lf 1925327) (lf 1925327)) (lf 66527500738601) (lf 3350935))) (node (node (node (lf 113261375774854) (lf 3506547) (lf 113261375774854) (lf 113261375774854)) (node (lf 1433743) (lf 98417028759584) (lf 1433743) (lf 1433743)) (lf 14967038151) (lf 1859763)) (node (node (lf 1269787) (lf 810742495423397932) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 90170691190816) (lf 12416622761) (lf 12416622761)) (lf 9298167940976811344076) (lf 141304224768221)) (node (node (lf 122606352326807) (lf 1008923977362178134) (lf 122606352326807) (lf 122606352326807)) (node (lf 1728707) (lf 8117288045344570212364) (lf 1728707) (lf 1728707)) (lf 64328477483045) (lf 3260687)) (node (node (lf 125906229436549) (lf 8486403096093294919738) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480325) (lf 8560181070686570725444) (lf 15906480325) (lf 15906480325)) (lf 16712016041) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 9371846814931498893376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097415308) (lf 8707908145663846449220) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7449960547)) (node (node (lf 5436088335) (lf 3424633) (lf 5436088335) (lf 5436088335)) (node (lf 16040452239) (lf 135800692539428) (lf 16040452239) (lf 16040452239)) (lf 16711868629) (lf 8121131093)) (node (node (lf 85232590957988797898440714) (lf 963877534184423468) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9150449853405299277976) (lf 122056528871456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9298167940976408625308) (lf 9445872513900345131228)) (node (node (lf 122606218076311) (lf 1026943873429831776) (lf 122606218076311) (lf 122606218076311)) (node (lf 97926090784102505085681668) (lf 990868890010124300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 107598678058756990325784612) (lf 3227925))) (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1333096278779019300) (lf 9372081019704308629600) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 16040714383) (lf 13429720636300764741676)) (node (node (lf 83418980732527781374738436) (lf 878300893584719896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 9395896332) (lf 1466531) (lf 1466531)) (lf 1117015867253227720) (lf 16443547829)) (node (node (lf 1946378261) (lf 1144021519413788718) (lf 1946378261) (lf 1946378261)) (node (lf 4362510365) (lf 120959433146436) (lf 4362510365) (lf 4362510365)) (lf 8265145767599913156766) (lf 9445881521099733975230)) (node (node (lf 53330676293663) (lf 6641602571436743295004) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489772093634) (lf 7231862348601457147924) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9003074083391570215076) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 102266259734690) (lf 12013830180) (lf 102266259734690) (lf 102266259734690)) (lf 12544200348022960848916) (lf 17114718439)) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 516119) (lf 127552879132686) (lf 516119) (lf 516119)) (lf 14832853203) (lf 13872496543863466164280)) (node (node (lf 88521223397517) (lf 1116999922454822970) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341883) (lf 15838576720) (lf 8523341883) (lf 8523341883)) (lf 12987084341976450695200) (lf 14167680482238152835136)) (node (node (lf 1008894837821505688) (lf 8486276979910565527582) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 876621) (lf 8117288053041151606810) (lf 876621) (lf 876621)) (lf 9076843046387410583718) (lf 3359031))) (node (node (node (lf 81000834017453136196747268) (lf 3342701) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 15570722920) (lf 11611185293) (lf 11611185293)) (lf 134705007206597) (lf 958515)) (node (node (lf 10330428900450345598996) (lf 1135014319085289502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543157) (lf 87971265249306) (lf 4362543157) (lf 4362543157)) (lf 68725718556701) (lf 17114816731)) (node (node (lf 52229017165851) (lf 1035937878545055816) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575585) (lf 140753327095916) (lf 12953575585) (lf 12953575585)) (lf 15369789603) (lf 3514795)) (node (node (lf 55528894308389) (lf 9371981911925203976236) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436448837) (lf 8707908125872637149216) (lf 5436448837) (lf 5436448837)) (lf 13282196222757367775272) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 9371909869724328706120) (lf 6912548903) (lf 6912548903)) (node (lf 5436465167) (lf 1062958370958999622) (lf 5436465167) (lf 5436465167)) (lf 1941739)) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433773) (lf 135802974240838) (lf 1433773) (lf 1433773)) (lf 16711868617) (lf 8389566517)) (node (node (lf 102815008776339) (lf 1135001672419401772) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845856923) (lf 140748226822176) (lf 16845856923) (lf 16845856923)) (lf 53332690001951) (lf 1139548161054703836)) (node (node (lf 122608365592719) (lf 1144037463741677664) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172896167502018) (lf 7231862345302922264590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 125909316706469) (lf 3408153))) (node (node (node (lf 873787397950718084) (lf 3244381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1333122668064743462) (lf 16577036300) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 5839167571) (lf 16980484325)) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568007182266614972436) (lf 129751768203276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1117015867253129368) (lf 1040503)) (node (node (lf 6241361947) (lf 954870335466537012) (lf 6241361947) (lf 6241361947)) (node (lf 8389140509) (lf 130855037943876) (lf 8389140509) (lf 8389140509)) (lf 9371950412022486253726) (lf 70927023841401)) (node (node (lf 4362346521) (lf 9371720694350722990108) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 8560172037099036901396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61029808365639) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3539301) (lf 4764917767) (lf 4764917767)) (node (lf 128655344124066) (lf 13289021510) (lf 128655344124066) (lf 128655344124066)) (lf 14832804051) (lf 131407411994799)) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 84672327663636) (lf 1564857) (lf 1564857)) (lf 16846151899) (lf 17249018041)) (node (node (lf 121506572230797) (lf 954870336271843392) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 127558113624156) (lf 12953575599) (lf 12953575599)) (lf 123710025212065) (lf 17249067257)) (node (node (lf 1008911880453062808) (lf 9371846801737359360040) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 99740291233317385855844362) (lf 990876586591518746) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 66527500755045) (lf 3506487))) (node (node (node (lf 112161730035853) (lf 3260783) (lf 112161730035853) (lf 112161730035853)) (node (lf 1433647) (lf 15973376110) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 2007267)) (node (node (lf 88520954929301) (lf 954870334661230632) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543145) (lf 10335420442) (lf 4362543145) (lf 4362543145)) (lf 105181121517887267174711324) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 963886881576763476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17248559265) (lf 7231790286609372577804) (lf 17248559265) (lf 17248559265)) (lf 1876069) (lf 3195149)) (node (node (lf 88255274414894044026257412) (lf 8265006135112823734324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241755205) (lf 990882084149657636) (lf 6241755205) (lf 6241755205)) (lf 15638257865) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 9371954905720602493000) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 1044956066809086032) (lf 7449862223) (lf 7449862223)) (lf 1925347)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 1581229) (lf 135805658841168) (lf 1581229) (lf 1581229)) (lf 15101239449) (lf 16980582645)) (node (node (lf 981886983818403986) (lf 878307492130979886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362559517) (lf 120957285662756) (lf 4362559517) (lf 4362559517)) (lf 105784551419033653416149022) (lf 70927023726655)) (node (node (lf 8191210140627843104910) (lf 1144039662764933220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 8560172033800502018062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108474179749) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 12416524453) (lf 16577052686) (lf 12416524453) (lf 12416524453)) (lf 14698586323) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 1144021517937393688) (lf 117110136348821) (lf 117110136348821)) (node (lf 828761849185206420) (lf 84671925010446) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241869907) (lf 2089207)) (node (node (lf 2214830093) (lf 1116999922052169780) (lf 2214830093) (lf 2214830093)) (node (lf 11658900732827557789724) (lf 122059079008326) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 53332690051105) (lf 70927023808577)) (node (node (lf 88521357631641) (lf 9298023790048298139676) (lf 88521357631641) (lf 88521357631641)) (node (lf 57729796874311) (lf 1062930883168305172) (lf 57729796874311) (lf 57729796874311)) (lf 131407277777123) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3539303) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 974928) (lf 59926403915789) (lf 59926403915789)) (lf 121510330785941) (lf 1958121)) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 108861583835156) (lf 1466535) (lf 1466535)) (lf 1810525) (lf 8523849851)) (node (node (lf 121506572181645) (lf 1035935129564659776) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 127558247841886) (lf 12819325087) (lf 12819325087)) (lf 17248821469) (lf 17249050849)) (node (node (lf 11208532131) (lf 8486313016404165951532) (lf 11208532131) (lf 11208532131)) (node (lf 1925325) (lf 8707854079378573721626) (lf 1925325) (lf 1925325)) (lf 66527500754985) (lf 3277117))) (node (node (node (lf 81605370723245044522893318) (lf 3359091) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567594819598) (lf 1112511163684077588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12618104422856248573974) (lf 2056419)) (node (node (lf 10805780629) (lf 1116999921246863400) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 129752707727386) (lf 8120639529) (lf 8120639529)) (lf 123709890928797) (lf 8658067549)) (node (node (lf 105014166282395) (lf 1117009268907638868) (lf 105014166282395) (lf 105014166282395)) (node (lf 811075) (lf 693631313797922828) (lf 811075) (lf 811075)) (lf 55531981545509) (lf 3326221)) (node (node (lf 125905692598437) (lf 9298167918430513791028) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241755149) (lf 8781695104366632828964) (lf 6241755149) (lf 6241755149)) (lf 15638241449) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9371981927318366765128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 1071978764487606352) (lf 16040714439) (lf 16040714439)) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 46731190542357) (lf 46731190542357)) (node (lf 483379) (lf 87970325725196) (lf 483379) (lf 483379)) (lf 16711950537) (lf 16980549861)) (node (node (lf 18143888236557) (lf 1026927929101942830) (lf 18143888236557) (lf 18143888236557)) (node (lf 8389091381) (lf 130852890460196) (lf 8389091381) (lf 8389091381)) (lf 140202833862815) (lf 140204578824415)) (node (node (lf 2214846489) (lf 1135043458626453624) (lf 2214846489) (lf 2214846489)) (node (lf 98530627489893313900199942) (lf 7231817312605183361044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9003074085041039229124) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 10737836064) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 46734814781461) (lf 13503584176538450182222)) (node (node (lf 7822230220957885309074) (lf 878304192388087836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098977826827436180) (lf 108861181181966) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8255168603) (lf 70926621122665)) (node (node (lf 51129237020685) (lf 900827140340645946) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592287) (lf 140750776959046) (lf 4362592287) (lf 4362592287)) (lf 70925010313297) (lf 70926889394241)) (node (node (lf 123705863938201) (lf 9371954881531346681884) (lf 123705863938201) (lf 123705863938201)) (node (lf 15638012103) (lf 8560289130689348747284) (lf 15638012103) (lf 15638012103)) (lf 131407143526599) (lf 3391797))) (node (node (node (lf 122891) (lf 3195245) (lf 122891) (lf 122891)) (node (lf 1941677) (lf 14898937907) (lf 1941677) (lf 1941677)) (lf 14832803989) (lf 2105577)) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 127553281785876) (lf 1368215) (lf 1368215)) (lf 68725718605853) (lf 16980599019)) (node (node (lf 990878240020267148) (lf 954873085252239432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 129757942218856) (lf 17114325151) (lf 17114325151)) (lf 1153045214564941984) (lf 3162371)) (node (node (lf 1351717) (lf 8412616112101741101100) (lf 1351717) (lf 1351717)) (node (lf 1794243) (lf 8707601881097975398432) (lf 1794243) (lf 1794243)) (lf 57731139051561) (lf 3375425))) (node (node (node (lf 113261375897743) (lf 3539315) (lf 113261375897743) (lf 113261375897743)) (node (lf 1958063) (lf 1112511164489383968) (lf 1958063) (lf 1958063)) (lf 14967038103) (lf 9224480056518695862450)) (node (node (lf 32437673631771) (lf 878300894926897196) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 107762877497376) (lf 12416622745) (lf 12416622745)) (lf 8265136760400524181660) (lf 139105067180253)) (node (node (lf 105014166282383) (lf 1026938375871692886) (lf 105014166282383) (lf 105014166282383)) (node (lf 1859779) (lf 8560027917512914272268) (lf 1859779) (lf 1859779)) (lf 57731139018789) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 9371846811632964010042) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931085) (lf 8707755023276515573828) (lf 13758931085) (lf 13758931085)) (lf 15638012073) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 9298167925027583557696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465223) (lf 990900775847329862) (lf 5436465223) (lf 5436465223)) (lf 8255299691)) (node (node (lf 5436088333) (lf 3449251) (lf 5436088333) (lf 5436088333)) (node (lf 131403384938639) (lf 107764152664132) (lf 131403384938639) (lf 131403384938639)) (lf 15101255881) (lf 8121131061)) (node (node (lf 85232590957989897410068490) (lf 1008913530458210348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 127554087092256) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 1153060609606975724)) (node (node (lf 105014032031887) (lf 1035951072684589152) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 1062926485121794060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474425541) (lf 3277077))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440740) (lf 9395658764) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1071978770998018190) (lf 13429788191944845393964)) (node (node (lf 83418980840616371656237074) (lf 878307490654584856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466515) (lf 120955675049996) (lf 1466515) (lf 1466515)) (lf 1008923978503880856) (lf 16443416757)) (node (node (lf 51129237069845) (lf 878304193998700596) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389140533) (lf 122058944790596) (lf 8389140533) (lf 8389140533)) (lf 9371954918371161194654) (lf 9445881518900173848766)) (node (node (lf 53328528777241) (lf 7084324429206577840156) (lf 53328528777241) (lf 53328528777241)) (node (lf 7896134315035445444742) (lf 738671708118220820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9003074085041038983332) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 128654538801314) (lf 16577232932) (lf 128654538801314) (lf 128654538801314)) (lf 12544308438262509879316) (lf 16040911023)) (node (node (lf 2080579607) (lf 1008913529384468508) (lf 2080579607) (lf 2080579607)) (node (lf 319511) (lf 129751902421006) (lf 319511) (lf 319511)) (lf 16846135515) (lf 13872528070710259417144)) (node (node (lf 121506840682651) (lf 1135014320964337722) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 15972810832) (lf 4228243487) (lf 4228243487)) (lf 12987084341976450596896) (lf 141304359002361)) (node (node (lf 8265006124671624773784) (lf 9371846796239801221150) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 876623) (lf 738675006653104154) (lf 876623) (lf 876623)) (lf 9076870068535266164902) (lf 3408183))) (node (node (node (lf 94568470126724) (lf 3162479) (lf 94568470126724) (lf 94568470126724)) (node (lf 15906218149) (lf 16577790056) (lf 15906218149) (lf 15906218149)) (lf 121510330671253) (lf 811091)) (node (node (lf 1261038683667218452) (lf 1144021518340046878) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639465) (lf 90170288537626) (lf 3825639465) (lf 3825639465)) (lf 105181121531399715726983244) (lf 17114816699)) (node (node (lf 52229017165839) (lf 1117002671837872200) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744801) (lf 140753461313646) (lf 141300197744801) (lf 141300197744801)) (lf 15772475619) (lf 3547567)) (node (node (lf 55528894341157) (lf 8412616113201252728878) (lf 55528894341157) (lf 55528894341157)) (node (lf 6241787981) (lf 882795692287361060) (lf 6241787981) (lf 6241787981)) (lf 15638257893) (lf 3178821)))) (node (node (node (node (lf 286727) (lf 3260753) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 8486511190180933402696) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 1071965570347958342) (lf 6375989319) (lf 6375989319)) (lf 16040943843)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 1433769) (lf 1112511167039520838) (lf 1433769) (lf 1433769)) (lf 16711868569) (lf 7852564565)) (node (node (lf 120409073901723) (lf 1135014320024813612) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 107763145932836) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 69825498701855) (lf 1153060609204256988)) (node (node (lf 7010483411371519295630) (lf 1035953271707844708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7822338331541218279556) (lf 8560027918612425900046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307766132933) (lf 3473689))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 1333122668064743460) (lf 9529876494) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 6107603027) (lf 15906676909)) (node (node (lf 99516339658901) (lf 1026927927625547800) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 130851279847436) (lf 101716973625493) (lf 101716973625493)) (lf 1117015867118911640) (lf 974951)) (node (node (lf 18143888187405) (lf 963877534721294388) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389042221) (lf 140750642741316) (lf 8389042221) (lf 8389042221)) (lf 1843297) (lf 70927023841377)) (node (node (lf 6509830169) (lf 7084360458003596869660) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 8707745989688981749780) (lf 1646665) (lf 1646665)) (lf 108203214782563847118798886) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 16577511494) (lf 1417261) (lf 1417261)) (lf 14295916741) (lf 9372022478413690945710)) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 87970862596116) (lf 1515671) (lf 1515671)) (lf 14967070875) (lf 16712016057)) (node (node (lf 88521223348365) (lf 963877535526600768) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 129757136912476) (lf 12953575583) (lf 12953575583)) (lf 17248821471) (lf 17249067233)) (node (node (lf 1335331) (lf 7379508371979579588652) (lf 1335331) (lf 1335331)) (node (lf 1695949) (lf 1044919782925271066) (lf 1695949) (lf 1695949)) (lf 57731273498697) (lf 3522871))) (node (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1360121175480778766) (lf 17181335680) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 12618104422856248672326) (lf 2007219)) (node (node (lf 10268893333) (lf 1008913530189774888) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 120956614574106) (lf 4362543129) (lf 4362543129)) (lf 105181121531399715324264476) (lf 8389615725)) (node (node (lf 86441664369572614550798350) (lf 1008922877850550356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1153027620231119008) (lf 8117234002149041668108) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 57731139264581) (lf 3244301)) (node (node (lf 88255274414894044227608580) (lf 8412616116499787612212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7315497029) (lf 999889283538616356) (lf 7315497029) (lf 7315497029)) (lf 15638257833) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8486529204579442917448) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 1062970465587003472) (lf 6375989263) (lf 6375989263)) (lf 2056427)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 1581225) (lf 78074720927756) (lf 1581225) (lf 1581225)) (lf 16711852233) (lf 16712114405)) (node (node (lf 981886983952621714) (lf 900827139535339566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389140539) (lf 122056797306916) (lf 8389140539) (lf 8389140539)) (lf 105785658228184424664121374) (lf 70927023595583)) (node (node (lf 8191210140627843072142) (lf 1117019164512288870) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 8707745986390446866446) (lf 1630279) (lf 1630279)) (lf 134706081079493) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (node (lf 15637749925) (lf 12013699092) (lf 15637749925) (lf 15637749925)) (lf 14430134419) (lf 1957999)) (node (node (lf 117110136283269) (lf 774704902311346204) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 87970459942926) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8255152219) (lf 2023655)) (node (node (lf 51129505521677) (lf 1135014320561684532) (lf 51129505521677) (lf 51129505521677)) (node (lf 11658900736126092673052) (lf 127556637229126) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 70925010329681) (lf 70927023611969)) (node (node (lf 123705863954589) (lf 9371810766343270563868) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874309) (lf 1071938082557263892) (lf 57729796874309) (lf 57729796874309)) (lf 128108608643271) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3228009) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 2023504) (lf 7315234829) (lf 7315234829)) (lf 117112149942421) (lf 2105583)) (node (node (lf 14429708439) (lf 900827138461597726) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 9932767252) (lf 1466519) (lf 1466519)) (lf 53332555817045) (lf 8523833435)) (node (node (lf 720662262378037388) (lf 1116999922857476160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325179) (lf 129757271130206) (lf 17114325179) (lf 17114325179)) (lf 15101304993) (lf 17249018081)) (node (node (lf 1351843) (lf 8486340038001930223660) (lf 1351843) (lf 1351843)) (node (lf 1695939) (lf 7231862355198526914592) (lf 1695939) (lf 1695939)) (lf 57731273269289) (lf 3309885))) (node (node (node (lf 95668115988614) (lf 3391859) (lf 95668115988614) (lf 95668115988614)) (node (lf 1433767) (lf 135800021450778) (lf 1433767) (lf 1433767)) (lf 14967038163) (lf 2056403)) (node (node (lf 12416393365) (lf 1135014319756378152) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 130852219371546) (lf 8120639513) (lf 8120639513)) (lf 139103322218653) (lf 8389566573)) (node (node (lf 122606352326811) (lf 1135023667417153620) (lf 122606352326811) (lf 122606352326811)) (node (lf 1614019) (lf 8117261023746805940236) (lf 1614019) (lf 1614019)) (lf 59930430971973) (lf 3162383)) (node (node (lf 125906229469349) (lf 9371954894725486215220) (lf 125906229469349) (lf 125906229469349)) (node (lf 7315496973) (lf 9445777891021384646692) (lf 7315496973) (lf 7315496973)) (lf 136904835899561) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9372062992111659581512) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 1062977062656868432) (lf 13893165199) (lf 13893165199)) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 46732801155093) (lf 46732801155093)) (node (lf 417811) (lf 90169349013516) (lf 417811) (lf 417811)) (lf 15101141145) (lf 16980549845)) (node (node (lf 2214830107) (lf 1035935128356700206) (lf 2214830107) (lf 2214830107)) (node (lf 8389091373) (lf 140748495257636) (lf 8389091373) (lf 8389091373)) (lf 140202699612319) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 1144050657881211000) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 693635711844433940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9003074085041039229092) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 12013797408) (lf 12550791341) (lf 12550791341)) (lf 51132995510293) (lf 13503516619794991923246)) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 9530114062) (lf 516153) (lf 516153)) (lf 6376087579) (lf 13872528070710259515496)) (node (node (lf 6241361941) (lf 954870335869190202) (lf 6241361941) (lf 6241361941)) (node (lf 8523358271) (lf 14764703824) (lf 8523358271) (lf 8523358271)) (lf 53332555735073) (lf 70926620958785)) (node (node (lf 123708011454621) (lf 9298185919634883772444) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012101) (lf 8707908119275567382548) (lf 15638012101) (lf 15638012101)) (lf 131407143297191) (lf 3473717))) (node (node (node (lf 221195) (lf 3244397) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 14899634270) (lf 11611185293) (lf 11611185293)) (lf 16443416773) (lf 140753462198504)) (node (node (lf 31338296188949) (lf 1026927928028200990) (lf 31338296188949) (lf 31338296188949)) (node (lf 2023575) (lf 129752305074196) (lf 2023575) (lf 2023575)) (lf 68725987057749) (lf 16980599003)) (node (node (lf 990879889489035404) (lf 963880284506996808) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 130857453863016) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3195139)) (node (node (lf 55528894275619) (lf 8486403088396713525292) (lf 55528894275619) (lf 55528894275619)) (node (lf 1925315) (lf 882793493264105504) (lf 1925315) (lf 1925315)) (lf 66527500509225) (lf 3440961))) (node (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 1112518861070893088) (lf 11745419407) (lf 11745419407)) (lf 14430036119) (lf 2007157)) (node (node (lf 85231410240267290920763402) (lf 878307491996762156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 108862389141536) (lf 16711622837) (lf 16711622837)) (lf 9298167940976811344028) (lf 141304224719069)) (node (node (lf 122606352326799) (lf 1117010368419266646) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 8707601870102859120652) (lf 1613893) (lf 1613893)) (lf 64328745918501) (lf 3522835)) (node (node (lf 8412526040113757855906) (lf 8412616123096857378880) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906611405) (lf 999906875724660804) (lf 15906611405) (lf 15906611405)) (lf 9150634525732254580904) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9371981922920320254016) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 999907975236288582) (lf 6376005711) (lf 6376005711)) (lf 15906726115)) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 1044942877702815812) (lf 131404458745999) (lf 131404458745999)) (lf 16711950551) (lf 8389566565)) (node (node (lf 102815008792731) (lf 1116987273641484332) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909018) (lf 129753110380576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69825498701915) (lf 1153060609606975708)) (node (node (lf 122606218076303) (lf 1117015865977405536) (lf 122606218076303) (lf 122606218076303)) (node (lf 97926681115943859833552900) (lf 8707908114877520871436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108474425509) (lf 3326229))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 1333122667058085924) (lf 12013633548) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 6510223433) (lf 110016824868412175078228012)) (node (node (lf 83418980840616371454885892) (lf 900827138058944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 122055186694156) (lf 1482805) (lf 1482805)) (lf 1117015867253227672) (lf 9298276040562678857908)) (node (node (lf 1946378253) (lf 878307492533633076) (lf 1946378253) (lf 1946378253)) (node (lf 4362444829) (lf 127556503011396) (lf 4362444829) (lf 4362444829)) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (node (lf 4362346525) (lf 8486276978811053899804) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 882786896194338836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892455) (lf 3375401))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 128655344124076) (lf 13154803780) (lf 128655344124076) (lf 128655344124076)) (lf 12544308434414017740820) (lf 17114718383)) (node (node (lf 5838675991) (lf 1026927927893983260) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 130851414065166) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 14832853147) (lf 16712114409)) (node (node (lf 86322065875085) (lf 1144021520219095098) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 17180917840) (lf 8523341871) (lf 8523341871)) (lf 15101321437) (lf 17249067261)) (node (node (lf 1008911880453079196) (lf 9298185920734395400222) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876611) (lf 882790194729222170) (lf 876611) (lf 876611)) (lf 9076870067985174806694) (lf 3424567))) (node (node (node (lf 112160656171140) (lf 3211631) (lf 112160656171140) (lf 112160656171140)) (node (lf 15906218125) (lf 15839158380) (lf 15906218125) (lf 15906218125)) (lf 134705007206549) (lf 111830139851395718072385586)) (node (node (lf 1261038684137005078) (lf 878307491728326696) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825639449) (lf 107762474844186) (lf 3825639449) (lf 3825639449)) (lf 105180088500219139439820828) (lf 16846119099)) (node (node (lf 17044242358287) (lf 1135017070347386952) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526433) (lf 8190993956846249820172) (lf 12953526433) (lf 12953526433)) (lf 15504007331) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 9371846805035894243374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315529805) (lf 8117450188125295378468) (lf 7315529805) (lf 7315529805)) (lf 136904835916005) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 9150593976835685220424) (lf 11342766243) (lf 11342766243)) (node (lf 7449731143) (lf 8781650087062056714310) (lf 7449731143) (lf 7449731143)) (lf 16846282987)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 1581231) (lf 135805524607056) (lf 1581231) (lf 1581231)) (lf 15101239497) (lf 7852564533)) (node (node (lf 981871590655615122) (lf 878300895061114926) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362559541) (lf 108862657576996) (lf 4362559541) (lf 4362559541)) (lf 69825364451415) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 1117018065000661092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412634141899923931268) (lf 8707601871202370748430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 134705812644037) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3293533) (lf 1409392645) (lf 1409392645)) (node (lf 11342766245) (lf 12013649934) (lf 11342766245) (lf 11342766245)) (lf 6107619411) (lf 16980484269)) (node (node (lf 117108525703317) (lf 1116999920173121560) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 140746884644876) (lf 134702591025317) (lf 134702591025317)) (lf 1794139) (lf 974935)) (node (node (lf 2214830101) (lf 1008913530995081268) (lf 2214830101) (lf 2214830101)) (node (lf 11658900736126495391788) (lf 13288210502) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 53332690051153) (lf 70927023841345)) (node (node (lf 53330676293657) (lf 8264952078723155656732) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 999880487445594132) (lf 44535120453701) (lf 44535120453701)) (lf 108203214755541699262988326) (lf 3506473))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 655411) (lf 3020201997) (lf 3020201997)) (lf 14295916693) (lf 16040960233)) (node (node (lf 10671546515) (lf 878294296917508126) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 90169885884436) (lf 2023609) (lf 2023609)) (lf 14698569883) (lf 9445854497302812360888)) (node (node (lf 121506840682645) (lf 1008913531800387648) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114341567) (lf 130856648556636) (lf 17114341567) (lf 17114341567)) (lf 15101321377) (lf 17249050873)) (node (node (lf 2617548835) (lf 8264952087519248678956) (lf 2617548835) (lf 2617548835)) (node (lf 1679555) (lf 1062934181703188506) (lf 1679555) (lf 1679555)) (lf 57731273498665) (lf 3440955))) (node (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 1360147564766552102) (lf 1112477078286237708) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 12618104422856248672278) (lf 2056439)) (node (node (lf 10805780631) (lf 1026927928699289640) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 122056126218266) (lf 8120705081) (lf 8120705081)) (lf 139103053766813) (lf 70926889492573)) (node (node (lf 88521357615255) (lf 1026937276360065108) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 5903651734897633214476) (lf 565315) (lf 565315)) (lf 57731139264549) (lf 3260685)) (node (node (lf 125906229436579) (lf 8486403092794760036404) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167947789) (lf 1044925280483409956) (lf 5167947789) (lf 5167947789)) (lf 16712016101) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 9150611991234194735176) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 1071977664975962192) (lf 7449731087) (lf 7449731087)) (lf 1941613)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 105564794618024) (lf 81373255860236) (lf 105564794618024) (lf 105564794618024)) (lf 14295834777) (lf 16712114389)) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 3959857197) (lf 127554355527716) (lf 3959857197) (lf 3959857197)) (lf 140202833862871) (lf 115457138711704186634616894)) (node (node (lf 8191210140077751713934) (lf 1135033563021803622) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687899719) (lf 8781650056275731136526) (lf 56630687899719) (lf 56630687899719)) (lf 130307497435301) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 12013748250) (lf 128105521160357) (lf 128105521160357)) (lf 8043744303020015894674) (lf 69826438324327)) (node (node (lf 6641530511650192507012) (lf 878296495806578716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 90169483231246) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6241869851) (lf 2023639)) (node (node (lf 6241394717) (lf 1144021519816441908) (lf 6241394717) (lf 6241394717)) (node (lf 4362592315) (lf 129755660517446) (lf 4362592315) (lf 4362592315)) (lf 53332689952801) (lf 70926889590881)) (node (node (lf 123705863954585) (lf 9371846795140289593372) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512069) (lf 8191345242015231868948) (lf 13490512069) (lf 13490512069)) (lf 131407277777095) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 1417381) (lf 14765416540) (lf 1417381) (lf 1417381)) (lf 14832804037) (lf 1941737)) (node (node (lf 14429642887) (lf 954870333990141982) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 120956211920916) (lf 1564823) (lf 1564823)) (lf 68725718605909) (lf 8523833403)) (node (node (lf 990879889489084564) (lf 1135014321366990912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819226783) (lf 130856782774366) (lf 12819226783) (lf 12819226783)) (lf 141302345474209) (lf 17249018049)) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 1794255) (lf 738678305187987488) (lf 1794255) (lf 1794255)) (lf 66527500738633) (lf 3326269))) (node (node (node (lf 113260302033030) (lf 3424627) (lf 113260302033030) (lf 113260302033030)) (node (lf 1564847) (lf 1112496870838009888) (lf 1564847) (lf 1564847)) (lf 14430134471) (lf 2056371)) (node (node (lf 12416458905) (lf 1144021519011135528) (lf 12416458905) (lf 12416458905)) (node (lf 12953526453) (lf 140747824168986) (lf 12953526453) (lf 12953526453)) (lf 139103053717661) (lf 8389501021)) (node (node (lf 88521357582479) (lf 1144030866671910996) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 7231844329804901122060) (lf 1630403) (lf 1630403)) (lf 59930430971941) (lf 3211535)) (node (node (lf 125906229502117) (lf 9298185932829023305780) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832738501) (lf 8117459212916736180292) (lf 14832738501) (lf 14832738501)) (lf 16712016073) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 9372081006510169096264) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 1153051255569743952) (lf 16040845519) (lf 16040845519)) (lf 13429788191944845590604)) (node (node (lf 46732801187861) (lf 878296495538143256) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 107761535320076) (lf 1482931) (lf 1482931)) (lf 16711950489) (lf 16980549813)) (node (node (lf 51129505521691) (lf 1116999921649516590) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389091357) (lf 108864805060676) (lf 8389091357) (lf 8389091357)) (lf 140202699579551) (lf 9445881521099734106334)) (node (node (lf 4362346527) (lf 1144052856904466556) (lf 4362346527) (lf 4362346527)) (node (lf 98531217821735768159698950) (lf 8117261028144852451348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8707908163813707907236) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 12550774947) (lf 10738393120) (lf 12550774947) (lf 12550774947)) (lf 64327135043605) (lf 13503584176538449985582)) (node (node (lf 7822230220957683957892) (lf 900827138327379996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466983) (lf 120955809267726) (lf 466983) (lf 466983)) (lf 104576584825608357357961242) (lf 113643749955258445950943288)) (node (node (lf 6241361933) (lf 1008913531397734458) (lf 6241361933) (lf 6241361933)) (node (lf 4228341807) (lf 14898937936) (lf 4228341807) (lf 4228341807)) (lf 70925010313249) (lf 14167680482238421467232)) (node (node (lf 123708011454617) (lf 9372080982320913285148) (lf 123708011454617) (lf 123708011454617)) (node (lf 127556839325892) (lf 8781695095570539806740) (lf 127556839325892) (lf 127556839325892)) (lf 9076870068535266394310) (lf 3506485))) (node (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 14899142750) (lf 15906218149) (lf 15906218149)) (lf 14295802005) (lf 958563)) (node (node (lf 10330428900450345598996) (lf 1116999920575774750) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 130851816718356) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332555767837) (lf 16980598971)) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 8657575969) (lf 140753058660456) (lf 8657575969) (lf 8657575969)) (lf 106993846205060452603936802) (lf 3227907)) (node (node (lf 29140078370853) (lf 9371846803936382615596) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925339) (lf 8707745996286051516448) (lf 1925339) (lf 1925339)) (lf 13282196222757368004680) (lf 3473729))) (node (node (node (lf 2214715405) (lf 3375481) (lf 2214715405) (lf 2214715405)) (node (lf 12819226767) (lf 882803944261713956) (lf 12819226767) (lf 12819226767)) (lf 9076798001593970114710) (lf 8389599349)) (node (node (lf 85232590831888008332066826) (lf 900827139401121836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 10738073632) (lf 16711688377) (lf 16711688377)) (lf 9298167940976811278492) (lf 141304224653533)) (node (node (lf 122608365609119) (lf 1135024766928781398) (lf 122608365609119) (lf 122608365609119)) (node (lf 55531042054213) (lf 8117450174931155845132) (lf 55531042054213) (lf 55531042054213)) (lf 59930162274341) (lf 3178773)) (node (node (lf 8412490009117514285188) (lf 8486403099391829803072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832738445) (lf 1044942872669454404) (lf 14832738445) (lf 14832738445)) (lf 1925227) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p25095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ae02283f708c616641c94d698aaa343260dc4c51835359e1bb83b719d134361fb8d0c9acb155463180f308b60d9c0e18ce500a209f403c8d63879a0f5c27d4d6182e21c340e3801f01260d8c1b3807504fa0b7a437c83b10dd357e2c2858f0cf535761fb837508ae0e4a6adc25704f207541218c6107b218546acc30d00f5355e388863e99f3108c67c4d4b87fe352a6aac1cd1a09354e300863e9aa30e146a7cc4b0c4535361ff81511a9709640354d4986ea0fdc22b8045071930c6308827b04891f1637b84e8840b0b1c3338c310f8907f6102801b03f90a16028828500f1351e34d870a9a8b060416f4c1b898619ea606cc0d081a103c60d47cd858e1f8c3e64d438d9212b23cac88f0f2933de3098cf6978713340c38bc28ed7223c3b54d4186f20f82697c375008a0e3a611c2a11845300e4a789590e622552416c82d10da1faa5e1cd2f021d2ef60b88d068dc71b8c3914b798dee18925bacbbd087a300a186c2a106a60c325b7cb6f0266047409b8b7496df2de409f812b16dd2de65bc8127178534fe339860f0b86193269ec53f09d134ee150830c9a73185433d4d3784ba34d60ea82489a67021c06d80a09a17151c68546cb8d961d6243ac8750ccd34c601081fe9a5f007c03b4c0f8506184460747a190821e823e8cc2d0fa134b62738d2b905220223c0c88f0f011e0e43e87829a53220c41e47938f2622343f2481f910a207a693c37b0c260f82692c6150c2619ea66ac4c119a9348e1f0860d8c1e183433d4c0f8496008403e4c0d90e630342098c0690e710242038c0e902721cc4094d0382ea340a690c14f09f5347e266811099ef076412545518aa233da335c66b0ce61c2a62cc3f718b134761f08d1b86f619ea68cc61107c1345e0ea81fa9a1f050c68780669a2b30b442c4d138a6213a2688c2ad0179343e1e8810e8fa721b43e947738fb21dca686c45709f5342e22d84fa9053223c4144d098d3a1c12683c08f0e193416308824a9a0713340874d0187fe05440334cff8d6e1acc2954cfd8d6e1acc2904cfb85a619e42e0485790ae0e1267cc28100f11e66436879899ef1c642934cf58d9612aa679c1d503fd33c6079845f011e010c05c4cef8c4a2184417436986ca0da416f4ced854a0a8c0154c2b98561892675c5b707720e9a674c04307ee11941c64ce787fa182c1f04ce582ee05ec16f4ce384163082670c3f5005e018c615862290c320ec4304529808a0e42292c52907ae149266fc3d907be148a643c6b306aa321a391c6b30e45337636f870499b70a7c05682fb056d336607981ca99af0b34165819699ab152c27f4805900a0f2a669c7e71011334621c84f890b7223c42d4ccd8bf23332667c2cd05960632449c8951125333635883010d9d332e25e816901fd1f9e44787e699931fc442c4cc781fe3316616876899871dcc3ec87ee998320cc4468806997f2a7c65ec081157132ee0948b9a99732e4c0408bfe8bdb17b4109c2130b8532de5d08b6b02362e6a238c0cb085611c263fc6b1060231fa16bc6b30a2e1c8c16b847e8beb1ac42fa86ce996b112c33d4cb381e602da658c6b106021a4c2fc86ce995f17e46474c958d363252656c0b109f532963548683184a1b0c40dcca5103530be1638c2f0f4d1f0609e8b748ecb1d943e04cab8d661b6438f4ca99122204a653cc9f01c91f0e16386c30f86329644a887e99370bcc3548c9a8f5b21c43d64ca38c5e1c22650c7dd110722144414c9f8ec6222215dc29f0575327636c8704993708ac3618c998f5a21c44434c97853e0bdc15b4c958c561c12649c08518ed064e1ad818c831f063c16b81928fc31d943f04c9181022b52428c87110a1323e358869905fa1b3a439c8910f151d9e3b388730ccd1eee3dd878a991b02740f18ace991715842e14c898baa0e5c59a47bb91221eea643c6e50e4532163b387c3058d1eae3ee88850f55213644a884c99072b6c56883b115a532061638c2f0f1131fe34986ce98fb19dc16f4c7b85e208ac0738c798f5a21c43c64c7781022ad23c7c3af14951d8e3b1878e98eb2c441d78b0c98e70a8435986e50cf50ad614f82b485730a7c15c4c71954e02045604c6f872e2c7a636c895103531ae36c872098d3020455d4c6795462a7c1d78aa098cb182c6304c638aaa03cc0a781ca98c307541224c5f8fd61e1643687848e1b131c08742b3853e0aca384c70d0cd21c2262ec6730b39316e19c8361058e30bc3ed45a58d6a08542b385c08b3f167c33585a498b3053c23284fa98af023c0874c55807e019a629c6a10b3531460a68c4f8076019a626c4790749215e3f685e10ec31d8442b426984d2100401e8068989721743f4c87d0fd111ce357847298930ffc01d815300cd1ed616387b5110a1f1a1d3c377074d311e01f83fb00d1311613180688f6f21c43db4c4384261712620c2170ac2170261fc3ed0aea188a61ec4e918771dbc61cc86d105930de1b783ed0afe00e41c24c3580720dbc1c281eb0fda1e9641d87a498671bdc31344d789ae189a618c89110e91fc644687f0985f22543e1474986b61b643a44775911a1dd2616c88d0f2530ae430883b0ee130a63b687a390fa1e8a613c5770c4520fe420883e984b10ac23747498d66146c3a4872298470d54372830c8473085c2e34231847208c416f4c218aba16b235ec6a90d79) (q (ReplayFast.packedGroup 6 0x19ea71cc3bb111d192626084790a8e0eac32485209c6f0ddc1dd88709c6b02247084e338dca0d543904e3186a6044a6e7c0371b9d134626884cf1c5f16242ca867a9c5b30e41e54e2b84b201a2714c4571c4f0edc1c64e2582963152711c5930401388601f83fb1889387e2a384f89c3b1dcc0314deb8c02188a68ec6fb1bd6347270dc69b0b39386620987c69c2f0bec15b4ded9bda018a6d9c5331b6538560a4808f0225384e1c6838f0b0a11320f7c1ef005538460b18e0f897a03fa706c55309f1344607a8d109c17014416f4d45881e31320c2c1851a89205e40b87fe902b211440a481d885611bc2228ca9103938260218e0787f2117c1c64e05990a1e9c11540ed81ea03b416f4e038f9a208a700c041056922460a488909bff015c16f4dfd88ea10da670c1d519c137ee1fe870108ce14020ecc1d90ad137e6697867a911f106c44745b98802099c03543a98b720ea26fbc7830f2d21e60b488789beb09d41224df38dbe0c326f8c45b017537be2ab84fe8733103c2d483989bdb330c1c24deb8c12181c33d4de98d460aea6f3c089024221d26f2c6590e0d378e60d867b0c120f826f0c37507f20f826edc5551bb536b62078dac9bbf1344185811281830fe40604d2f812210da060c5971a5d02ee060801901753776305825b0489376e029841d111a01e413e8ce506ce03dc0e54d418e021bec60d8d410cf537660b88d7c9b2b04846ca4dd784c201a26e7c3eb1b9d10ce21984cb0cf5375620e80789ba70ec46e8c57b0709373e21e83829b9b0be415b4dcb84ce311a6e4c0450b2e0e4a6e3c3550dca1c9a6e2c5610b81370e03b804f05bd370622f83929b7f34ec33486730dbe36c26dec6570b4136ee3cc83ca9b63195c6d84db984f231926dbc4bd100a1e7407f445d8c12181c226c44d08ba19ea6dac4b7020536ce25884e69b6316843194dad8af60ec46d64daf8fe21f926d6c3850b521f943f8839c9b570d4469d4da98212133c26882491b4f076433d4da587f21654319869d0725368e05982b69b4318cc34e87069b3f130420c8ce69b1f363c6cd4d85806e361238cc7190a4136760798d438ab2350a6cdc089024a03fa6ccc6e70619365e16f80d3819e034c0154d95811203fa6c9c03b00c9364612c8d8d0036019230cc43d006e0fc43cb8c2d0fd2209c6a8861909d5363e3c98d509b1b096461845b78b6e0e8a6c5c4790745362618282489b0f0734182824a9b0700f46c14d858c46312c6a84d8384ba01926c0c25900c931561fd8c549aff09646234d7d8282315a0e9c1d3005535ee25b81009af304ec01780629aef010c1c94d6f828222426b5c01b048916662c585990cf5154626685509aa310f41c34d3f8d2a179c2b0859c99d701046b74ce184ae07fa44bcc2d096e338407f475d8eba225a671cc2d096e040c670c0110f8d332e25b8cc78112040a626c5a90739309643787f68eb31c2c3ac4c2187ee010c2328392981f12f443c40eb81d603c416f4c0d88360e925e1c281084601ea5dec3d90489226620e805300f92256010824a9123023c05c488f8b6e0e9a446c41d00a601da442c423181d215e1b7885690fb19bc69f487b80b2338243cc02f198d21de12b8d768aa3107c2a844718d5e11c243ac05d199521ce3568ce290e3106462648658d5a30822d7c6ad0b5d16c635685b08b5b1ab42d6438386de0e0a1c3c36f070d0e061b78380870b0dbc1c2430785360c1a236c6af08d911be357846e90ab1abc61246c18d521b02362c6a90d891afe35486be8d871aa436147178d561c5a1cfc371073d041602e810481fb017407e410380ba040a080c05d02010e661b88398873b0dc41ce40ff80ba03fa155c299055501ce02d807287370dc41cd406380b2018a424c141177921064208c0c908f10845e14841880a21ca3f1c41b19d5022e3f1808a8f631f8c3d847918fc61e423fec8850ff91d76442875c8fb3221442347d78fb21f5a3cec7d90f391e1e3ec87868ef71f643bd47cb911e1f2a00ac88f002920864208820902f210440b484590e22122421c89110e920ee44888448f6722543d94833907622623eac83b0fa91d7e43e875e904b21f442a47f590fa1fd23e3c88d0f8d1d6e446875a900722344324801911a20ca333c87b0ccd1ffe43c86668ffb21dc333455f9086157a25fc825097d0f2e40083ca8ff71ffc1e547cb8ffa0f2a3e4c80307951f1e3fd83ca858f1f2c163477d8f920b1a3aec7c7058d022e3be808a802b1d7400a475f8ebe00523adc75b002931ae1f68d5084271ad410945ed8d6a17b22fac6b318d50c0618085f48a530dd42944c8b8d6a322a620c6b51881310e35a8c4287570ddc1d543a386ee0e8a38fc6b30e3d1c9e35987268e431acc390443786f210da367c6b10d9d0e361ba838c8e4b1acc39242b7853e0ada2e1c6b50b8508e635a82388b8f1ad42e345bf8d6a16fa2e0c6b50b81171635a85c487530ddc1d443a586ee0e922b4c37b0ad10e2e1ba838a87270dd41c9439186ea0e421c7c375071d11fe35b847e99f70dd46b5428588460a12338c67119f533a61ba8ce899631d3c6584c6584be31926bbc27902e201ec1ec8c609aeb014c20e8d7384f201e2436c51510d620de4368836998f01640908089198e018a11fc025047e044a6b8c25718c135be16f80f1055a02da6b6c23503fd) (ReplayFast.packedGroup 6 0x3df61fe84fa8b6f11e41dd85b69c73014c71c4f7b80a638da68dc3791a3538d608c8e349ef318441234f7780a639ba7bac371096210343e34f738a361c8a6e0c0431b8139f62668e7c9ee316347904f6f898e05146b44f6d8b1a0e3a6e4c3f91b9138a61fb8e289b3304346cc44a588f2129270cc4b11c313dae1d98d4490fb21f469d4f238a5e3b944138f2283a70ddc02b81d29ed316841fc859c9d5711ec2914e1784f63aaa058c6a50162385a7b3c6810bb20bcc35f4f6588b60ada286c3430a193d8e06a81969ec3126405b4f5f818e038a7aec2f71eb71a7c15a4f198d0a3c627acc3590e4930a661481ea9eaf152c0e242b985f21a8c0fa82b88a1b1b5c28687169eab0d341b647ab85d61eac1124f5385fa0ada7a8c2fd0d320ad27a7c6a50166325a7a6c3f500c5343e0b881431a1e019c00f83cd00ed3b7e1bb8ede9e971074029888d074a057c23585129e930bec1594d8b8832362a7a3c4791e253d1618482428a070f942814f43809235127a0c4090a763cfe3798e911a5613a279ec2811ba93cee12780629ce739cc2144bbd84b22ef279cc69919b53cde06d81c494031cd45004d31802e34c279ac0210b4a0e9a799c5610b7d05be25b8161020103fe00580fe8127024c0b7810e9e630be4159488f80a6223a2f1c6b9191e178c2ef821d0ad607f2797c6f70c0230aa796c40907c6373c6698e909e57020c562422385e2088a72cc29b06821f326b5c20b0b5f15742d74d3584be34d25dec2791ad601a400b801b177a01e26b5c279079a0f4c6b58e589e53096462384010c1601a400d8dbf848a092413b8dbe9e4f12dc08f80fe9e4b04dc2998f2389620fc43e2438387de00cc1c14f21877a115c5cc4ee188d63b8278fc6eb0c3d3c760ea824286d301dc0e4804f00a20da278dc7ed10c2187a750c5e518813a3e0b8888c9cdf0ddc1db88708a9313042a48e6e8cc30ff474744498982339a221c4490cc2110a160c2e71d4103a6065885481c303a416080e09e330ba436043a980ae0ea26ffc0551bfd380605d808f0d320bf470080b89e2f0fec1c64f1591161b0a789c4c108321482788c03f07253c3e012801b01793c361128f0b99321b0a784c5d70d853c1e21584448f7b1ef41554f058bb2326a102c55d04093c0e029841d074916de20d85b69e030fdc1c94eff8aaa072a768c4111da13bf6044887497330fdc1c54b958d061b025c7c4f10d3a1c0a5c6c51b06b61c925c5cb9517162e342ba8b8e972b2e542bd857f17312e565ca857717253bee2cc8cc5808a0e4a3efc089005e040c66280628c531edc3ef46218c420f0c3144ef994c60ed45234ef79dd22c822d9c5850b66076277ac79910193bce1f68575076a0e12778ccc300c53a9e35b86b1094d0346068802a970f3a7c75381c896f72dec2bf8b869ddf0d5c1a98d048ecb1d943334c5b8412316a776c049082201ca775c3b1165d3ba61da83b3163d2e465fe816917213aee01b8eba94ff15d42bb8a7e9dcf006400b80d8874311fc1d084ac9dcb180420487c69dc715ac1c84ee182be148a76fc05310e13b7609484b701fd140e25884070f9513f627e83d10a053b6e184830b0e413b6636f8e9e9daf30e42764ed58e221452769c01900cd30ae1fa8c2b00c51c360a2870c9da301241cd4ecf899a05d42914ecd851a0912765c6cf09553b2666580a7063613aa763c6f709d5366e25b8d9a9d8b182c1244ec3905a13aa760c79d10613afe3b4806281e303c41b381ca9d7b0e0c41684e69d770f8c1c14eb9804a0922120c017003e131c0a583e1022609040364eb785561eec0724eb583f607fc2f78c8e9d67177464d47ab8f560d8236ec6db0dba0f82703c043076e381a758c5cb10c90a1e143817b00f53abe1ba83f707c13ab61ff815109f53aae3088d709d531a143614ea7869234ea752c1bd06d937560298dd49d471d1c1ac86470be93a8604e80e29d3f041c1864d138962344a74ec4c1083e0f826b6c04503aa164c6b64e9b98361bec27c4e6d808a39b23fdc3710ff53a6629784289ab721dc6ad4e978dbe092274ac25703aa0f7c26384c518c236ac1244e9384c601b2748c53b08513a3e2a98e6e9d1b1bac27c4e8b89f6140c25786eb0f8e3a2642c8624988b00f46224e3199be14841ad87208f7b1eb43de4c579c62315a743c17d039135960a78d649ac305146b04e85828a131c27d4e8387be13ea740c4cd028e315a73fc4c7022503de07b80ef05bd1c6620f871889cb0f2c61c84e49cfb05040ba8c569cf710840be80769cf309ac03d4e7782ea071a73ac36b039539ce3e388068ff7351430087fa9ce310dc7174e6f8dfe13e2736c5971ab939ae26784369cd310a43fa880a9ccf34ac2764db7811236da732c17d1785398e2a484fe9a470ddc6914c6b86de31aa725c6a31c95398601d8d809cbf1bac3194e5d8dbe34ea72dc45f077a0e326ebc4011bad396612c8e588313062403b4e5984f201a403c83d30042091272bc4cb0c2a0f8272ac8610f91394e26583e09ca300e42bf83868ff71fd43fd4e4f88fa0e92726c03b028e019a685c4c102a6342a725c1f7056939260a38c549c4f117c7134d238836348a723c6ef0a7e13b2635c57518d5391626084791c820f84721c5650755390623c8e370b820eaa71fc3ed070538f640088269c7713fc27d869d0db6))) (q (ReplayFast.packedGroup 6 0x1fa461b8b1099872b546618b3c817730fc70b80bb00660204833cb3d1dca2d1205dcc3f070e419c61f83870c2e41ac0798041029e116c81290470176009415887050db61b7c836c257049141ae019808120d3416c8328ad4a0cf02045a350638c02419261fcc3f20b20e1c61f8ac9156e1bc47fac57f1fea30da61fc255187e0e1c831506582721bc4615506380662b2437890131c2e418a809cc2b02722ac261fc04101e630fc70b901320c7180456350138de200cc1f790530c4a404c55950618afe417e378862099e70104679505d8272018a809cd6f202621726bec4c702e7024c0a78041098e35f40478172a0a71bc40938c2a99b3202442d9002987f2b241c3c65b06d6414c61f865516822c445a282530c020e1a61fd0530cb60dac5a0905b04aa0e1e2ba855900660fbc61f885d10c633643f48773070e2cf266cc03307de217443187e90ee635440318cd915a90e1e1c380630872045c63184fd15aa1bac31388630272387282dc6011c2e2d1282bcdff10e1336608b8cd8a0a7020432d90570caa414c82cc253156d415e32d8e1704aa414a82ac3b51585414e0198ac30aea0ed47f08ac689b701643f687e50fde21843e387730c4e136c0314ef1827e3bc2772c13f1dc9414623c84190a45404e3f49012a09f164434f81fc9f9315fc3134cb588b232d269ec6ef1a7934e60a48fc899ef092c67b8d38a09b334c7d24ebf824240d475f504b86ba045c0e050498c0230fa088c14502213b1e21e84b11d8d411e2aa845b09f94116207860114a22954401900f095e18fc59f8e19206a2cf457590438aaa358231fc42102fa153c31f8f9aa083053c27e4f5d81e615540a784fd038a3d7405d43038d9a0c0a812c0f308b6409207ac6cd01ea0c0a688c0411a2110362068fa097df15fc2ba8beea07f181425d87c69dcf11ec773503d8d36168a817c409205d40ee30a8244a0730bdc16f503788d6128a7bfc6cd0955363e25b8d8e9a1f3dfc687503588263e82819c461056202f2818d02d1d82366a817c6010c793dfe00b801902e2050c7bf502d896e10f409284e6a057092437281d2a0531adc3598524a04f16a42f05025829e02e2811c6f7025613a2810c5f1077d3a662038e98a03f05c438645078a0e10a280ec0b1056e1a7c27e501b8d6212aa80ccf5b0175405e1f68385202b312c3135013887238fa808c56b0405403e300840f0f8d1f2e300840f0f95402e1a78724889f113c8054ed79b9e10f40988ed70fd540362de83aaa0170244264500982be1452324c3770c911c6623a8718a00f1bf427c463f8c7e149a7fbc05d1fed40162978b029cc7130473150038c02189231fc70f04d618fa800c03d04ba33ca7ffc11f020519263248e9c9ffb011c03c4ffb87b201e2427c843109e21ca7fcc52d08513fde25b8ea49f9b3f342144ff59faa1fb26dbc05d1b6d2f662bf857517b13fce2bf8fe09fe312dc75288589fdf0a7c15182009e6307c47984fed8f2e1e0c0504feb807237427f4c46b00020e6a7f3c42100f13f963008fa082171fc46a240cf819e042a7f1c1851a0d3f863008d4e9fbf101c29b84289fbb0ebc5264fb9883a3ee27edc18700f53f661bf84ea9faf1f4c42f86208faf180419a86250fae218a7eac8610c4135561828d549fa70a9c0534fd1801e029a7e7c6c90aa6036c2564fcd9d4a201a7e5c14b1f93131c2804fc78c0236ea7e2c8610c4d36ee02e84bd1b7638d2677cf250dee33ba7e1c08f028e02e2088c4c702213e8602e8fa082170d4c08581909c2b3854775ceeb168138561da83af166907e62638e1483df07e40f74fc1853e0a8c1014f9782ba3e5c0ac4fbf9876018a0c4c04f03113ef625b812909d13eee59d853516653ee635a86b700a60eaa7dbc12702722b2a7dac27f02f601d27d9c4b709622bba7d8c409080a2ce27d7c52f0a762d627d6c405080e2cca661cdcf198635e27d5cb0b0a762c027d4c3af15f9378e1fe8de29f4f2d2476f8b309f4b10242144fa395aa2bac71a8b3e9f4312f43e34f9f8c1609e41234f9d854a0a840894dab8842061c03b4ceb83aa074e1248dab048905ce0b981d319d53e6e210817d00f53e6600e802903f53e5e04781149f2b0f341ec8632856b1a8c15a4f2f8cd219cc2d04dc399ca370a794c6b701aa0b7a784c12101f9355e2098d569dcb09547974c5b85d6316a75bc2e71d6d384e1de8e129b530f7c6d44d8f806e363a6c2c3f11b09338e02e8ce2912f017444b4ea984d23ca2120c3ff048121e625e88788fbf04843ef4ea587ce3b92748c4091d2136b601c8dac9c83106472046498832192230cc3c90c3105be08f816e9ba71a04784455f85ee3a921b9c0391ba50a761b9855e81170a740454d51806e35426b5c5cf1ad516ce30985b29adb095c6b64e5b8086396a728c3ed1ca137f61748ea8850f108c14344c9899237f2685c3ff1a15389e0218e269af30fcc6bc455182ea1542665c125199521ce2e788729a9f0fb46a783849a6b182c69a4f17807e3c5a788c3fb1e21076630981d89f271a7c66d43018d2a0c027c8c3b11a89367e1bb8d9e8a2712c42894cc1998214527c7c5311da93e36351859a90e30ddc4384f8b82e60d8c0e34f898a9613ea683c1491a0d387e2608e1e9f0f0f8c2048dd31f0b334c2144f8388320f827c0c3af186d3dfe08783d700ed) (q (ReplayFast.packedGroup 6 0x1e457e8047189922660428b049093094c05d808515f1033e05d8033142e2bfc12a8bcb1622033c83481818cb62d1a067ca1710922a4c0678899165e02ec57f825517962c4482d8a89167e00cc1f7805906de04cc0318769081a3dd45758d071679033e5498a1701762bfc12a8bcb16222a2401983ef019e330c56a812d00c61da43b68c2d0fd23e8c71f8439098e095c6b881d5048641a41e98107168e154c27d40cf9526285c05d8aff04aa2f2c58882351512294452a88490082095c6b881d5048633840fd83dd0c2a0d4c69d80cf03de0ab40c08e0a979700cc1f78c370fde1dcc5e4c13300c52a264248421152601ec5498a17109202ec57f825515122c440c5818704ae35c40ea82430c2a34ea549c27910912a2601983ef186e1fbc3b98063022e046c4238aea942f021432980bb1612212401982551fc215ac2bf8af913fb08d412b82791ae234c47fd49c98de20d7c19a4849939221224f6c0851615276e0408ac8939302ec6494849817609ce55e817380fe2bfa05dc0bb109237541398e15017621246ea827302e6196c3d947db80420f6412547b3968e0ebc59d427384e619541398e17017605cc13990670f660a046ea837d077e18d403781990c2e167c5fa89db13ca18a61488293139218a44fe47b38ca609ce5498bc906fa02ec4248dd5077e2a240b9806f0332185c2cf8bf316ca27941b589fd067218a44e48c43142a083413987b30fb60d8417182ef13da3d4450b46298672082417582730c520d825e4c1731512196c5b24a899512095405d8d5b00662ec68278fe0951302ec6ad817304aa2a22548c57f14852a2e09f812717952a2630080330cb6353c2bf8b1c950718046354a5d867a1eaa424c279017505ce4248a5d02e602ec6ba8eea909305cc52e82551092385c01983ef17de0e143f6886117de417a424ca5d10922d12532c5ff210121260b98a5d04aa02ec01986011fc215d46ba8c09081e4214609906520a62ec44248bcc94bb05cc05d8a5d075e0ed46ba8b3494bb09545418e1714ca05cc05d803307de29ac5ae827f18d63bcc5ab83c514b92a0e12a817301760df454182811baa3e6c1df8fad10812a0e0b986170e521972532c173017600cc1f7836f0c021024635908514c629945a5827f0aaa35945a98d6115b63afc5784a818c6a197252eccd320ed210601983ef0c2e0df42cf904f070a276c3f687e90526218440589fd0c421cec21441898de2400a0b9c173031218fe3298b44831305cc42080bb1aea0ebc3298b3882e72a4c3008841017600cc1f7805906de09540c4863f167e05cc540857f0c46216440190351aae09ac6ea904515162a245e49043180918fe528827f9f3609fc2a7817d205239ec02884211521062630080bb00660fbc1d7818902e618fc42c87691bd6018c2bf8117161e29145218ddb162518fe1d7836f100640d46ab826b1baa3f745988a4b20862ba20c4c409075e18041d680bb00660fbc02c836f03123e9c37790031856216442e88031d4a1fa425784d90c7e394458a41898c0202ec0198555031229745308d6520f506261d78e7b1ef610847cd818900a23f74525827f05be03dc54148418176356c4204bb585e63c32549cd5b01752a4607b8dc315070d9c743484190821bbc12a8ff50176210412a90830ca62c6a420c65315062fac8459087017600cc1f78841163630dc3f787e90ee6202c0318b5720ee305c5488a930aaa35946b08bb502422f425f5c0bb04a6419c58d4a83a10e02ec01983ef06de18d4300908b108209547f0857f162a2a0483b8a451626290c40385551ac240d45724a8197d62a0454185551aca35845d28ebf1789422e05d908984f23e6a843cd7501754216377803307de01641b78601200630ac42c885d0f8e1fa426c8e3e989715ac1c28c4b20e1420e377803307de01641b786011fc2400c2bf8c2b10b2218408b81291c32203c58a8e91108e2f12840c2791ae141ee8328ad8a0ef14d42145067849a33e40108c3097eb15fc2ba8bf4a0ab05d482850138afe188a5f9c57f0aea2fca6c2c57f1b09380620a87c682e7104c83b40bb82e6385c05d4387991e080205dc0bb070e2d1c05d8e0117de095401983ef0de21884431877300c604e409f901315aa2cf41b38c62a02704e409f8ad520322cf205dce010102415405d4e018ca605ce0b98b45017605cc12a83ad070e38020b9d07f01760ebc8338255070e00cc1f7836f0102180402c8abb146628bc83d90031856216408b8ea5095e3b940939013157e05cc559507b8de22b22833d07b168a41ec1c380bb04aa0eb4700c0330c022d1c83386f120ca414c2aa8c2b15aa2bac08b80f308b6380283dd07b20ff0204563507b81760e1c12a83ad00660fbc02c836f0c0241f42bf8deb10b221744318ea50fd21dcc7288063010210e408b84d900662b2455f86f120a6404c2aa907b156541f60408ab6a0f703cc700ce01095941e60bf8522a0ef1bbc30083ef00b20dbc29884b11c32139442c837f20e107662c385b503b141d65328a6305bd41ce1178275052d411e0a79046a0e3180430f506b81022d02827c57f0aea2c5a778d04f0e0930fe78d83848177095461f80bb20d60204778906f98c60d9c80c4ef180660fbc5888b3d1de230da80cc0f3029e116c80c9046a0d7020456a808100660fbc09c80630eda) (ReplayFast.packedGroup 6 0x398a408c743001e0ebc32b8aab04a23c223ebca9b0e87021400783af07c600e41be8395159a1d0c1df8b050af636b42d48f871fd6002c29687ed0fca1fac3b087f10f0a177c1cc86b908d612ac25180db0872376c0514743875e033c37ac657160d003e00784d796222be40428a9c82bb15ac78f40dd87ca3a42043c12f055209443788fd6801f135c043800f02ba03745668a9b16020fa46be8d790ed6202432b8b0507663a4435dc659161515263058de081bb003c04280dc83372a9c3878a990842061c29540dd954a0f9429e8a97026200d45148a250552195c55483b31f4a2024407880710521e0441987f11a8a0e64005804d00963c3405380dd0cb22abc3798bef06be1d0442a87131c05057626b8087001e057422b858d152e00d454d8375055215241e083c3152e2a6c0cd8449154d066e55483b30b52103c32c8aaf0e2221b431d819b10ce21a43c087f51e8a3c322a4c12f08ae163455483b307f218d42a48809101e201c3c0879510de20cc3f88d450732002c23580a70d762a9c21084c10a8e387c6f086610df638c235dc3b30fe20e642158d45001216a45148a2509a6103c1b885371c6a40fc54c84c70cc22abc1af87110e8618ec35d8603102e11022a4cfa51fbe15045538549155d057626984d7010e003c1f4808508ae163458283b302b91bb61828f9e82bb28ec51f8acd1bb61bd2007c00f0dda2aac1f38601154a2a6c1b8815d04a233bc37b8aa7200621647fb884715311bb631b8031010a3b94580400f8dda2a6c54b800f15551dbe38889aa801f0f9c1fb840f04a204bc1548457001e1dbc404885b1bd615ac2bb8f2115511dbe1f38fdf08522a9c0d88e1f0dd61f5a007c457055204bc12883e7006a0eb41d98b99155215ac6f5885d10be1e0c3d187d303d627240078aaf1f9e3c32376cddb0c6e0fa4018825300c61dc44308deb0ad615dc79088988c6f021458344db99a2029a043c4d71546136c31b84db16862a8c59e83f315aa00c431a8087049e0aa421c876f0b1b0fe41de858d071518de5a1863708ae2d0c56a8635049e0aa437683bd0edf2d042d48e8704b6182c00d85a513a6369415d46f58552093c0188059081e0dc479d87690eda1fc43c18d4507320034005804b183a029c2b78579085611044088c6d0ece40fc23746ed872a18d45cc858d0b2a3ccc5a082bb0b5227ba31bc3f9075a115c76a838c89b72bfc5518ad5025a01641b883f504a62a4c3b4900f0c6e136c6fc83bd168118de56a8aa315fe0fd41298a930ee21f543b48601025a016459e8e19096e2cfc575818702ba1bdc1548d1f0b570c1419944db95aa2bfc1298601025a115c5cc856b10f5135e5908afb085b021454f429d977a0a720acc30515462bfc59e813515d605646118ce3134e18dc4d5429d96420a7457f8b4315460fbc0998f3b0eda1fa41b986571681021e59e8aa315fe299456a815d05523cec3b6876f0f0630e40538db3010e022459f8aeb099a061c087429d96222c847fd8aff177a15fc01c83ed0c02103c1b88aa300b2094c14e8b3d026a136c0318e510ee21da443084d7201d0a765278a53012e134c12980590afe00e41f6860106e204cc03187710ed21db43b98861201e1fa43138e510dda1bd4216844510221d9c2d581d105393ff657586eb1a71387670e88629ff72c8457f8b11177a2b542bf86011546094c096887a9faf3f5c4e44ff385e608927f0c69f05752a4e0178a929fbb0fa402c837104a615dc80788591bd5112621084489f3f096c7cf4faf824e3cee0188f3a9f4f0dc47d38fa49c2330b43f88f451c213e9e206880693eb0aa44fa4fa3901e3fe27c4c3e71fbd21b629b871110d93dee44b88269e8b002c6a249c385160a3c4e1819f13b1141e20487710ed21dac43787c71012141c31d4f278766409a6fcc5771bf13c3601a812f05520282614c2a903d5307609c82a91852018a608c63b073214247d24c0b982230741d88c0a98230ebc1da8c109e1300e47f94ed580363a1e13c8ddc9cf71e5441a85149cc70ff437f81551cc521b6436863a973f049c09f8b9e9c7f116c3304e0b81123c226fcc2530c0221ea63ec66f18f926a619289a89bb704cc09c8acc9b87114c04880b89afb093c57c4d2187fa34825e9c127027e2f4a6b0c14f1af9355e13b822e8897112c21b423389824142117c233045e0b7a689c2771e89305e74b81d297eb2fd48358c16998701fc5824c6b87761292626cfaf169214d45a84173810205ca618c3fd1bf6140437d8df8982f2fd45614c138982053c7c44c0987de00cc602c13f1f7e2fba5fac65717952fce3c880e297df1bcc68944a58a9e12925cbc409172d2fae37984ec9797033c5e68bca97a305847934bcd81022d0a5e5c0cf15892f2620b84bd02d23b52549c12d00c52a2614f82a303f5299609a812d15ad285e2b58ce090930a7c81c4841860a18a613d8d04819f02ec01983ef019e18a457f8b410aea0e143f287ef0fe21dcc03f8abd1792094c5888e1704f235d46b88b45165e0f647fe8d448c53033c05d8033109218a44208c6b14ca324a420c0bb113118a606788490176185c019837d0b3e22642ba8c6b150602040428c93078a2c2467c82790042014c61883bf13ca21043144849817600cc42488991de61f943f88081010a2ad413c8e171ae22c241ec84091baa)))) (q (q (ReplayFast.packedGroup 6 0x32604280c8823709342c9823519e50326064840f10da2a9442382511ada2a72045c10b001e0e5431a8aa301162d0408d8b3d026a06045a18db907f22c446e08f33049e2a8c0188b3d07e616a403187690fe20e642358aa3167a0fcc01880630ed2294452a840f04b63e7c74389dd134e0564012838914c9060612a83f300b21f5c30081350b52103c03180011a8a1fec3fb84b1096e21bc59f8aeb0c7a10840c38e7882372d042d48a4f14a2294c52a840f072a18d4269846518420fdc2b58f3303022c44018811b168616242ca870118362cfc099824f0cc22d1c1af85390e2207bc03183c1078618ec434886b0fea20dc6a28515008e057c4e1807483df1c4429c87710ed220cc7088ffd0e81046e01885a900b2103c1b8860107ea094c311885910ba218c3f88803201e20943b98d45073218ec31e85df0bc2018c026804b085e0d1c36a850f05e6046c0eec7cd097d0606610856b0b2e2d0c09982550c020fd4311885910c61fc43b98d450002018a045caa30216003c0c08b3d026a07bc588874300620fcc02c8a4f14a6025c20783710c02094c03187710ed221843ea87f1201e3dd425784b3096a12dc59f8aeb0842023c0c38115060a1bdc13c8627066601f42be857103ba011c333875b01160e6a0f7c59313f9060644c810b83de042c2a0844a821707bc0858181010a2a7c5548aa507c614f47d28809100e1f9c3f883731f222a740008ef31b722aaa0f7c39503de319c042839503de319c085829d164208d401982311b7209545a14231801e010459e813507e6018c3b8886104f236e46b88ce1168617fc11841ef830202140858181001e07bc2c380c98cae2aaa045c0c9011507be216840f010a0f8c11a8041154a14f46dc8aab0c0210a4404885b0dee285c30f418195460a744088b208217003c0c081ef0a82042c2168541072a0efc04283e3153a2aa41b980390b5215ec7c387ed0fca14b43b087f10bbe0e6422d86b9206d042e00781ef030202140208395077e18d454f8aa90b52042c6dc8395008209343ae8aa9153e0efc555865d0aea285412682791d2a07546b8824307b20f4c30a861300f6166c6298e9f0dfa1402085caa90b520e5431a810b155609943ae89dc82172a0c8248001021621620f7c00f0302195c0f78085155507be1ca81ef102e161e2c382551527094454e4587810a2a7c7848a9c85630ebc06741ef872a205c12b8235008207540fd82ad04f235c430a83dd07b22a241218ce10b22161c1588255145619ec04881ef00a23f8c6ac42b1846a010412b8a8919c215ac1f38601081e188c042885914562a7c3f882b11fd2353a40bc08518cd06061ca8aa3053a2c840c088168ebb310c79985a503fd06063ae83ef006604cc12a80630ee221840c4818094cb16546d4830b1ce11c06210870093fb010c22f83bd07210ac602081d504ae08d46b88e9503f6185430982b10cf6114c69742318ad630ca07ac04304f2396c22f83bd079a0f4c1c8807900f615ac0108051009e189c125885f060a0d4c3e98331066608c416f835d054e03d24d5c59707f2370244cc00f10db0ef46744857846a3382380c4c10a8e33f426083fd08b6113c70f87011a39003e5de800e908f0f9c29e86f719b210a22a0c3af07662c9a22ec457077a3c5a14ec29d1621112e1ca8eeb1641003e22e800f1545025604a844a825b0bec80e400f88ba003c1ca854115fe04b459088179dd62046067875d9b722d0a096cad5025a204459e8e6d0eba2d0c2b5860104aa21ea408c02f1b723b945a147d78c020dc43b487d71c32108459f47d78c0216a420783710ee21da443787f1201e386431e8d45096e2cfc135804715d6061c03e475d808a35722a0c45d001e150401986571686196c3ae8b4688eb0f642a384751c611d7612a90688e87195c5a14541801e11746b68b2089af01141fb838e88bb003c207845d07c60ebc26b854115362a5c5128a29155200dc2d48db9155618042ba8ef310ae1fb43f287e910c221bc3b087f1101641c431d863d0bbe3e447c4872b068e1b4c38b820905e6012c3ae46db87c614f48268dce8a83135c22e83af07c6003c2078a9b152e00dc4fe856b070a1fa440584290a82196c55744d788ba003c04283af019e36e4583445d801e1d0c3eb8811153e2a5c55483b308ba2aac1f383b3008a289c54b8a2b09ae3e947ef852d0a7a2a9c552842109820fdc22b8d0d1d5e3c0470f86db02aa166404a84c889af18042d4840f06e2202440788070f2a21bc3f8863b1a8a0e64387800908d61f2c257850f154e1084290852b0a8e057c0c38aa51b362a6222eca27145609942cb8dc907f210e422b845d154a18cc098853d07ca135a408c743001e35b454f47d78e862a6a2c5c3f719f60114780856b0b16187c60d8e8c8e8702140078afb159a1d0c5838d6d160a1f5c5808cfb07ee0ecc51e8a41081e115c662856b0b16306c12a860107d221ec6f5811710c23e8c27d47d7805e3b923a1ca3d159a29041f482651b9203041fc859708720eb422b845d0cb22c047d586330276135e7d286eb1ccd06a62c98f20801f135c007837d053a003c3a187d71022205c1d783e300722aac54b8aa90afe3c2461b8dad0b523e1c42b81df0fd6002c0d481ad0f0a028240bc3af07c600e45548dad1f0e011c2a0853d0a6e2abc5528aa71b56) (q (ReplayFast.packedGroup 6 0x2dee00d8d8c87530ea46ff87c981ee3dfa1c0c7c91ce61f1c43087e50c3e13741c04a1784f63de23dac1f1142d083e107802a8b33097469b83d300d109b602281d51ae2095c81d83d30c26166477d867b0d4a080a123c7b504d9064e2a384c108f221c48288f1300ab01540c941ed87a63a0a0f4c60b048d00160f6800503d11b9e37381d2961719a462e4a7986fa2f6453c8be295270bd47af4a858cd219cc2d14a7994f22f6c2bd8bde94f315d42bb8bd48d9b176c230c1e3162d113e23c841901e6153c22783bb1c6e31ac6c584ab08c216d4366867b1bfe132c83c4a678a9e133482a4a65998e3b044d34a538c1633aa527c3d106ea394c7094a418a46149426585e0947b08241154a1785f23d6a503c2fd1ec91d2e3a585e093bb0fac81845df8e66177a2bec3fd0af9270e12b9072881b0dc420649a787d640b244cc3e71bd521b61f3900290d70104819486988b63d7240bc3e51d31090601182408d230fac6c744cf8a96205a25ac08f18ad0dce1348372846f1a4425a4009846e0022007c4cf001d218e0ea906c90af0fac6a8484f871229e2423c3e51e451fee20c8e448bc717242f1440f881e1fea41cc3df1c751b8637083e0906f131c02184651a0e31640db8d6e904b010c079845f1add205e2608eac9023053473047f786e2403a3ebc14d1b051e3e0a68d928507108c141475d828631523a1c5b902863aa2141ccf90c220a0c010802307c201ec6cc8d048e03075460b46f58c8a3a8236ac62b1c35199e14f82f919c9198609d8c3d1af1192e09f8f3a8c2b3d0c61286148c530f441e68eed1dc23b4230ac5a90c02103c31e45e18c8e0d6439045df8e561cc4502459396f615d42bd8b7c8b0f3cd412442178c96085c085457d8dfe37ba2b8c4cd06ee3e0a2b3c60b0c2616722b2c1750e1915067378539802e38a2287c0690036074a281c3f31f79135e10a85670b8512fe0628e591e2912d6173809d055512ce356855d109d11be09381391711115601e8e928897052c6a5443387122a12217c0f702fe10cc828442d85460a8412b824283df011411a81ee80a7014c20e83a68787053c0798df0854b00ec0a682a48783088453342a5853e0a94659439d806e28d20cdc14503350e4631885a287130e24517808314790e265de8a3d010a289a1b9c6790cda0a8c14f8263007a3884118859b040508c6131803d04610abe01a8c28853b0a8c1508628846308d4544422185460a8412d8ec483df0a8c14f8e2283bb1e3c523419b898e3e720c4c0b905f602fa0c0cb25076a2d4a0b1c3f504aa062207ac3b901e905662b5861e823709ac6a9410b8aca170207ac59309ad024604880011aea02560428aa0812300046ba8b2e801f11dc04a4009855e16440fe4001977a03d40048aff02162c141d985a915360fa4007840f01222be46be811b160204fc0008f3b160e1dac40484290cb23eaa08dcaff160a0ecc1f48a3b147a28fc520840f09a61194610856b02362c1c2c485950e02306c5818661161641dc40488070ed61fc479d8399022e11ac618411b876616a41f4840f0c023f746f5885910ba218c3f88803104a1dcc6a28399205e18ec7938faf009a012c217850f068e1b5411081dc81232bfc58283b30b520244580800113562c1a000c3e9081e095477286f70002400c664839c81232bfc58283b30b52016451d8a3f081e0dc46108e6d0ad62c1c300809110b221743f888031d4a20946a28399205e18ec217850f1e4e177c026804b068e11bc1798e0281eb002457f810b1536003c1ca8afb077e03d45838033160a0ecc2d483e91b722be47c383730af614b43f687e50fde1d843f887730bbe0e6479d86b908d6128c09f845b1601042e00486f500122a6c57f800f072a03d457d89fd0b262be40188ee510da2c0207acfa9019d03262b58c3e8117010442b4009977a003c0858009075a022c1d980c9010a2aa2064c08519d22a9470489fd1556164c54e82510c020f945138a2b026e1bdc07a408b875a33a40218aa3167a022c5a085a91c12117c5a1838d07220f341e9856b0192094c8408b10819318041f98059081e0dc431188591006403c7ba863d096e2cfc1358fdb15d5022e021808b16860fe47b6408b8116094c08d8b10811718046748b3d026a0fcc4fe856b0b262c4401880630ee2218461940098216003c04580c9010a0022048c3e9184215ac12a8dea801328ac5138aa90b520244552853d07ca3e94404880f100e1e5443787f11a8a0e64004800b08d6056455583f91f3e3a1c6e08305004a058c54c84b71ffd058e185816308aa38ba0b1c30b1cd638ba0acc3e5081e0dc430087cb1fee18ec28184af0335024655485a9144e28ac1ca863519d2119461083f71e66024455585890b2a1c0460d8aa71c7e14dc5578f9f1d0e0d7c3888dc71442281c315849d069214042af8f0e81232aa41ca863518423ccc0ac8a9307ce18046108465144e28ac021837504f207546b886150b320244227802b1a222a9c02885371f4e3f8c54c4159984215ac1fb84650b52289c515840f02b22aac2c485950e02306c5538e3f0a6e2abc1af871103021fdc407883907323e9423583c1186214540a481631531060638888330e821bac12d8f9f1a72308c4f141598b52103c30083e71bd6216443087f11006203c6a2863d1fbe011c1358fe7154d) (ReplayFast.packedGroup 6 0x2afa090c12119762ea2338c3eb1dad198e0408abe886f005c00c8477086e0f5c1d246318d62128a2b0cf51017909962d082650b35111e13c866c88632a740678b18858b1b6434987450e090aae36f870a8547248439c891e81bf0b9c34781e30bb60aac15187bf058a1d8c06f42fb8d061b0a161c0c50676321215cc42b01ca204c223423b8cae1c22111c8190f220382107c0e118f2088a0d1c757199902d606382c0816313d43a98ca2815b18c46a340ab943a280c17781a313e202ac44387ad01620bec05a89df1c9628641078a1f06560c544db89fb015a3cc433c89cb03b617643388a42841f0bec7258a1905de3e4c3da8f5b136e272c0ed83130bb2291a05ac0b1034627c45018329064e287c7c989b68163284c50189a1035e28740d189f10156222c3f088890ec61cf417783610586039a055ca0314261cf41778969172a282405889a1035e1b0436286810b92286421889cb05720be40fa80ab016a083c11d443185de1b043408a190cfe287c36285c90cc61a9414f86a90ba6286c35a86f50ac2279c36a8c5b03ee031c4ef8a0b08620c44528867a8163280c1778a130e7a2e540588a088347280c5098a1d0e7a0bbc1908323064a0c3c4ef89b7143e27ec11e8ed913ce27140d18f1911161f845254a6388122f6a52bc0c705a5294636f89fa94970ce41b04a478ce227ec521c23d13cd28de10585d5045128d61cb8b30875737fc1d54a2f8d5e0b1c4108472823332dc2b48b7702322dc250ac6ad1429289e64c86c0942b083467549ff818a39624fccdfd193e038a4fbc4d70b860dec01549ef867208241758e0493cb01c45c549d99cba092a4eac6b7203521f66828c2310f9206e40d8aea8dbb131436e85009037206c0428ae29037206c09f8aec844303cc22f8220903728e451b8569159602046b28ab28ad3025c7db41218276048457644cb8aee18821d1c6b70d6a0e8a231cd5f1e410b361fb84c3098a357c1c5846305990ea62aa84c107510b361eb83df183616d42b48021074d064616582cd036a041c0c8425d84ba0754265900086970d241a5824a8f7b1fac61c87ed10c204f437b84eb0792187a3ddc69f056d1e1604484b7087a373c3f287eb185a1e1461c8ec88eb31b746844727841a18e443246cf8d023c1233cc0ad1e9119c610482248cdb407c0b8801f00e912ae258841309c9064e0c98e37083209021c0c36f07ca0e02217c42f095516f614580788b330c2413b824b07be0452265cdcd04050f0602b85bd074d0e761f28d2d08510e4e1d68d488713016c70043738d0603a440d86c085ff0bfc36743578d0610ac42142d586ae365a169c2370f760b02168c4cb0a410b2606380e6854b1a647a940d78d021b0a068c0d701a1039606380e485471a3c0f187bd04510a8637b886c853b180420b880483fb08d40fe42318b4e40ba110c3bd1a8507be01e859883bb0f040f781dd04a2290a0f7c221046207bc1e08a51144e291c05d8388844308840ee824d0cf219b415182a1053e0a742cd837303f90a760ee824d05460a841ce41dd878229ac15281dd053a29445de83890cb6289c521803114da180430b86770cda41947728705146a411c52b429d83ba08c40f78a6b054a0b4c52380bb144d077652881dd06ea0a7415282c905163754149867114d6298c52582d505a201145438ced0ad6011c44c8cc91ed50b5616a8a4b0b520a8414f89ff13de0c3c4fc42d58766292a168c6170cda19e42ce82a505920a4c145829d0cba07741c4867705a23e6c39385590cee19b415182a104960f641e98079002e0e4c24a84570eb1077630b829d054a0b241458dd50ce229ac33c86770cda0b442cd8a5103ba0efc1c482d51f36098c3938a7f1432285431c89e485930a941648a51177a0b5677c8a47019e289a169c091109d0b2616982d105920b5483a829d054a29444fb8617053a19741c4836b0ce229ac150829f149616a44ea89d3061e27624fbc671076e014a1cec045073911862e78460873b2a241b9c28d04850a965288a6b0cf219b41c483c119f628bc152837319b227dc32d8ef9148e0e745d849f787120dcc1528a4707822a441e086170cda19dc382829f148629b451a86f1055227da543c045150e0a447e04cfb9afe28ba679c0491ed529ae14e8a6a99df10343b44a87808a3fba53fd04f14fe2a1a517ca2f0102289a28fc51f06b60354391867508fd33ae1a280c5190933963748d1a99b336f42d14c9385e617743614c018b423da41c64bdf84e630025bfcb7116fe04945b5484597be385477b466591021b0a220c8871102211465485830cca1102139cc9304e5330e0b489dc99670f3c1ee8632993334a42a148c7918e00aa3dbc8bf005509be3db826e98d70fe46bb4c5d95da049c5524c57879a0f442934c5580ae106c8064c4387fe31125e0c133024e2f0261fc3cf07b613ea61ec209176930ce1048c319fe60bcc3418f0a9853000457e4c01952a14465518083153503a628880e88b27164c5c04b9f8de61bc46004b6d86ea2da6315859a8f832e7c3e08b6902562db23e0c1230f812e7e09c8b9e984b2b0c0408aa897c709640364bdf9c2a2c9a35ecaa919862b0a13ecff319321af2108c05104fa01d2107c211041d2f6e1f38fcc97b3373c3f4880b102d2e261f88e46875311e4438905102fe0ea25bec3ef0709))) (q (q (ReplayFast.packedGroup 6 0x23c44d28375070e22ec4ab44438aba160a1c3cd290366134c2198a8909ea13dc4a7894b151225440ed8029003a110c696895518fe0e1a696c68d151223c44d2873112b21b64322870512a61a7c2e58927102b11046fe44439512254434681db11e226942e4844312aa1cc44ac84410db237f4382869f124d110e2e489510d1a076c014801d196217a41008953054a157404b8583102a110a694c1b308662a2447889a506f60dd469484f50d361c144a7859b0db2256439885ef12a934a65448d0d92ae2fee47889a5173f0dd445dc6f1165106ce0d98a89117634244ab41b386ea26944788b9f03652fa61ba837717f61bbc5fb4a1b872e121c4bd41b39a1206cc50d843297cf26944cd8733133e0f7401486c697b726944cd8733133e2a241bd8029003a0de40ff81fb0d4631cc5d6c31d12892eae5c688e2943726944cd8733133e0f7401480cd0d8f09141ee80290bc21b9412440cd934a266c399899f17b6262436388b10376279c14582a3033e238c1ad80cd0a3606524f3c02307aa01dc03c864717191b1e4d28a890ac20dd40d58afa8ac32f6c4c4837500460f542b0421397b626241ba802307aa19e445881ab042615860da88e300ee2ae4038828b13bd084e1ba8afa836710cc6848d0d05723d4415c8935036633344788d1113220dd400e80270d2e25d410988b11436158404e8bad0aee1b1c5d5421386f60dd41bb86c709421234109896712fe265c2e689e6836724d44788d1113221a3c1ba88f503c62f9c69489a507b60dd41ea849f13121234298853f17d22f540d985229a530dd41bc88b11436120c34b846912fe025c0638eb6943722c41ba801d004e25d42b08a1a9a230dec1ba8d10857323c41bd83750572347e34a8d1d8bde166a63cc30f12890ae6014801d13220ae414882008573076c64781f1054a3ce447a8097016622c417589750d1a0ae44c481af0bee17a44b3899701c231e451b42b99162121c15c897e9a1b00a400e8d0d1a3a080c65781fe9a3b17bc5014d0d9ea23432688c6950b453436684890d064224d2684c8f10e11341e24f8027003a124467dc0b9054910ce2198cfa917723c44d28375173d067e0cf8071156910ce54488bd134a0f6c0138d070866232439e8733118a233435987490db207740878d1b18461a7c45d4433951222f468388f1134a10cc4628735058a2332219ca89117a341c34986b106ea007401384f1093e02e42aa84331a360a9436f88bb91720c3c45d4d07934a0f6c1e784ff1196140439c8491119133ee47889a506ea1c245cf88ca99db206c5b84ceb818a27e604e89f8939700a400e869b139532ee1e7801d004633e40348bde996f0f3c00e806695130a4c1ee8029151132ce28d8c86993f0dd45bf81198242155408c4b7f803a009c05b8493017d2a2614782448c8b0dec1bb8a88857f23d44b389910d9a24d2090c12116fd08e611c82bf13161cac4c442bf8e621cdc4cf4239933626743968986845b0dec1bb86450471089e11682bf044d32662f885ef1389316e7a8893497f32fac4cf873513112fae39d872f13152f6e39d873d13352e2e5c5899b0e7a26225d8c3111285035e17a80d697472674397899a8beb0d6c2fa4b95934a255c4aa872b0e6e25645c6894e97271cdc4a74b8b8e721cec4c34a91908a2522544c6430b7d2a1e1bd837712a6084c4734a7f877e258a536c3bf12cd29ae47a872f11ed294635986d91a35292e1ba8377077d291e4aa85cb12a1290e4cd83251265287e4ad85cd12dd2866498896f115a25ec1738a18943b17541df8960943702745d14a19813a0ae2505c96512ce1cac4b449df8546244a478c02911e20a346ee48f191e218ac3168657134a16844ef831d1416286447e8739121928661bd8379143625144ab83210e6624d450c899e94370dec1bc832d06521cac493893912b228663518c729417282c48449f193e223d2505c99b065225524efc029051e37722d0c37b06ea00a400e8eb50d2a1682478c3770cae0dec32885bf134a0f7401489df1416263450c8cb3182e09141248edb051a0a3c4cc88f112a61cd439985db130a265424d896294330a4c148862f12a623c44f689970bb61cec4b1849b1309277e1ba8bff005200746eb8b811d0e277a505c3dd079e282c12d86329417195c4d283dd005218bc122828d051e3a8c50588ef12a2264c2e985d50e6a263c4b0849b1305282e1ba83770b9a173c504c3bf11d1280e014801d191e27ee18081fa93db27b44cb49f191ce1ce447949ed932a1ce44a949e7872e2fe24efc081172527164a489650e72259a4dbc92f0e6a24da4d2c9b7134a27145a349cb8d3e08022dec02307aa16f24e2c9ed155d26de1e7801d1c5526a635282ba863b0c74188831512190c7647e831d12ad0c5e47d88fd062e249a47dc311061e23ea4d2c375165a0f3c00e8e2b155e26944d489b716be0ddc1bd85bf06ea0efc4b18b3b0b522d924dbcb47004633e44ed49a593520f3c4db8c51134926de4db85c913522fd455749b780460f546b9430381ee0c0a4d2c01d1a02019c0a189a493530dd41bb87b3165926965708af716a2268609183eb006e1e1218fc8bd12720c7c4ab487d934626a44d2481982723cea409c3f708ae0edc1c547bf84f621f23a2c1751a3d1c2e29d8bea8deb01247c846d5880e41da362cb4f19f2) (ReplayFast.packedGroup 6 0x2a2418981b7124e25544d289590e56255c22080cd022e007401384f1017e0c5a0dbc9a515120c4c0fb895512b21cac4ab80fb036d07de0fb80cc8627269406681f309ea03340d981f3819a045c54488f1134a0074013831308820c6408c86df02a62e3c05f82b903e50c664d28a8906261104066811711e20074013895512b21cac4ab86df02a62e3c49380bf0631110663f8c0286272a244d2837b06f231cc1898441171625545c989568883033408b88f107b60f3c34e84fb0e110c4e066811703e2308a036ca89062626940368b9f12ad0c4e0668117134a01b45c5811903e2308c06689a500da0c4c39c81b286270c4c4a241f187b6009c0898cb3021d04665d187390e66267a036c5c9019a045c47889a507b60dd401381f1070e0a7c34f81530226294407d806d18fe04640fbc117196d01b614f869f14a2033408b8a8911e226941e7801d12b21cc44a781b700da1ed4473870905760bcc26984f103b607dc4a5895105f61a0c22041b79512269414f869f14a22564398894f004e033408b83db11e2054c0898375023103ee4788153019a2a244d28709053e1a7c5288027022e0f6c089801d0ac2256449c8731129e13c405c894f022e0f3c627837501f62f045bb811d16e103ee1ba81b711a603ec6764561853e1a7c52884f58e660c4c4a34387819a045c00e8027070e110e05f845b0867033408b801d004e02fc34e8a8911e226943818b7f0db231fc45d894e870f2a2447882b9124e0c663848317934a2a2406681dd022e0f3c1ba801d062e2564398894f09e2252c04f8555174204cc0338b6a862f1b64359811707b60f3c0138d1b0d3a13ec3a4810f0632308c49c42b9934a0dec1ba83790e660ae434e846909e231fc35986d903ba32d215ccd09019a045c4d283db079e0dd427d82b906be0c8c1898ba1126e24942a58c868573045c1ed802705461d240878c230626249404f893c854725dc04f893683e30334544895503e207ce191893283e30334544895511e2054c0d9c3131285054e34f8cdc819b2a2447889a5086606cc18b80cd02a607c40f982a309ea31fc35986d903ba346c11a89ca854717240ed8375005200745c58b2909e60a8c4f882010bca27b410583870e7230c44ba42a38b920dec1bb85f30bda27b4151883b1102290c39c8dfd12690a8e151873912ea26442ae86830b050a8e4c7899b0d0e110a0f9c1f102a60c5c478837b06ea0ae42cd869b148623c41ba89a502a62a2415c837b0b361a6c18b86690cfa03340ed87390e662f9c4cf81f30c8a17844f889ed0546174c61e42b9819a00740f8802904020a44101421386f60dd47c641f183e2269418b815311e210cc0d986a715120334014801d05721a8c0ff8bfb0ac2084a0f8c8f106ea26940a9843303660c5c3538b29019a07d40f88be70e72263c30e8908857323c44d28153086606cc18b86a7019a0dec1bc82b903ee2f6c39c8ba3121231cc5d842b9805200740ff8b8b0aaa084e13186c682a7033418b843311e226941ba8029003a084c5948eb502a60b1437882b88cef0dec1ba8d1e82a7054c18b89a5086600a40668213003a3ad40588b9f0571054e01480cd0426007475a8317036610cc47889a517d60ae4349867704020a940a781530d8f16f45ef467786f60dd468e4213819a32bc1488029003a27ec10140cd819a3d440668317036610cc54488f1134a0f7401486770e721ccc35382130d8e267a353c6a7134919de0668317036610cc47889a50cee1a9e27a869f193a31fa33bc9a511e20dd41c38b28819b23c44d283750cee2f5459483870cee03342b58bd5086606cc4d28317171613cc353837b06f21ce43998935133e31cc63c4bd5934a0c5c33b8433036613d427b80cd1a221cf44998bd503c6079450c829112112f5663f83cf06ea0d7c1878bd512863a146114d1183ba269463f86b30db2346c33e8ea3125e261c48c8cbb11da078c2ec8c3c99770c84148890498ff31fc4c58733130d31fe39e873513392866476873d11e51a3e476873511ed19de3478693086606cc27a831711e2269450c86770e09286634986b11a360b1436f89b7061e24fc425c735128d1a3e066856b062e2fec49a82e30d1e31fc4b38a1911ea0afc0f185db0bd2265c105855d0b06212c112c7b10449286650c81b298ff06cc1ed83cf092a126c27c4b9f91e22e7a50cc8f107b60f3c2fc8ccd0d2e13e42aa865d052232ea066c317036610cc47889a5019a20561bd837509ea205481e89830e7a263a40acd1113061cd41628992819b0c5c0d98433134a03344c889310e721cec345898f130613cc243849f1431033647889a506ea344459480cd070f1bc44cd40cd934a23c418b8d1108661ce449a80cd0642243218bca8911e226941bd8375070e0c5c2d18a850b3e344434d86a30b9225544ab89270e5617cc1748dfd12b2239c44385e10f5a28f44894317870e06cc269843315120dec1bb895117f6255c27a84f7129e252c346831711ce17b4658895312aa291c63f89271bfa11040f2829111f90c5e5448951151210cc0d98bfb12ae13dc4a5868d09ea253c1c384d318fe249c0f1831712aa176440a4317870e2a245fd8957086606cc27a894f18fe23c41ee80290d261c1436f8939062e0a2c1254c7f951223c44d2869f1ea21c144aa86d911771cc44ac43879512)) (q (ReplayFast.packedGroup 6 0x32c517407d934a0d740b580cd133e0c644f68b8b13360bbc0d782b913e20c044e285dd00460f544ef822b065618d45c688e300fa05b2195c7b111161e9c42685ad0cbe1b0a0b6c06d06ee01c40b68aba863317943224301841608244f6822d13bd0ae64d2837b06ee17b44f682b9057f083414689de8573266c4d289c506f60ddc2f689ed057e0c0415c89748603174434186c310fe2134636848912fe0e5c2d884710c6a2eaa160c39712fd0afe4cd89a5138a0dec1bb85ed13da174435488b1057225d417d888b09520ddc28b851f190e238c4ff8944857317cc1bd837506f21a846298c730c5a2eb20d7c37506ee40820b5c19d019a2644036816b1312126c4b3837f092225d20b5c0cd133e08144cb899100da0dec1bc82b90bf217dc47a896706fe25d424c8697116231cc0d7816b12890ae6066899f040a265c3568c8f126a0a64171827112ce12544ba82a3199a122c250866912fe22c43a580c7035e24841608339041a3202151c935132200a400e88f504021182138cc8f132201b4014801d075a0dfc4ba8697199a080415f42058bd219120b5c20b0d5a0cdc14d849911620bb4241897f018e320416441218d2e05aa066c9a50e7603340908bf90bc21b9418a893e82d70bf46d14121819a04840368491033a126c116826f090e0d6432385e1171a1c9433486d10dca141424f8ccd02d607cc19d827111d625c4454896b040a24f2138c37f11de2634456897b12820816175820b018e0e5c14d8a2e82d723a44ad8961114e257449d896305d6082c34480c70d5e10ac14d833704090336090806d019a05ac24882710546126c0ce826e854701b42438cb3171a03ec368849f0936067431a82a311d2256c4b0895d1276190c344842b053612cc4b142a38c860ae41bf891b11de2634456897b12821ab42ea82a28573245c47589711152287c4b5893d0d5a0a8e063831884e301b4180849b04de03ec3348ccc84df25a44c9837f12ed05ae4d2873b06ee2fe448c851f12f209c44d28bf911da09bc17582090b9217a42f785f7130a260c4af83970b5e214c3d8822a819b04844d2873b02d62fe448c88db054623b4066826f8572260c0cec26f033903364d28bf906f60de42e485e90bee26144af86ad019a126434b88ab18e6031449f8319853627ba15cc56b11da00a400e8c8f0c8a0804497846113090a8e4d2873b04e332bc192892e82d70ca40b5419d860217bc2d0416b865604840368029003a008c013849b02d622dc45f826f118e0dfc24888c082d7048424d816b033909be3168676833b01b40d9826f093e0672137c02307aa01f40368301092207cc0cf891b06fe245a0f9c8dd06fe235a0d9c02307aa01f448a819f11a9067601183d500fa0ddc0d988a111a206740dbcafd075e2bfa0d9c377033e227446784870356236451f8a3b15fa031c1d889ee82d7048424d835d00da0ddc0db816b11fe06cc14b41b786f60de44918325062a243c488869918e505ae090849b004606ec0cc83d500fa01b41bb833902d6235444e848703660bb446c82c9119e1abc06387890412321463d83b1149106ce2fc8e1482d7048424d81bb00da26941bb807102d622cc4b480c5146228b455d8291076227bc535416b80e20ce40cc816a82db0ebc55e416b87ba00a412586e5190e0d5428287211a7618d407c827102da1e843dc4121934a1ce41ae802307aa2e2c08c812111be0cec18a89430dca321c1aa85e10a0a145c39089df00fa25f431a8643019627b41068d3b01f2067c0cc816b04de1e7a090c9a502322e2c39c8cb3062a250a07dc35b1ee50336036896d0bde0dfc4c140998d4a11a2036c9a506ea23c454480cd022e01b409080fb036e0ae40f98313165202644cf86ef175212441514099934a0ae404c80cd01f61cbc0d94099819a045c03682b9036e07cc07d8a8911e226941ba8957124e2ca43778ba90132027c452849912950c4e5fc895912ae1cb44a742b980da1a4c0db80cd022e23c41ed83cf06ea007401387050dbe044c03382b90ad2048c5b842b99736049c5b541b781f601b40668117003a009c15c40fb91e203ec384806d0d32033408b83db079e007401382a5140e02e424f84fa81f706dc4d2812101f601b464785e90bee0dd41bb899f12ce265c39a8989090e31bc4bf41b7836e03ee0908a89134a25644ab872d01f6253a15ccf61017d048654482b90242343215cc06d0d2607de0ee8a50824306dc09041f387b60f3c27f84910a0106de19580cc8243033409081b3864624d2090c06d019a045c47889a507b60f3c1bd8375003a0de401383770d32323c639811301f613fc2f485f7036e07dc09080b9090606cc4bf896718de265a0dbc0cd022e0f6c1e784ff00da23c44d2837506ee126424681b312fe25d44b38989132e0e5c26f8bf683671cec5f4897912be0e5c4c240fb80da033408b8d0680db03340f9831303660c4c0db806d01f60ae414f83178d3e2942036c313134a1ce40db8027019a045c1ed81f3022601b454488f1171619140fb89ed062e172c4c88213193d0c5e189806d134a2e2c0fb81b706ea2e044f38cb88627033408b81f315120c7c5448955036e0774528869f070d03ee0668117003a009c07d8442836f009c066811707b607cc0898a89134a0dd4189895512b21cac4ab81f7036e0c5c2198120862f) (ReplayFast.packedGroup 6 0x1f41ed83cf06ee06640628a8912b2068c4a7820512a607c40df88bd038a13fc270851f01be253464785f7146a25220dfc07d151203140ce895100da06fc64781210bee0336066894a837f01f40628a890346253c0f88199124e06fc06f41f1833a2544036849912960dfc250894881bf249c0ce895100da007401388a501be252c05e84dd06fe02744a485f709162ee44a6857b14ad037e0ce895106ea0de434b849508d233344a4809701be239a0dfc07d151205ac4ac8145184606f618d8938834701f454480c5090e25340df8555037612444d2801d004e06f405e8c8f0cae068a0dec491129606ec452842b0d1206644d282a5124e027437981bc837f2a2403e80c50922252c3448487129a066445e84e3093e22f44a5842b114a026c0dec223088906e60bc8eaa83471bcc3788b4c818b2a244d281a30e6e1aa40b5807d06f60dd40118959129e06e445282f5037e24e414d80c5172a06d41ad851b01f618d432386430ca6194467c81f1032e19a44ef89ed0b36030c19f820d12a21df44288eb0818b01f40d189a50e6e253c0dc88a5037e24e40cc88d3018a0c044738291063903161a080c505360bd435482c70ec606f20dfc16b00fa06fc4ac41b9934a068c39b807d129e05ac4ac81bb03e2308c0dc41bf8a9e321a0dec2f501cd06e603e831e834701f40dc416b82d601f44d281a30e5606e65448954834726940b5870f047201f41ed83cf003a009c4ab8207037e12740d181b9037a019c0878501119602e43e041a3934a05ac387823900fa255c0d183dd00520a541a5855e852b26940b5870f00fa255c0d182f7047206fc10383db079e0f54280855b090a3d5429541bf840e25d403e895703460bdc4d2816b0e1e077411c806d14160dfc4c886a304e2157c14a81bf06d90a56351801d004e02e464b4207834605ac4cd807d12ae269438782391e9e232c103848f14160a4c14a8cb7121a23d403085dd155109c61ee83db05b20d246724207934a1c3c0b58239091e05ac4cd837b06ee081c4cb85ed045a179447a8921132208de10486ce840f169c4d2870f02d6282c11c83dd07aa0ddc0d789210c9a18e459c8481058106be03e828f12ad068e10381a312ea05ac4cd89350d0a0ba44d2870f04720ddc47a81af091e282c2ee84810d8625fc4438c890f5a265c1168a3d124106be47a81a312ea05ac49a89a50e1e08e40d7848f11ea26442e4899b05d2282c2fe8dd3045a221c49087ad147906be2e481a312ea05ac4cd89350d0a0ba414c89a50e1e08e42f285f1132e282c10586ab0926120436188b112fe21fc0638397109a321438985b0834724d40d78997046e09c40d188f484e326940b5870f00da17cc2fd899106fe282a11bc207035e265c49a816b13360dd447a82a30ba6082c11b81db03be167c316890c846f24d43428bb511e9081e03e829512ad06be0b5899b126a1a14036837b06ea0ddc2f6822d035e23d449085e504123acc53641af86f60ddc2f688f5126a00a400e899104020dfc2ec81e312ce17ac58b41a382d6266c342820b0ba6326a0b5c70f134a0f6c1e7801d07aa009c0b581a30942126c2fb84951162122c4c48c8f12ea13e44bf8521126a02f428480c7013a0b9c42a8bb7104614fc5f941a3833a05ac4c8870f00da0f6c1ea837712ce0dfc1388975046e17a42418989132e25fc2908509072e2cca0b5c19d03ba05ac38789a50e5a068c4c184910572127c0ce893109362584248896f003a009c1bb88ad017a02740d785e9131a286c56941af892225bc456809d12c20dd41bb8c8283471b4c4d2872d0e1e1aac03683db079e0dd400e83d5004e1a1c0d184a1093617dc24a88ab0916323c4b684f912f2148449780bd085602740d78bbb17721c443778b750ca22efa0d1c9a50e5a05ac38786ab07b60f541bb8207044a08dc4b684990d2e120c45582ff034625e429085e911da031c4c282f1072e082c6b58a491666214c38a87cc846f07740b5870f09220ae4248892b046e07941498900846f1244243896b033a08dc14a88ea846f24ac014801d06ee08741008b0f0d9a0e5c2f48970844b257c248895a840f269439681dd02d61c3c036843906fe257c10385c90bd217e44b188e9057224a40f182e5041601b41bf8225046d0ae635883dd07b60074013849f0d32346c37483490abe33ea11bc8530e4e0a3c48a420780da0dfc647892900da0dfc196829311fd06be14c857b0ada1d9411b416b8e1e01f403689a5062612444a58119833a126c4a880cd86fe252203ec06d134a0d7403e870f0e5e0c4c08c849b092206744b3897506fe264203ec35d134a03344cf816b133601f44c881af0b92172c32289ec835f03344cf89a502d60d744cd82ef00fa264434081af02da213443f86c2835f03344cf89a502d62e2c1ae899b05de01f44c881af138a12144bf86810d522e3471988e3128a0cec14d80cb0f8626941bd8377040e0c042e389f1057e27b20d7c99b00da26942eb837f12ea374c43f888b109a31b40b68b8d11c638cc4a281af090225fa0d7c6a9019639644d2837b06ee081c2e389ed041a0e5c4ef84730a0a3d620b6c6350c8e190c4ef89ed041a219203ec07d134a0d740b580cd133e0c644f68b8b13360bbc0d782b913e20c044e283590c8e17843928b8d0dca141428b88e3128a25fc19d829b072e))))) (q (q (q (ReplayFast.packedGroup 6 0x774528898b067a0dec1ba83770e52195432d874f0b3616fc4c3898301962612056c94f06f60dd435a86b105ea26144c389a505de196432d83610b361f744c1888305f501de544894f00fa008c1ea807706321b7c056821b047a0c7434f8de505550c764828321125d02b603e86df1512253c46d83d5004601dc1ba8029003a071c0e48f93125e0c8448282910516328c31780ad0402246432d89e513050c6601383db022a0c645b78f9711890c6649f8a89129e01f40e381c91f260c3c49740af815e3c6436086831255032e17780cb05f50c4e19e8337128d0b9e1bd837505cd0c06499830f1285035628280d505e107de35c81f685ff236c76c82fd861e24fa0fbca8900fa07dc22042fb8d02172c35f42f58d621acc22042f1929a14244ac40af815e1a741ba837909ee11a2173c62b0b45077e0ed837b06ea24cc0f181df131e242434d839085cb01b40ce849b11de0dfc47442b7931e174c4c6428986ea0ddc1df8a9084fb22a40d5894a84e3261c61e891884cb00cc6f64237923e25540cf88de8437253c48c819f11b503561bc837701aa11fa109c2f505da25520d6c213035606b44a74213914a06c445540cb99420d8203ec07d01330a441ee80291d9901f603e80990cb6032a107c1ab018e31ea073c0c70356039a065c0cb035f0dd41bb88451411032e03e80990cb206bc1ba80cb03b6167c03e809906ee16f442283bf12c202cc12c81e186ea0ddc1df859f108a25840fd8593209e32e20d7c3750196076c2cf816b86ea0ddc42283bf12c2078447f40cb879e032c622807d01320dec1ba865902d6084c6298f990b7a06bc0fd86f716460dd41bb884517962a920fdc37506ee2ca46058bcb155506be1ed83cf1c1905ae065801d19c1032e03e809906f60dd41bb8b170166195432c85bf0b3e28744c640b38b9e176c1bd837506ee19542df8a7e80fb0dec1bb88f5035e264403e80b302d62c5c2e789970b7e1954065416b80fa06bc4c8816b133607ec47a40b380fa06bc4c8816b133623d405981fb83c6316a059c16b133617dc03e837506ee259c63a8b0e80fb06bc0b5899b11ea00a400e81db040207fc7f782fd0d320adc05980970d9201f44ab828904e20db4490819901e6082410788b0816705ac4cd8029035e007410081ff03b6264447a8c8f0e520dec1bb86550eaa1d5c14585bf1312255c49080b3132e0ce40d885cf0f5506be0b5899b06f60dd434a81af03f609942cd8659140507ee0b585ef133506be0b5899b0d2a0dec1ba8cd882d723d40d7816b03f62484104872906f60dd41bb86550cb2196c799859b0b3e265c33e81db0ba609f20fdc16b035e0dd4014801d0cb20a2c32d821303f6167a0b5c07d12ae0a3c03e895702d6267c1a786b3035e23d417986a906f60dd401480231242032c1048e330e422514334829b067e3364149831903b63e6410d89971092174c0618c2f1fe506be47a8991035e08dc49041af91ea06bc105822d132d06be4c888f50bb206bc3948f67110e1eb4179822a83eb130c0fa41c5806a07120dec2550379069609e81a484e30d3c13842c78e9a279a160c6831e0d0afe3528a06823300bc08c42b98bae035a151c03316f90a563418c928467151c119423980763f0a114c41b078102663758098844700bc75f42078962211a102c6490ff507d633a8474838b093c60e41bf87d63af20dec02f20c906961f88ec683470f4c41c419b87e619820b6c3b50db502460cc80908243066c6b0411984aa418a07dc3f11a79037e1b887ca819702641ba83770ca62114536409995120262059c2090416247204cc16b00fa01b41bd837912b2026449380b3033a2544065837f12961a5c63981bc819701f405980cb129e07c4452809907b60f3c4a4849509f206b406f40cb816601f4062c4911296046403640b380fa0264493816b12b202cc64381bc816701f44d289550e6e253c04c892705d20a640b589590a0a145c28d894d11a606f4065807d12aa1aa44d2816b12b20dec1bc86e518e638cc2f086350c86277c4f68345041a1df4163885110423ac442a89510d42252a04cc16b00fa25644d2837b06f204844aa867f0e6e253c04c80b318e60c7a059c07d018a04844aa867f134a1cdc4a78099117a05ac4ac806d07b60f3c33486a50d4603ec4a5850112a2234c271837f138a12142ad894d0a0a1274065881d0136229204cc07d12aa26940b589590132252c05989c5090a25340d186690d4603ec4a888d30196069432289ed093a291c45282f502da0bea0d2c07d12aa26940b589590b9217ec4f882f30d8605b6652887f0a0a21340b6871e834725544e28485129a1aa414f86b306f60de468d8c730da224e414d8a4b0b9232642fd85eb12a227c44f6855d05e60d5c33240b380fa02644a58955134a05ac4ac806d06f600741d6837f0346254432286a3180227b40ed81f50ba227c41808bb481330dd41bc80b309e602620d1c07d12aa269414f816b12b21acc036837b06f20dfc4a886a30be6346c63989f11272324c44387ad0346336c45241a3934a17cc4f8830100fa255417985c90d520dd425f822911a6076c5ca864f1509048603e81a3019b323c036819d0bee04840668950834701f464785f7129201f445e80c500da0f6c1e7819d03e22544452837f129612444a784ff09c2069458040c582d6) (q (ReplayFast.packedGroup 6 0x27444d80b10642227a04dc0ad012e1a342b5806700fa00a400e80af126622bc34f809b119202c43dd82bb05f207fa057c09903ba01dc4d2807d0e661b0c4448763015e02cc4c08317125902ce0738098815f077403e88a3062e22ca056c68d0132077403e80ad015e1b0c4448763017a294434f892d0166228a05ec077134a02643998981116602ce0d58a92815f02640ee807700ce01f4499897d115e1a7c0d580c714a2038c4ce87890f1631b4654885501d23c1c28288df09a6156c0da88c919460c9c48440ad813201f415380ad12fa22bc0d580c705a607940ef8909052223ca056c68d013201dc4d2806700fa1b0c440888919521d8c190835f064602b446180b1120502b603b807d058202d42698ca3113d026603b806d00ce2a2403e80c512aa0264056867d0d3a1a6c34f894b12a2249c1bf82e91292121424e86c3129a229444080c7013a32a465289f9058214140cc84d30ab502b6544807700ce03144aa80ad015e17c44a886810bf6239c17985eb12a6077403e8a5112b202644d2848f090a1274361894b129a229443f80c7109a32943888872815f02b4544807700ce03144aa806d00fa0dd41bc8949015e239c2f9895106fe252c27884690902124c04b894d114a031c1098ca7057102be54480ad129202bc4a9807700ce03144aa807d06ea0de410e82f30bfa0b9c0ed8a370f5e1ec43b1888b052a252c27884690902124c04b894d01ca2292057ca8900ee019c062895506f60ddc11685ed0bca244c473895104121a0475940ad95120a2204cca8900ee019c062807d06f60dd42e480990d362da204cc5c912aa291c4a885d9150d01e603e837b16d901de03e875300cf2a2403e807900ce26943a78955151201e403389a501aa249c34282e900fa01dc37c86fd129e134c1ed837b06f20f541bb81dd0e8e19ec4ac86b70d6a33f44a682f112a62a340b586c1072e21fc4448949112620fc24b80cb0a8630fc49c81a11db2234a033ca8900f201f439481dd00ce11044aa86d914a23a8c64a869d0d3e244c4a8894b124e026447385d903c630ca04cc07915121ca4036807d03ba019c2208a510d3a252c1bd86d9192a25441bf89490d3e249c4aa8ea3122602641bb85ed0bf6254c523820d1bfa21fc4268a811d61019e03e8693151201e40fb89550e52026403b807d079e007401387050dbe07c40d680ad00ce22f473f81cb1536049c57140ad951201e403e8cb111ce07c4452801d013219dc4a880770052009c27b80cd1296249c10080bd1919026603b8a8900fa0f741e7837b07aa1bfc4d282f503ba350203cc077151201f41ed83cf015e077403c84fb0d3a294422082bf015901e61bd83dd00ee2a2405782f507aa0f3c03e835f03ba3504394806d003a01e40348d01188a0a2c2de8815016629e40568653088217d411b873d043501e61bd83dd00ee2a2405782f507aa0f3c03e81dd1a821ca404c8815016602b422083d5004601f4751807900da0f74014824b1c66194c82781fa815b0dec1ee8077151202bc17a83d5079e01f41af81dd1a820de434982c50cf626dc36f830f109602b2059cf510d4d02661bd83dd00ee2a2405782f507aa0f3c03e81dd1a821ca4014801d004e02644e58a51088219dc75a82010b7a0a948128bde815f01dc03e83cf06f600741bc89a50dfa1be406a81dd14a219ec05784f700ce02cc1ed83d519fa1ac435b84d3034e078419181af14e2116c09c8a7283c3232445c88cd11860bbc3428509144d06be49b85091259069e4978323118902ce0d381b1118902be03b8c3f134a035403e86b70d621acc057892f12da262c4bc898705c60dcc17f40af934a1acc35b81af01aa01dc269807d0362078417780af1112222c41f87e10a8602cc4c0833d06c102ce0d885090a16239476c80b283c30f6c1ea8cfd0d661ac416c86b7004e26744be83010a123b6472e870d14f506be0d7816b82d63a9a0d7c07d00ee1be437e837b06f2077433d416b951206b403b807d0dfe1be41e7837b06ea007427b80670396213c65a89d514de29f453b83ad019d035603e80770df21bf41bd8379053e19ec16787bb01aa116c75340d587b60f3c7c98cac81971b5c1a1870f0a1a1c5c06a88d280ef00741e78e2b00ed02ce189836080ef01f41bd8377019601dc34d869302d6269432a865b0e8e02ca0b5c21d151201f439484411d46328c14b4077819601dc0ee807d14a205ac11d8a89134a0dd41bb8289077e211439a896882d7077403e8a5106f60dd41bb86550cb2196c3a7859b016716fc0b580b3056d05ae1bb837b0caa196c2df837502d606bc10583bf108a258a0b5c21d005200742de81ff02d62c5a0d7c65b0cb21ca4544837506ee1af40cc8289077e21140f0896903b62972065c1dd151201f40d78a510132239c34780ca835f2a2403e837b005200741bb869b0d261a7c0d7895111ce249c14885ed11fa080c4a981e5148e2c5c32d823a835f01f434980991432032e4d2865b035d01de544807d129e01dc06581ad034e231476c8f93127e24bc544830f129d032e544894f00fa032c49780ad0cfa1a6c3498983197623b40f189870bb20c84138828b120902b6544894f03ba01f41bd837914a2262c19e80ad0cf61b7c17e40cb83ba2a2403e869f14a2032c32c8657134a323c22040cb80fa1a7c544894f0e12) (ReplayFast.packedGroup 6 0x8f60958b72847710ec21f8842846f1344072422d9bee366a0ddc1bb020100760a780f3008a0fdc2328dc30aaa3a9c6b1801d1df5089e09f8ad6844b206c0948c5c843704a440d4219982e140210ac6f91c19084e226871b05a1083e25b902281f7047c25b80fa805700ac4fb4051884633e45e1802100a205c40bd87be841b156473a420b8112048c05340ef81de05e477342099b4e305a102c0171e01080608b812b027a2a646788a9683f73b740af852483ef04fc5f741f3889a16320f8cb7b17c507960a18d8283c71c244dc41e18872029c62f8eba83bf18440ca40d59bae006c133860b01aa143a0ddc305142d06de2ac8423050a0a1c07b8368836b14f404e41b390d2335c80c41af8286340a0d6ce17158d041e2a88ac081c70ebc55c40e185ba0b640c68cfe8197094415040ad876a374204ecafd01c2020455a809d01c602b41fb8282815b02740568e1715f102b6580809d19f20084211828100f606b4583828501962c1407085771dde02b468287bf0b86322c09f86f7020e19ac4de41ad8ca202720d5c2530199032e329809d813a032c5ef401d803a1b720d3c01d0eb1034e00e80d28343007416a40d1803a03420cfc01d1bc5067600e8d18832b007474e416b803a395a074c01d0409039e00e8ce681cb00741f0406d8a3a01b2071c0e301c20ac457d40e381c22c1c328809d18ed038654d80cb95fa35fc06540cd87ce309a065c0cd0195035e26b864c819b2bec1f183af019a0ffc6248c45159a2be415480d7160e09442bf8f09186a2c240e68d8c81af0ffc62282671bae01ac00d814b0c1636fa06acc170cd219cc6d840cd96020ebc1f180cd160e1bdc06a8acd087a373c09e89a117b21f943f580c715c62c0c3f88c3915f2133476884ed188a360c0f7846b0a5a0f34083852281ab0dc41d780cd160e09641f1805b007601a403283d3022e051c0638ae315f212dc70b8d71161209ac10380df14c62c0c3bb87f30a5a18a2066c3af07c6099c2008dd700d600ec08b8acd087a373c3f58c390e161aea065cbbd1569031e37b80c584a23fd2061c56b017b08d480040b585763d4433c8459095902ce21e84e681631b9c12440af896214bc27440ad8502108c308865304963bbc32687bf0caa061c64340a9803a1122052c4571e21027e09f87c4813b30a4584409b8f063f4204cc1250f0901f61858e1280f30074047803b021e12d40ca823f01a5000e0548003014901de2638f7c8057007410a8219005501b600e86e30dc21c8a031c02f0ad2018a033c347048d00a635b8630804f3cac5834023966e0ebc5a1401d8132077403b89a500ce2a2403e801d0046126c247849d12e61ccc4bb87491d460b1c52888d7122e1a7c0cf854f0382321c05888fb1279008e00e807700ce14b4544807d06ea0ddc0118491093e32c40ce8487044a09f445488eb12de25ac42285db018e17a463d820b12e1008e00e809900ee2694033807d06ea0ddc011897312b61ccc4bb87491d460b1c46b80ad122d008e04c81dd00ee01b4033807d079e0dd41bc83770d3a13c42498a5108d2025c01181ab0052009c070854f18a21e44445884500f218ac384407983ba01f452885c900f2267406b899280f30dd41bb8c6703ba01f404c807700da26941bd83790e6601e45268b33166219ec36f89430622302203cc077134a01b41d78b3f0e2218fa014c09900ee02d44d24027835606da011c09900ee027c4d2401d8872026403b806d134a019c04d809d093e122403c801d04de1ccc4b2837f131d007604d807d00ce027404c81dd0052007401180270e923a8c528869f015e06cc49481bb06461eda057c067058e01f47518749087201dc036809b013a127c244807901320dd41bb837f03e6246c056c19f0a9e32ac329884480f3077403e869b14a201e4057896880f301f434d80790bca17cc17381db013201dc4d283770e6625f44b288f3132a10ac1758a37072e194c3d38b3918da1c44236409d8136026403b89a500ce02b424380bd013a02cc04fc8af0e6622ca04ec439013201dc03689a5013a027c137837f0e66259205ec07700ce01f41bc83770db20b5a059c09903ba01dc4d2807d0d36294405980b592ca1ccc4b440b380fa1adc0ee837b06f21a6c33d86df00f217942f985c905ce076c04c82ed00ee26940338377015e1aac39988f3132a250c0d58a3704160a6c3d38c7b0586030c46f851908fd02be03e869b00f217942f981dd14a2267447b89990d06082c759409f81320bb421c81dd00ee01b44d2806700fa0dd41bb898f12c206ac399884504de17243a48a5111ba33ac04f40ad813610e404c81dd00ee01b4033807d06f60dd41bc837709521ac43498cb1033a19ec52882e50da21b7c13782eb0d5602740d580ad12c225ec42285c90bd2083c105898c815b0dfc346893b12ba0a6c21582c90f121e343b387ad0ada15cc113409d914e0dfc456409b8132019c24d8485093a026c17682ef115d026e04c8077134a019c03e809b013a1a6c04f898f115a25ec14c81ab0e66031c05a899313f21e243a48ea30b92237448d8645142a263204ec09900ee269403e837b06ea0274399898f0c5617c42cd409d83ba01f4528809d0be2264a04fc69b0d3e24c204ec1dd00fa294403c899281370dd41bb809b0b920efa04dc09900ce01f4056809b013e))) (q (ReplayFast.packedGroup 6 0xf941d984291ce620242ff8829046e02bc12d8e5e800f0bf41f28a95154e016c2978825152e08045548657000e2aaa100ccf3076639a2008c0131aea00420d5caa7010a2c0a008cd7f002207745ef81ab05fa194c1098201027e02045628ac104aa1bdc29784b1064602bc0cd83ad105e2ac4430804308be3b8c310420195562a9c37b8201015e20bc4308e170541084e109822885432aac54e8aa90dee094426541ab8ca20bf2008cd7f0021030601882531c3a06aa008c1dd0c6a0d5c5ef8011010203041148ac081830204558802f1dca0304562401180222f7c31a8365155608a41508aa680230d5c0088081156200bc772836d15890dce32b8ac286db02045ef80c114ce2b02060c081076e030455b82ed04071964169401197be0d5c54a8a9700b60dcc555836d000f1bdc300813d07ca081c0578007002220bc4158c3910c21e0c406886d0196187c40b824d153a15ac1d6804503aa14a410184391fa50dd632b8aa886e72f7c150836d94ce2a9a150c357152e2a5432b8aa905420da632c8aae854312c4297813d08120f9437982a104e21c44417882710de20cc400873f0a2a1744038864086af2f7c1ab86f7104a0d9402c808104aa3b94559886d000e3fc21b2c6f70c02102431a83e5152a2a640958229154e05a47bd80ae86af381c15a42d79e762ada15acac501022aaa05fc04318d6062415a80be856f11ac15b422984520b5a146c0450b2e31941468ce086ab1ad46c542d7876e106473784790a9e362c1d1801700ae37142e0838f0ce60f44828852102fe1c8482b80f719e908a61dc84191cde11e42a783a300ae08a40bf87c905ad01f60b8807500f6007c00b83cd07ae01f408a42f584f23a1c0108074856f101c2978512845310642a78e6f08f2414400b8cdf149d084e20f8213076e0e8a109c3b70452106c2a784791b160adc2dd80f704261292084c259142e07c4084819c80270bd41ab835506ca03e40098b2903cf09a41b0401385ea0d5c1aa836501f2096420483e509a6185c300812b0dee056458682510196216442e8ff70f46004c00388b512160534384874f15a2196c48382a903ce2c9a1b2c25915ce07940a18b0d0b7201ac0328b2907a2006401d86f7019609440898ad110be0c1409e82a90fa60cca1aacbbd06a90d8620080d482b309643eb8c4503aa07bc1e9830503a6338c334885902b209721acc2670802375c035803b02ad0d5e17a8bbd16561944594835506ae2b9c25b86f70256096470b8a171b222c34182814d04a22b441548cc70fa20cca1abc2f5177a2cac1a3835595720d3e0418afa86970eec1d143478286364217aca9f068e07745868cbd00620bd45958ee5165204fc1f28f3b010a2bec1a58657164d0bd665e834905e90d2e20487690ed62004404827f164a14bc2588817075a3d2c77443498ca601421a3ca9f010a020457d8d5b15710d1637b83eb0afe39441a187ed07923f121a1c3eb1d8639421a0c53109621bbc0cd432986523b4204dc02f01350a9625e816905490cae203832a861705141858eb91bbd0cfe205840716cd0cf61f38405075e3e147c0433b87da3c6c42b41f58c2207d469243398aea18041c043378b9a1902173c2e70c190cb629784b1075e06fa195c40b172d0ca63fc877b1dd90c9e017905c864b00dc09180891de61e4c43a43238dee04fc18b432195ca3f9458d431f8aae053c823845b01e6318c3a884a703860d947b1431d834a20b46e74215877238a422b843708ae0fdc2a982150052118a18ccc39015d0c5e40b8d2b015d026e09c809a81a3009406842e3887a0b8c6e74313805e2b62188c3b71baa0c3e4098c4100a50c061dd8d9c85db0fcc17641f38c0e18240f942b58b2e0ad217fc0311f7d0bf683f8aac85e30bc455642fb800235d455042f99612020c56342f5810a2bea179c08515690bc60428b0885df225403a421f8e6a1cb419a41e99b8e3d640f440ad876a087c05642ed8062093c60242e99456020451942e78a9a1c62036c3d700d90b1626982c481670fac059422580be0892113c139044d027e1f8809e813300dc04c41938776064a068c01901a107de1f981f6841f0fc41074215898a0852028cd7500a102b61f180ac81630f7c05842e587760ea2171c3f10f79064e76f8192859b0f94385429d87720b3212ec03d04b909b602d829c832f10b413640d381a6065a16ec299165d034621a80d0815702ac16e85df14010b765098a110e56283a068c0d108fd00ce01b8033152d0b3e1678b4685b305c408742d79bfe393c16f42d5936a26cc39589b0859f0b3c5af423d951608f45c142d393b62aba167c3b516590b2616482cf13e60c8450242cf865a0ca44f542c9939e278419289d6858f15ec14842c58a7a3eaa161c3ad10e10b0609e8290857f2c9c57889a115b50ae609b813d15990ade0bf871d0a490ac609e81be855714f480240af87ca02ba152c105001601ca0cfc4570b2a162421b819e854304f45f7429f896e04ac138429b810a027214ccc6915410a461f58290852b1bcc4dc429190ae20b4059428b84d60c140f4427d849e09f2144c80b0da9087e66986d4837f10f401b81be83cf079c0f5821f0d9d026e1548819038a026c3b6427d8af609961f7826484e30f9479f426f93422ac2124cf3b187602ba123c06f17bd08fe018802f1749) (q (ReplayFast.packedGroup 6 0x2c4c56b80c1104a089203ecaa503ba2d3c3008b31010a2c040408abf07d2296413c8d6d1f362c4c5a4807d15da03d66778fae805b35fc01640bf9602020c55f402d800602fc79e8bdf0ca208dc1fb802d152a2b141f483b71c4e38a42a08f6f1a922ac400d8ac11566416425e88410fbd00b611b8081083619441fb83b71c4e38a422b88130a8215547b78d49152e005c0168437154e2a6454e8c0d074e022423e8d3f07420aa409180db1fda21d205fc1dd000608dc07a8119017e062c20e8fb9033d062e1798248817f02fc08cc2491ace04645ef818b062104661db8d491ede3edc08c831115622b1c5618ac51bf22ada08ccd75042a2ac45638ac502322b22138c255064d09266ba8a9481eb0774001823700de03d45ef8081017e2aaa07ac06f000608dc5ef808101ea3dbc5548541154e2ab43008d67152e2a6404483b71a922a741288123019a345443a40f583ba15045538aad1ace2a5c51583f7077203d414e8a9d1c52115c10a8d690aaa10dc27c8aaf016a118c36c85350e2227d2120ca9505f62ab2022c14f106e096c0224237846e35d455f423781022a920d1cef50da9064e34d8b0b0e09063607b8efe8217052c263800f07fe106423c85470ae2090467e8e43034503861ff841908f2130407082330432064c0728ccf06b60eac0c682db021501b667c8017050a194c1fb84570aaa3c04645806d07be183c27c869b0caa1c12036c28717860fdc14084231d5e193432a806c84530074837422787ee077a10cc5471e8d08466708f8d1a2d07661ae8f368013075412b8d13028a15540ec800f0346091418582750cf6002416f41fb86aa0b9202bc3bb1c6e153c23c8d8b00ae34c42f38591085e128a0dec2f51f3e37cc6cc84f8835b09e400b801b1f6a35cc1eb83d913b213e2083c3e71842041c2c2858f10c2306c4078ff918b1041e610814f0b0a163c60d8106833f38a41db819f1025065e1db830e831710747dc829d1d5e0ee4781881308ee163c692415d90b609ac2c58451032d04a622b83f71c3e3c841de858f071a006400d84c919ee1b7c231411599c2355c6b8411182ea0442083c3f708ca30840ae8500817f115c71483b71026155421b80af8b12165422b83f900523a6c71740458c160fe423280bf004a02c410c40138c16096c32c8da0802304dc0958ae28007004c0088003177a000c0228349013a021467c80210502108c03d8285015e06ac0c3818b0ca61efa057c651155602bc7924045808a000c083800105e1041e0228003020e045400182791f36356c269822506e20f94094819b0dee06b458d824916ad06b602c8ee5040e00c458a419b87ca2d845aa8b190a5e3cec176876b16c620240e381918cb62d6a094c2791f363ecc6ad84d3044a101417a86571f3e3a1c12d817702f60c346f9865903ae19bc63e8c4d06ce0a5c33382c9032221f41278b17163a0ecc1384115955a2a64095805d096e10141b882791f362a9c29782071556195c5548659076609c45574107808a000c083804f82e208441b884d304f221dc17a807b1f3601d41eb83d9003e00840278dd9022a166412282271b8e093409486f7035a2d5c56f84b10a5e066a0d6c059040e0c4c772412983ba29a458c8b5515ba0b7c29784b105da066c1b38b630dd61564365410782e22ab413c887705ea01ec7cd8075153a2aac1eb8aa7003e032c37b82d910be045c18c404580062a840228349053501165508b390536000c6ad8045161e2cdc0188ee4808b09e46dc8f9b0cb22c3c59982ed1675001e0b882f4800735fc0018007008a14ec32a82d2808b194431a83e5020e02045598ac5096e0112083ca990ca22aac10780af905e385c43086530541001e001800717be0204057853b0a5e041c16940af8ca202045628bdf0c6a0f940578ac11cfa154455882d3008a0f240de40af8ca20204562863507ca12c4022c13f013e20c43b981ad05ad001e5508bdf000e14ec29782d30aa22a9a003ca950816194c55483b31c2e0f9432884291012216c150400387ca3ec4001800705fa011416e808115662b14057852d0a76109c29782d3158204a432d8ac282530dc425b80590c020f2c3cc80df10ce1fcc2d4840f073218ec005846b0e1e07ea057c3711fee209c403808107ca071c2818ac30dde08a2022c0071f620b740408ab30cae2b0c0578129096e0f941d981c7073a202421c876b1b923ebc55b400787ca2ab454a8aa11532016c25b80071556037c3f98cf31552011429d82298cb60b4a022c3711fee209c1074007955a3ec40578aa1152a0f941008374800707740018bdf000e39f417e82dd01022ac401780451dca2b12022c08107ca01143b5880906e60ecc06e8202838f0ecc7d240459cfa2ac41468819156d000e0ee80071f622ab454a8aa117be39f40ba8a9704522aac191852d0a760b4c1b581c70392045c06d823715561bdc21386010092016c1f28aa919e6103c3f984d510b61e0400182a10c3e0a9c02281d504ae4042191caab07ca0804554854f046f39f454b8175099a35b411b8a9d10ba217c09e86f704a20aa401a87830fa60ccc19a830506ba045469981c8846f35b40658a9c84532a541f2865715520804057c53b0405001e5ef84251f620bf416e82e906e2001c02c808115822094558813b015e081c56240af86e60fe4258852f06e2) (ReplayFast.packedGroup 6 0x42e1be810b020a198a085c02d0ca2041c195808115822acc297829f0405041e1be81059b72096c7cf8e8705ea008432b81039be60c346b98f2f1f2900b632883e3005a2a945568a99025612dc32c8f41155d00b6081802d0cc5040e328810304fe0bf2081c409010209fc559865905a614ec14f40f5876a025455440ef954a268454b40e1954209f45fa40df82563172060cbf5155101e601d81471c9a01941e88078812b10641a5844e80fb1bcc5f7904b0e8101562a384c120a2192402a821880db0ffc0a88cd5099e1a742a584c1083e065467e82e7034d019e200826700d609a41be814301a901360a18175099a043c00c8d808097050c73b404584d216e40a18360806b35d404e402d82fa0bd200ec5390fc5000e00e8bbd0005003608580e08007003455c8003164600746a6834e803b000c0068b23153e007458f808501022bec55c803500a22c7c01a80811572021457d8d5b163e2c9c59585a9077e21140408ab9010a2bec016908916522c942aa8e870cb216945968535141900d60408ab9010a2bec3298b2b1ab600b432b8b28805b021457d808115724224592802d088e2b9a016cb0d04a618040428afb06e20fa4111906f15a100760068d75197d00366bf8003005a01f41fb81dd001a0a0c5ef865100da194415a801d053208a401a808115862ac41d9822715820f9c13883e70ed6202436a8655159100d600e829904520dc432882b5152a2aa454b805b00920ecc1138aa71ede2a640b48089097a0f9c13d86111c2e2a7401a865505a61b544048795002a361c082401d85d219442d9861104f60fdc22b83bd1e4219542aa838d0b1e006c60d824b19ba13e2006c003005a01f400e800d013a0bc40008094801b00b4001807d003a0774022800d155a2ce45b0827f16ae195c5ae822907662b7c1f484471f3e2bd42b48659060a12f4044810303462d92006c003005a011403e801d1f620fdc0ee8279088e030406f8229009617fc6b8806701de111c1fb8af316b62b7458c84570aaa06b4780856b07d23ebc0e28769001a1fc47b5404b83ba00b4001807d01de08a422383f700960134033c4570aaa06f2026c3e906e2111c5798add1ab6088c1278b18809701641b882791f3601bc5aa8aef16a6298452f8a5b15b20bd47cf8e870b5200bc044815f02ee05ec18281cd03ae382c16f879b0f2e0b84437875f0c7618f4025804d00cd03be22383f708ae0ef42aa81ad0719037e13c8f9b15562a9c7cf8e870cae19646e385a515522abc2d485350e22155451040c184f23e6c2238aa116662cdc57482f5097a057c32c822916763eec56987111cf63652022c07d003a077402280c1155a356c58d8253088e2bd413c8f9b16ae12f41f38faf0ed210342ff906f15be303c3ef815f060a0bba060c0451f62180406f8107018218041b882791f36111c1f38d5b162a2b9412a822304522b3a060c2791f36111c06080f501dd03061f38af11036030207ac3e701e903be1f38aef01de2d4a083c60106e209e47cd844707ce35b408c8a45162a0c84083876904e22b3a08cc2530062180408c881b18561bc432d8af6823318041f380f504a600c402c860107ce0fdc5308faf024e041c3b4876d18562b643fb87830dd61bc404482a9095e2d64053855719a1037e300804504f23e6c22383e71f622a64553805d081a12f440380df0fe6219c08c8aa9076616a46084119888e2a6402e804506e218047d883e704f23e6c55384bd100a1e74206877f10b228ac6ad8a9d020e2a5c044803502460aa41288e0f014e22640af84390ad6081403a4045888e0f9c7d88aa116722ba43008045166a356c0778b0e808b111c57482791f362ccc25e8a4d07ce35b40838b0f15a6094c60787df02be0c1403d87db00e900765ef82fd1f62007415a8e6d0cb20a641698f6f0c16096c32b83f7008a03341f480811f6e28c45168ac315662ac455b8f3b076616a401780890552093c3b887690eda1dac3d2886f0faa1fc43c188091ed60e6405386d5038e0034025842b10aa087c0f588210c7615bc2bc86050ffd03361b88a9515322aa454b8a9d00b601246798123011200d415487f30f021e5400a80a710ea073421c8aa70162305c2a584f8816b0204562401d83ba02d47b782fd0c023ec41fb829905d2033400e8119152a2ac4237825510f615ac22b8cc482330e4c30083e701022aa467982010c2a1fcc296815c819b18041f380cd152a2b0c55b8ab301df049c06040cd8c02020454e8aa904a203346648cf2816b3dbc7d882fd05ba077430082e9020e0dc46b683e707ee02d454a8ab715662ac4237905900623ebc1118089055230ac3b68ac10dd61e0c260854b09b502d60ee860105d2041c1b88d6d07ce0fdc02d8081153a2a6454b825102460aa422b83bd1e4215541c68e8b0ad616142c780b50c46306c42c885d10be13e420687a30fa61bac5538005066a04a4077821d06ba09dc13a830305bd041e67483ad020d01f603e8d7f0c6a2a940408085157e1b14580842317860a1c14280210ca605c43df407d9afe2d3c5988aa507d202040428abf160201f45a6840504f20bd432b8f9b02be05c432c8b4b16922bb45a88c4d076612f43888cc10da901f65988aa5169e01f45a585a9076618040428b0101022afc1f4805906e209e47cd8b490a0e0fa46ad8255064e)))) (q (q (ReplayFast.packedGroup 6 0x36bc77940c38a9602ec05880ab153a356c54a80b31542030c0548033009e2a5c54c80891c2e2ab4300825714560f8c32d8aaf0de2031406481fc818b130415380c507b21c040f084f8818b13040b58d2701ca32d40fa869f09f1030e12b81d5079a0f4c4318c6103a6308c13582d118ae11ac0af8328816702ec05880ab153a095c515861706fa086411982e5184605fc0bc8f1d10c608bc13a83d30c26084400b80e881630df41d683b518ce07ec55440ab84a23c2461b8aad0fda19544309061155d02a605d8a2b0a96053c837804103aa095c026845308ce34944318c610e02308c13a8cd518ae03c40d0404d829e41040f68700805b001c6a681dd005a09fc15a402d800e152c00183e306fa077432883fd1b3e02a412d860b0cb20bf4174802d006601346328d350cae1c041478c231c2a03041df86330ad60b7416983850b5202ac3f687610bc501360ee800704b602a4174802d009e013402bd07d1539013e7db8a9902462a5a026c003000e367c054825b009a0774174802d0ca20bf430583fd0162038402b824f009d02c600183af05b9015e32882fd0c16096c1fe80e104ca013e32b80cc809b15ec32b8e15018100b630583fd0982053c6098dfb19aa114c37d8208800f013c0038003005a01340f2814300ae2d3458982510afe09646c8806500d62d3c00b801b079a0f4c7848899048a0eb41d78b3110b209ac1d388030461015e687814303ca015c12c8d910f1e02c429784b101662b7c58d857f058102ce25886f707c60dbc059813d087a081c1a1805b156d02ce30084b1159e2ac4065838910b102c65ab8ad9162a18041288d8480af2d5412c84b10a5e050c3c7806500d62b7400c8017079a0f4409e832d037e02cc0878b37075a209c0af83a510020ada026c04d16922bb45a6840707c60dbc5de8259157e1e3c0b48ad702460c946db8b4b0c02194c5a7404d809a1bdc1b78bbd04b21e3c0778057076a02c45598aef15e2016c103865315e902c61da83e30132041c56f865315b5015e12c878f01de037402b8acb063a2bba02bc6f707c6041c56f8e17018e2b3a026cb5515e614bc5de8259158a1e3c6618adc805b013c026804f000e000c0ee802d00ae0ed41d78b311696153c04ac2590129015e00381dd0006013c0168b4d00ae2d3c32a8e1716a22c4c37880c480af001c0ee8003009e00b45a68aed00ae2b5c0448123006e10241f180b116962a0c77982510fca1fa45898c2d101631140f78429060a308c29680fd02be315a058c0b10de2196c5a840b180ae2b5c01b83e301620944589803d046a312c67040b18c023c2480b80c31625025620c84791c6e005c010806901620f4c815852080af1e3c3eb824d1e122c4a016c27f005a02541d783b50dee0f8c12c878f01de015c07a810715ea194c5784107887a096425b834309d6209c6168ccb060a285c0f78b1a81eb2b6c56f85b715a5015e1d783b5075a180404c8a3915962bc4574833b1b1615fc2da8ae5046a015a04cc60107c60dbc25b8ff710b2209c7ec861e812b03741f182590f1e025420580990a7610a440488290fce083c6e78aca813303d404c8af50caa2bda07acadf0caa2b8206ec60108120f8c1be82590f1e03bc06380dd15963cb41718af70aea196c15f40ef825604f456540dd84b21e3c37b89a102b22b3a04ac26f156500b613f83e306de2b14579805b081612dc0958095075a0ed4011802d0322153c20c847910e22b745b18021087a14ec3798a6513ba1394182815f0bfe2904125409595e626844088adc809f001c00183e306de037404a80ef009e042c5558a95154e0cfc37b805b0a5e12c407a83b51552194c55686011d4a12ac42c837f0c3d03d6258852f15560f8c1b78a63155a10a440487e7186e03d2027c00301de0df4747804f15562a9c6338aa10a5e0cf443b8430809f05c45e18e8f000602ec0278b3681df0df473e81752112037c5558a95152e102c09e843d0a9e299c6338aa11b9e031c02487ed0fca1fac218886f0fe230e41cd82cd08d62abc2928cdf0aa21c3c6b8811b1559037e05d8bcb14ce008a04ac003000e03741b781dd012a03bc08383b502162aac54c8aa71552017406f82070ca62ab2085c0bb0169041e1b78bcb15562a64553805d01be081c0638aad01eb385c21840ef8006001c0ee80dd012a0df4201836f01de2aac54c8aa700ba037c1038283155903be001800703ba037404a80bb17a603bc1a48b6081df000c05d86351ab635d40cd8b3681bb2a9405d8b4c812b09fc2a7808b076a0ebc04a80dd02b61f043848427052a0b4a045cbcb15562a6437b80ef01162ab470b80c50861022e5e58a95081612dc02e8aab0c02031c1c08339086215ac04580c081bb064405d865b155102561da802d017603d4550402d804602545ad4007800e019c00140078006077401683b506ea000c0ee8107005a001c06e41078006077401683b506ea00b408380dd876a01f60408372805b19441f1802d0216049c1958119154a2ab4553852f09620ac454b8141096214bc079820d155e03743888809101e201c41488331002402403e41198cc604fc0408ac10232080a093c0070059042e01686511cfa422417e810b154a2a5c79683688217020455f865105fa39f40408ab11e5a080a016c02d02162a9454c8aa702560da408cc6f3062d) (q (ReplayFast.packedGroup 6 0x2cfa05ec003164102e60018bfc816b000c5ff40b380062f72058c003174d02b60018bae8157000c56a40a980062d1204ec003178d02660018b9c812b000c5e7409380062f12045c00315d502160018b408107000c603408180062cba03ec003167901d60018b4680c3000c57f405d80062f9202bc00317d9013e0018b10809b000c5eb403580062e92019c003157900b60018aa2804f305c70f402584a210f409e8344801b116480340098b4a37d46e240078aaa053c631845b01e641bc02080b903862244012834d01a5000e001800700120034013844b004e02740428bdf154200041788281084601ec0c381ab0a6e19445558e17067a2a72013c02d07fe311404e808306fa2ef412c80d515762adc034802701c6094400d8f091b1a0be2016c09d010a2f7c550800105e20a04211807b19f20084142865300573bbc3df400d800e0024006844b005900360ee8003000e002401683ff188a31241f1837d06de2ef412c80d500ae01a4013801b1b1a0be42048033010600340154033881201741f1836f15f209442bf804d097a0034581402d9aea2f7a015cab1158a3f1c5604009800e00ac0048bbd017d00260158009000e000c01a8bbd005a1944013804f0a7a020c55886f70ce20ed4019404f959a194c58283b50aea0b8a01ac04f177a0be403c82b900c20aac134803516062b3457c84b1058e195c582404f805a2ef417c804f00c3009c300806101062ac437b816d06762b0c2b5857f017a2ada030cacd0dee0cec2b5857f0aea2be405e8b04809f10043058571013a00d6041837302da2ac2016c03b028e3602015c0070056000a004c007006a000c004802b177a096402b80bf06b20aac0138061076a1bdc1078099104e0be46168a17005a013c0194061977a015c25b805d04b20dbc53180c7041e0be44138e17142e30b457c8ab7009f0c140b740338ca62b0a016c653160900ae5ef837d005a100c141802a805b1944015c02d05f60bc2004c007006a000c0048bbd0066013c015802700ae02fc17c86f7013100ae12c841f1b1a09ec3088a17004a008400d8c230c9a194c161802a809f2ef41b7802700ae017405f84b7009e0b1453182f91c2e031c55b808315f1013e5de80570caa0be42a6804e80af2b8c0418ab2809f10241b7805d096e298c19c81b50a7a0254582403580222c0408e8aec8067002400383588013001c001800917be000c1da83ad06fa01bc0168c671552223c120402d810a00d2004c009005a2a945558a9b01562a7404580911c2e2ab2016c0cf0c6d00265ef84211d0e00846b94007800e35340038033028a131c049802d00060df40ee804f076a015c0308075017628ac6338009155101d60a284c70126008c534800916b50186001800700660774016804f00ae01d40308407076a111c0a280f907c60dbc03e8a29144a2a545558aa9153a2a5c02d85550ca609442bf82a9155a013444c84b90976217442f87a30fd21f4c15780051ca2073c0e88439087e08ec27e87fd0f521bac3e7822b057a0bac183832e80fb015c223810a80eb0ed41be81f900fa02ec6338075155101f60118b5b00eb411c1e1845b0602054a030caa701762d5202bc04f076a111c32b8c24809f111c0a284c70126013c5e58a2b154e2aac02b8e1703aa095c5568d13045e1554030836b06ce402c55782df0a6a1c4437882750cba288c81d8ef080c3270c03a4057888e2f2c55580ab0861013e2238145098e19442be825b0c16039c18584250e3e013c0ea8c651a2609d41478c7100ae01d403082fc80eb28ac0c6406180ea018416985350e2215544dd407581022ac456481390edd015e1748120809f131c0a2857d009e31c402b83e3007202b4169404f8cae0302019c0071a9a00ca026c6011caa2262019c02d000e000c1f1837d06de00cc05d8a99154e017420384bd00ea0ed46338aa91aea194c54a8aad02d21804752885900fa2a7412b804f0aaa116c026407d84a2404a03ac0bb15322a9c25e840700ba0f8c1b78075152a05a403e8e17155a18045318535155e0c7c027c04f1b6e2a5a03ec0bb152a2a9c54c8a9d186e1f9461681b3009e3bf454b40758176356c54e82511e120d245564033805a001c00181dd00660ed403a8375155501d600181dd000e00b401983b500ea356c03e80b480eb000c0ee8007005a00cc1d78075166e35d405a407580060ed4016800707c60df408281b300ea195c58b4075849e195c0c08adb15e221e4561403380662aac54c83690ca22ab4553840707c614d432b84291552202440387e710023fac5e48a9d1ab62a52019c3e30066013c03a8d5b04ae2f2c32c83fd0c161c04319856b054602044ed87e905122b0203ac3e306fa0dbc05481051aea09e458c8af316aa2b747d6824f1f5e12f460787690fbe057c7d0830500ea17fc44a40a997ea09f483e4033829e41bc6ad81d504ae01045e58ddd0c1609d413b828f03a6034c0e0866f01d500b6003800303ba00b42b280191cfa112c0a284c1012604448448175061202a406f8033016602c40558a9c8167152c8148257045e345c67086a3025a325c7ab40a982220c242b280250a9605d481481450982024c6ee827501ee0b7c1b38f568067037c555402d800e3534001802d000e077405d80b1015200cc0558a9d1ab6385c54a8aad01662a8406180c11e86) (ReplayFast.packedGroup 6 0x2fc31a805f104a023c0a080bd0246083403a871118120bb4379824d009e377c0f4886b0e0e26fa004c575067500160b9800b017a01c41468071001602f41fc81dd01c6194403780051ede115c2aa800917320e342ca8589015e006460d8437099210942a440099ee2021432880a90116022422b83f9005e016c1d683b701020dc40248f430fe61e5400a825b0c16379c0e68027017d0016027824f05521944054809700fa041c3b887690f4a1fc432b8085000a0eb41db8f4301010016305865704b60fe4002838b071e18cc009801b1d2d00162b580091bd200144e985d5139901c60058063019a02f4038807d1ede022c1fb84570c020fd412a80fd10f21dc405f88611c3e1bac3124071805e018c77280cc80c7000c054400b81760334037800b17ea01c403e855507fa018c21c8e850ad2096c305827d009e3a5438084f880c701bc005807100fa2fd403183830fca1fc47a180810fde1dcc61687750aaa038c0ee83ef10320c9c027824d18ca34d43058d9f023209ac1478277060a02fc07b811d0106072a038c06f00162fd40318dcf0fca1fc47a187eb187204ec21e83ef010201c427586f30cb201d2005c65706fa211403b800b00e312dc258808b14ce02fa005c60b04b6196403a8077027610f432b83ef0016209c37984ea801704ec042837d108a0eb40318417001630b440088030122022c53380bf0a621c44148851500e20cda048c13b0112379c6da80bf060a10642c3407780fa155432b808506fa211407183ad03ba01bc12d860b0cb2367c08c80bf00ee35c4431828f04ee03dc0e581c9028a2e1c66b8f290cd23b2a03bc3ef009e15ec03b808b049e21e203bc14500ee10e404d4083828a022a031c37d001602a200ec13f0039010e04880a8805310747cf888d021a1522000c0a90002020200ec09f01e1003e6ad825b1f3e3a1c17a8657004205c408140038ca2000c0078bcd01b9000e06b80b70016047c02f801d0086000c0148e1700c601f437b825507ea013c0428f3b0aee3f543b84029823e095406b805f003a000c05b80430a9e0fd40ad80290ee21da43b687d5185a1e0c70b80e900fa022c37b804f01560aa40448d9b066a02840af81d880c7117c079854f077a27f42f784ac808702fc70b811f003a013c03e82ed0261007600583f703be002c22b80b70aaa0fdc00e8063008603cc71390410786409406884a70e9e323a031c11f07ea035c12a80290ed230b40458129017d00a60318c90803b002c1fb8457077a0e3400d8f210b0a163c2b5811f1cb606a407480b70aaa00a400e83f501ae077460d8d6909f2045c375825501e21dc43b488610faa30b431383c70792048404181299bce3242041c05b010602b4024812c8243026404982a904f616ac682411f801604266bf802c81af035c3288bcd0212107c05b854f00163b3c235855114ce035c7b7882500fa01d4055813901021bbc6bc841100921dc43b488610fe23b441cf8653010a1734310410981ae19445e6865501ae002c05b8825021202fc0558139068201d2084cf6f00f903b62ac820d1f1603da06bc00b016e1d7401640b7848e003e6bf800b8ca2003c082800a801f05cc005c00f001602dc0a68d90816f1944091800b817a19440054079999e0682005c24700f202dc0668653001e342c1f6806100fa021404585750caa01d407d882f104e2184616812917a20f14005811e816f01e4123865300c203340078e81030613340a384b5011e00ec68581dd01ae038c03e808108f2315407682df047202dc21c82ad009e04dc09040d7801e051c685807d0caa04241ca8e81083e146c308827b01ae3632098c65500e9047e0b08775185a01cc0b7826b060a09647bc4109826e01d429f86ef03c501e63288109005a003c03080cd017e01f40b280790116047c2588f25104e30b412c81ba80f301bc03c4109801e3124016400f8ca2003a036c02500ad003e05e80cd02a600b40078081082202ac0ee810900c204c405f806d00fa385c012804e82630fb41b78d4d00fa0d1c045812502d236dc30c8d9a821302ac084807d087a04c470b8655009e01d40ac8e5082130ffc12c8d8d003601a202ac56b0675003e05e80cd001e017c03780bb17bd003e70b802d0156194c06680bd009e15fc1b783ed0b3e003c012807c801f106c03783ff0c22096408481f11a9a06740a7808b031e13bc030800f02c2270430d89c6801f0ffc0378061001e022c02a80bf082a36ea007c3ff03ba038c00784c71a460034043807482b320b45c44153820a05ca0a7c3ff032902d682780b50aee0172096c27b025904e61298e17009d04b601780890fbe35543ad412b820e027e61d809e82531bbc30f40e5898e0392080cc4900f903d612780f481ff30b407f8100824f15fc72882512029048e082802c824309441a2411d882a0a92006c5530019046e12f8a528233075c6fa411187e6180412a8b78821f0fc4136410b9c7a2f22083c3f30c9504063ba8c2d00e60a2c0804105819a02ec05e40fd87ea09c207ac255163103c612a8f4c81d70ffc15d869f0d4a3f2a001c003047903a6001823e81cf000c5c840e380062952070c00314e9037e0018a8e81bb000c5c240cf80061512066c0031685032e0018bf08193000c60c40c78006307a062c00317c1030e0018bb28183000c60a40bf8006))) (q (q (ReplayFast.packedGroup 6 0x57c182888d110a0204008c7f70151001e002807d000602fc0198009005a01641f98007001a0204008882501e6356c045804f1f5e0bb43b48075185a3dd41b582210ab201440e480a902be18046bd86ed0199004600180330962018400085330ca2385c066812b009d00360018d75006500260018bbd0065001e09a821b104a0182002c003006607740028f7704fe0002002c003006610841408fdb000601f4002802d0066399403081350ca2033409c83f10116195470b8075009e0bfc07d400580060fec14180328007001400180be800b008c00483ff188a0014003800d0022013c2bf80bc8023013c003800d0046002400280630c02004400a806107da0ffc0a884cf0026335200ac02300123534059400d8046002422e800c8023001c01180091a16001403a808701550036004802307fe001430b803f08ae3c040c98e1e800f002401183ff188a013c32d80110012130401183ff001a342c15d8007015500460118009000a15ac05280b4800f0aa400282510046002430b825913a2167c58585670b3a158c71281d28007008c00180070201000e003807d000a00541f6836f00460ffc00880ab082a000c05480610c0236ec045814b08aa013c075812f0552094412c89a2802710e437581268023008c6a68009800e01f2002c023000a001c066807d0802076c13385b90296311c06a4005809e002400280dd000e030401e83ff00d2013c004800504c60372004c00504d200b2003c005005a001c00480670035001e00380130192006c01b80c3087a037c008803900120774031800309a60aa409e8259004a02540a1806b00ca0f441e98019022604646e380ed018e1c2438886f3137d00960b4822d0415006e0048743000e35fc5944011800e004400d8e2104d22ca200dc0cb1b960172008c007002209a4066401186fa002400380450195001e0048007002200940318601082e016c01380370dee0fc405680350962006a01bc811001100460048811004a0044031860107e2002402d86f71afe01741288007006e3864744402580c6180400484171c421f5c0f286f7188a0f4c077826307e2218c0ea830503a619a412e856b0c3e216442e8ce30fd20102008c00900de0dbc6bf8007002200f413181e5188a02741e986f701ce218c38081d518c20d4406988e0802300244088d7f06de017412886f701620aa412c890b1fc223e2004cd7f002200940048013002201840128009026e02f406682690156021405f84b10a660b1c0274037817201b4056400981561bdc0318601010a002405e402584b200440318d7f006e180437b80ab017a0094027803d03aa08d402a81fe804f00940138056806f195c066402789620fac1b78601004d004601b8063082e016c01d8137002203143008047009a012472480b280931bdc1f8812709b2006a023c03b022e360a01dc03b00c1006e1b78e55003500ee01d8d81028e00dc066808b02c2018c20b83f10c021bdc44b8859104e3c94107852d0076077403782591afe01a41e683d107a6046402381d503de35c461180e3017e01e429340478c02013c00d80bc806f00ec6eb40279c5a0692009c0cd0026009c03180370c16098420084d31bae311c035803b02ae15c402780bd01020fac0248dad0cae0212020c09910ae027201bc269004f00140098510804700140164013800a00b4003c8110026000c2a78007002a0df401181e70129008e2a78003000e004c00a81dd00c602640128093188a0f341e881b907a600f437b860101c2015408a401b84a23f22009c811015612dc0318417002a077402d812513420eb4009836706c60dac00d84190746415a00dc43d07d60dbc70a87b30de613ac41387c70c02195c0114013802a153c21e8037134204940448097096e018c1f5836f0332141400981c901b6028c3bf87830f0e30b4415810f1996366c4d384eb02ce0c5418d86f3019e20f440f801b0046195c70a401b8a0a0e5423c905108e60f444f48c451e91004e00a843d006e26840928089096e018c20b83eb06fa0dbc0cc850500b6057c4ee8d9b0d221e5c3cc8c2d0f3a1e0c1e58827021e029c30184eb0d160aa437980cf107a1f642c085c9059e1964066400782ea050c0098745000e38cc62b4015817a0014084401386d6012a003c1431da606ba002c013000e001400d807d0982151c22d8d2102e500160028c910026182c00a808b096e086c0ee80e307e6018c20b800700de09cc2a780f304b60464013804f1f5e093c3b887690faa03fc0af81c906ba0dac1b3836300ea0b7c379808d08f6036419880211b11009e009860b00de096c08c827301e6001c2a780151356319408d8d35017a09ac33983050cae0214013815f051e0722013c0150436022c03184170c6a001c6bd87970f321fd43bc86f500e602040238e40802b001c02f806f0029004e00d80070026130402f806f0a8e054c62c8bde80370014648401380fa001c002805f00de02ac00980159cfa2f7a009c1dd00c603341f9800700b6022c25b807f00c2041410980810fee2164088400b89623e3a003c0bf00de00140558273000e01f425883f301e607740718063027e002c0458169002601d42ac836b0392335c00a87691f5e013c02081d504ae270c06981a106a6090a00ac417112e1804066825b01fd004e0fb85310215002e03e813f01e6) (ReplayFast.packedGroup 4 0x3412780750e22182c6ba825b023202040f485c50b52278a006c0090059002e8448002800f0184000c005000600040278c431c2e010a000c005000e066400580010115002e00380030086108c14080f90ca63cf467c828500f600840154007800a312400480050332001c016824f01560aa4097800503b6002c4d18293135a0d7c03a8553036226ba005c0ab025e3d447f082b305760bdc4d482cb0cd213f42a3855300ea1c8c1af82d4800f0554000c001026600b2000c1dd0006038c005865107fa000420e8dd5000e039405e81f3032d002e0168031049e038c00181dd019a010c078828108460a1467c877100f6061400f80170faa002c055845b02920622005c2a9139204c2003c41d1baa03940038e390085001e10b8053075a021413e802c8007000c0194005800600cc0028007177a100c09180610506010a003c0050ca2001c001800f0065001e00180331aea0002002c003000a02fc00380ab0022022c03e800d019a00cc09286510152104c2588f9f05ea0c140af8cc70cb21e5403a883500150046001800d019a1944019802905ea05c4000400d8006001405f807d000e02ac004802d005e12c400e853100ea14cc03080fd0ed204ec02c83f101c600cc0ee8013011600340b88081036e0042009c00300b200cc6168d95198e)) (q (ReplayFast.packedGroup 2 0xb41fa8059000201d43fb800e80030774001800b001a002432a802d01c6000405f80a907ea018430081050aae0dac7b7808b002237540408371081a216422b8c630b1602ac07a8222802309e4001400f90b2058a005c00b000d0036003800d009e356c001400d8cae1964003800b017e194405480850006) (ReplayFast.packedGroup 1 0x1a0334002800304f2001c001866d1baa000c0068009005a0414045808107ee000414180a88003002c05f84bd0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25095 : (runProg 6 (evenMask 217) (s25095,get4 s25095 0) p25095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h30 h68 h85 h88 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z5714,Z933,Z933⟩,⟨(R u101 Z1941 101),Z7756,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u8 Z357 8),Z3859,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u88 Z1184 88),(R Z6370 u104 104),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u108 Z2250 108),(R u57 Z2948 57)⟩,⟨⟨Z642,Z4336,Z642,Z642⟩,⟨(R u91 Z1429 91),(R (R Z6787 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2380,Z3201⟩,⟨⟨Z761,Z4648,Z761,Z761⟩,⟨Z1733,Z6997,Z1733,Z1733⟩,Z2563,Z3413⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z5846,Z1004,Z1004⟩,(R u101 Z1999 101),(R Z2775 u56 56)⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6722 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2269 108),(R u121 Z2980 121)⟩,⟨⟨Z676,Z4416,Z676,Z676⟩,⟨(R u30 Z1511 30),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2429,Z3259⟩,⟨⟨(R u8 Z786 8),Z5020,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1799,Z7192,Z1799,Z1799⟩,Z2591,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1077 85),(R (R Z5972 u4 4) u68 68),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R Z2138 u44 44),(R Z2831 u56 56)⟩,⟨⟨Z511,Z4156,Z511,Z511⟩,⟨(R u27 Z1365 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u101 Z2304 101),(R Z3075 u44 44)⟩,⟨⟨Z698,Z4492,Z698,Z698⟩,⟨(R u27 Z1565 27),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2455,(R Z3288 u56 56)⟩,⟨⟨(R Z824 u72 72),Z5216,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1875 37),Z7297,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2642,Z3570⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3816,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1131 85),(R (R Z6012 u4 4) u68 68),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2159 108),(R u57 Z2917 57)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4247,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1394,(R (R Z6763 u4 4) u68 68),Z1394,Z1394⟩,Z2345,(R u121 Z3142 121)⟩,⟨⟨Z726,Z4568,Z726,Z726⟩,⟨(R Z1631 u24 24),(R (R Z6881 u4 4) u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u121 Z2516 121),Z3326⟩,⟨⟨Z896,Z5492,Z896,Z896⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7465 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2670 u56 56),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z941 27),Z5760,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),(R Z7772 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u1 Z411 1),Z3863,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1229 88),(R Z6570 u104 104),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u108 Z2256 108),(R u57 Z2952 57)⟩,⟨⟨Z654,Z4360,Z654,Z654⟩,⟨(R u85 Z1487 85),(R (R Z6791 u4 4) u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2388,(R Z3208 u94 94)⟩,⟨⟨Z768,Z4668,Z768,Z768⟩,⟨Z1752,Z7037,Z1752,Z1752⟩,Z2573,Z3432⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1013 u4 4),(R (R Z5955 u4 4) u68 68),(R Z1013 u4 4),(R Z1013 u4 4)⟩,(R Z2032 u56 56),(R Z2779 u56 56)⟩,⟨⟨Z485,Z4088,Z485,Z485⟩,⟨(R u30 Z1324 30),(R (R Z6727 u4 4) u68 68),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u108 Z2273 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z680,Z4432,Z680,Z680⟩,⟨(R u30 Z1515 30),(R (R Z6845 u4 4) u68 68),(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2433,Z3264⟩,⟨⟨(R u8 Z792 8),Z5100,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1815,Z7251,Z1815,Z1815⟩,Z2600,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3780,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5993 u4 4) u68 68),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2143 u44 44),Z2843⟩,⟨⟨(R u27 Z528 27),Z4180,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1378 91),(R (R Z6747 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2313 101),(R u108 Z3095 108)⟩,⟨⟨Z704,Z4516,Z704,Z704⟩,⟨(R u91 Z1580 91),(R (R Z6869 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2464,Z3293⟩,⟨⟨(R Z828 u72 72),Z5376,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1885 37),(R Z7362 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2647,Z3577⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3821,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1140,(R (R Z6020 u4 4) u68 68),Z1140,Z1140⟩,Z2168,(R u121 Z2931 121)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4276,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),(R (R Z6770 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2353,Z3155⟩,⟨⟨Z739,Z4588,Z739,Z739⟩,⟨Z1651,Z6901,Z1651,Z1651⟩,Z2537,Z3372⟩,⟨⟨Z905,Z5600,Z905,Z905⟩,⟨(R u37 Z1909 37),Z7526,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u120 Z2678 120),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z5772,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),Z7791,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z6622 u104 104),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u108 Z2261 108),(R u57 Z2956 57)⟩,⟨⟨(R Z668 u69 69),Z4376,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1502 30),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2401,Z3219⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨Z1762,(R Z7129 u104 104),Z1762,Z1762⟩,Z2582,Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1022 88),(R (R Z5959 u4 4) u68 68),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u121 Z2093 121),Z2797⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨Z1353,(R (R Z6731 u4 4) u68 68),Z1353,Z1353⟩,(R u37 Z2278 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z684,Z4448,Z684,Z684⟩,⟨(R u30 Z1524 30),(R (R Z6850 u4 4) u68 68),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2438,Z3270⟩,⟨⟨(R u8 Z797 8),Z5145,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1821,(R Z7268 u104 104),Z1821,Z1821⟩,Z2619,Z3515⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1113 30),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2148,(R u120 (R u88 Z2889 88) 120)⟩,⟨⟨(R u91 Z554 91),Z4200,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R (R Z6754 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2322 101),Z3105⟩,⟨⟨Z712,Z4532,Z712,Z712⟩,⟨(R u91 Z1590 91),(R (R Z6873 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2471,Z3303⟩,⟨⟨(R u1 Z840 1),Z5437,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 Z1891 101),(R Z7375 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2655,Z3598⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3830,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1172 u21 21) u24 24),Z6084,(R (R Z1172 u21 21) u24 24),(R (R Z1172 u21 21) u24 24)⟩,(R Z2194 u44 44),(R u121 Z2938 121)⟩,⟨⟨Z603,Z4296,Z603,Z603⟩,⟨(R u27 Z1402 27),(R (R Z6775 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2367,(R u30 Z3173 30)⟩,⟨⟨Z752,Z4604,Z752,Z752⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6922,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2548,Z3378⟩,⟨⟨Z920,Z5616,Z920,Z920⟩,⟨(R u37 Z1913 37),(R Z7543 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u120 Z2685 120),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z5778,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R Z7809 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2758⟩,⟨⟨Z471,Z3891,Z471,Z471⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6715 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2265 108),(R u121 Z2976 121)⟩,⟨⟨Z672,Z4396,Z672,Z672⟩,⟨(R u30 Z1506 30),(R (R Z6803 u4 4) u68 68),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2415,Z3245⟩,⟨⟨Z777,Z4708,Z777,Z777⟩,⟨Z1786,Z7167,Z1786,Z1786⟩,Z2587,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3755,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1033 88),(R (R Z5968 u4 4) u68 68),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z2117,Z2824⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,⟨Z1357,(R (R Z6738 u4 4) u68 68),Z1357,Z1357⟩,(R u37 Z2287 37),Z3052⟩,⟨⟨(R u30 Z688 30),Z4472,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1558 27),(R (R Z6854 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2445,Z3277⟩,⟨⟨Z813,Z5176,Z813,Z813⟩,⟨Z1847,Z7279,Z1847,Z1847⟩,Z2630,Z3542⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u88 (R u85 Z1124 85) 88),(R (R Z6008 u4 4) u68 68),(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,(R u108 Z2155 108),(R u120 (R u88 Z2900 88) 120)⟩,⟨⟨Z560,Z4224,Z560,Z560⟩,⟨(R u91 Z1389 91),(R (R Z6759 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2336,(R u121 Z3132 121)⟩,⟨⟨(R Z721 u94 94),Z4552,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1597 91),(R (R Z6877 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u108 Z2480 108),Z3313⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5459,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1896 101),Z7407,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2662,Z3613⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3840,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1177 85) 88),(R Z6318 u104 104),(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,(R u108 Z2201 108),(R u121 Z2943 121)⟩,⟨⟨Z618,Z4319,Z618,Z618⟩,⟨(R u91 Z1422 91),(R (R Z6779 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2376,Z3187⟩,⟨⟨Z757,Z4624,Z757,Z757⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6940,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2556,Z3386⟩,⟨⟨Z929,Z5667,Z929,Z929⟩,⟨(R u101 Z1937 101),Z7737,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u120 Z2691 120),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z5716,Z934,Z934⟩,⟨(R Z1957 u104 104),Z7763,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u8 Z362 8),Z3860,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1190 85),(R Z6372 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2252 108),(R u57 Z2949 57)⟩,⟨⟨Z643,Z4340,Z643,Z643⟩,⟨Z1446,(R (R Z6788 u4 4) u68 68),Z1446,Z1446⟩,Z2381,Z3205⟩,⟨⟨Z763,Z4652,Z763,Z763⟩,⟨Z1734,(R Z7010 u104 104),Z1734,Z1734⟩,Z2565,Z3415⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1010 u4 4) u24 24),Z5852,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,(R u101 Z2000 101),(R Z2776 u56 56)⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2270 108),(R u121 Z2981 121)⟩,⟨⟨(R u30 Z677 30),Z4420,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1512 30),(R (R Z6842 u4 4) u68 68),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2430,Z3260⟩,⟨⟨Z787,Z5089,Z787,Z787⟩,⟨Z1812,Z7205,Z1812,Z1812⟩,Z2592,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5974 u4 4) u68 68),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R Z2139 u44 44),(R u120 Z2837 120)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,⟨(R u27 Z1372 27),(R (R Z6744 u4 4) u68 68),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u101 Z2307 101),(R Z3076 u44 44)⟩,⟨⟨Z699,Z4504,Z699,Z699⟩,⟨(R u27 Z1566 27),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2458 u44 44),(R Z3289 u56 56)⟩,⟨⟨(R Z825 u72 72),Z5217,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1876 37),Z7301,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2644,Z3572⟩⟩,⟨⟨⟨Z272,Z3817,Z272,Z272⟩,⟨(R u88 Z1133 88),(R (R Z6014 u4 4) u68 68),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2160,(R u57 Z2918 57)⟩,⟨⟨(R Z588 u44 44),Z4248,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1395 27),(R (R Z6764 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2348,(R u121 Z3143 121)⟩,⟨⟨Z728,Z4572,Z728,Z728⟩,⟨(R u88 Z1640 88),(R (R Z6882 u4 4) u68 68),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u121 Z2523 121),Z3337⟩,⟨⟨Z898,Z5502,Z898,Z898⟩,⟨(R u37 Z1906 37),Z7483,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R Z2672 u56 56),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z5767,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1962 37),(R Z7773 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z429,Z3864,Z429,Z429⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z6572 u104 104),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,(R u108 Z2257 108),(R u57 Z2953 57)⟩,⟨⟨Z656,Z4363,Z656,Z656⟩,⟨(R u85 Z1493 85),(R (R Z6792 u4 4) u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2389,(R Z3209 u94 94)⟩,⟨⟨Z770,Z4672,Z770,Z770⟩,⟨Z1759,Z7085,Z1759,Z1759⟩,Z2577,Z3433⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3745,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1014 u4 4) u24 24),(R (R Z5956 u4 4) u68 68),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,(R u57 Z2067 57),(R u120 Z2790 120)⟩,⟨⟨Z495,Z4096,Z495,Z495⟩,⟨Z1331,(R (R Z6728 u4 4) u68 68),Z1331,Z1331⟩,(R u108 Z2274 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u30 Z681 30),Z4436,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1516 30),(R (R Z6846 u4 4) u68 68),(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2434,Z3265⟩,⟨⟨(R u8 Z794 8),Z5101,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1817,Z7253,Z1817,Z1817⟩,Z2606,Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3783,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z5994 u4 4) u68 68),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 Z2144 108),Z2845⟩,⟨⟨(R u27 Z531 27),Z4184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R (R Z6748 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2316 101),(R u108 Z3097 108)⟩,⟨⟨Z706,Z4520,Z706,Z706⟩,⟨(R u91 Z1584 91),(R (R Z6870 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2465,(R u120 Z3295 120)⟩,⟨⟨(R Z829 u72 72),Z5381,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1888 37),(R Z7371 u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2649,Z3578⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3822,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1148,(R (R Z6022 u4 4) u68 68),Z1148,Z1148⟩,Z2170,(R u121 Z2932 121)⟩,⟨⟨Z592,Z4280,Z592,Z592⟩,⟨(R u27 Z1399 27),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2354,Z3158⟩,⟨⟨Z747,Z4592,Z747,Z747⟩,⟨(R u88 Z1652 88),Z6907,(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2541,Z3373⟩,⟨⟨Z908,Z5601,Z908,Z908⟩,⟨(R u37 Z1910 37),(R Z7540 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u120 Z2679 120),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z5773,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),(R Z7804 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z6624 u104 104),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,(R u108 Z2262 108),(R u121 Z2973 121)⟩,⟨⟨(R Z669 u69 69),Z4380,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1503 30),(R (R Z6800 u4 4) u68 68),(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2404,Z3220⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨Z1763,Z7133,Z1763,Z1763⟩,Z2583,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1026 88),(R (R Z5960 u4 4) u68 68),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u121 Z2096 121),Z2804⟩,⟨⟨Z504,Z4120,Z504,Z504⟩,⟨(R Z1354 u94 94),(R (R Z6732 u4 4) u68 68),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u37 Z2281 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u30 Z685 30),Z4460,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1525 30),(R (R Z6851 u4 4) u68 68),(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2439,Z3271⟩,⟨⟨Z804,Z5146,Z804,Z804⟩,⟨Z1824,(R Z7269 u104 104),Z1824,Z1824⟩,Z2621,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1114,Z1114⟩,Z2150,(R u120 (R u88 Z2892 88) 120)⟩,⟨⟨(R u91 Z555 91),Z4212,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R (R Z6755 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2329,(R u57 Z3106 57)⟩,⟨⟨Z715,Z4536,Z715,Z715⟩,⟨(R u91 Z1591 91),(R (R Z6874 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u108 Z2473 108),(R u120 Z3304 120)⟩,⟨⟨(R u65 Z859 65),Z5438,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1892 101),Z7385,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2656,Z3602⟩⟩,⟨⟨⟨Z326,Z3833,Z326,Z326⟩,⟨(R Z1173 u24 24),Z6216,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z2195 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u108 Z604 108),Z4304,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1403 27),(R (R Z6776 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2368,(R u30 Z3174 30)⟩,⟨⟨Z753,Z4612,Z753,Z753⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6924 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2551,Z3380⟩,⟨⟨Z922,Z5636,Z922,Z922⟩,⟨(R u37 Z1914 37),Z7562,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u120 Z2686 120),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z5782,Z985,Z985⟩,⟨(R u101 Z1996 101),(R Z7810 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2762⟩,⟨⟨Z472,Z4052,Z472,Z472⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6716 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2266 108),(R u121 Z2977 121)⟩,⟨⟨Z673,Z4400,Z673,Z673⟩,⟨(R u30 Z1507 30),(R (R Z6804 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2418,Z3251⟩,⟨⟨(R u8 Z782 8),Z4724,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1787,Z7178,Z1787,Z1787⟩,Z2588,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u68 68),(R (R Z5969 u4 4) u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,Z2126,(R Z2827 u56 56)⟩,⟨⟨Z508,Z4144,Z508,Z508⟩,⟨(R Z1358 u94 94),(R (R Z6739 u4 4) u68 68),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u37 Z2290 37),Z3063⟩,⟨⟨Z689,Z4476,Z689,Z689⟩,⟨(R u27 Z1559 27),(R (R Z6855 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2449,Z3280⟩,⟨⟨Z816,Z5177,Z816,Z816⟩,⟨(R u108 Z1852 108),Z7283,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2632,Z3564⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 (R u85 Z1125 85) 88),(R (R Z6009 u4 4) u68 68),(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,(R u108 Z2156 108),(R u120 (R u88 Z2903 88) 120)⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨(R u91 Z1390 91),(R (R Z6760 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2339,(R u121 Z3136 121)⟩,⟨⟨(R Z722 u94 94),Z4556,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1598 91),(R (R Z6878 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2485 u104 104),Z3317⟩,⟨⟨Z883,Z5467,Z883,Z883⟩,⟨(R u101 Z1898 101),Z7408,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2663,Z3614⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3841,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z6332,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,(R u108 Z2203 108),(R u121 Z2945 121)⟩,⟨⟨Z621,Z4320,Z621,Z621⟩,⟨(R u91 Z1423 91),(R (R Z6783 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2377,Z3192⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6955,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2557,Z3390⟩,⟨⟨Z930,Z5671,Z930,Z930⟩,⟨(R u101 Z1938 101),Z7738,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u120 Z2692 120),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5736,Z935,Z935⟩,⟨(R u37 Z1959 37),(R Z7770 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u8 Z368 8),Z3861,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1193,(R Z6538 u104 104),Z1193,Z1193⟩,(R u108 Z2254 108),(R u57 Z2950 57)⟩,⟨⟨Z644,Z4344,Z644,Z644⟩,⟨Z1447,(R (R Z6789 u4 4) u68 68),Z1447,Z1447⟩,Z2382,(R Z3206 u94 94)⟩,⟨⟨Z764,Z4656,Z764,Z764⟩,⟨Z1735,(R Z7013 u104 104),Z1735,Z1735⟩,Z2570,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1011 u24 24),(R (R Z5953 u4 4) u68 68),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z2009 u104 104),(R Z2777 u56 56)⟩,⟨⟨Z482,Z4080,Z482,Z482⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6725 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2271 108),(R u121 Z2982 121)⟩,⟨⟨Z678,Z4424,Z678,Z678⟩,⟨(R u30 Z1513 30),(R (R Z6843 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2431,Z3262⟩,⟨⟨Z790,Z5091,Z790,Z790⟩,⟨Z1813,(R Z7207 u104 104),Z1813,Z1813⟩,Z2593,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5976 u4 4) u68 68),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R Z2140 u44 44),(R u120 Z2839 120)⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1374 27),(R (R Z6745 u4 4) u68 68),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u101 Z2310 101),(R Z3077 u44 44)⟩,⟨⟨Z701,Z4508,Z701,Z701⟩,⟨(R u27 Z1570 27),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2460 u44 44),Z3291⟩,⟨⟨Z826,Z5276,Z826,Z826⟩,⟨(R u37 Z1880 37),(R Z7312 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2645,Z3574⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3818,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u88 Z1134 88),(R (R Z6016 u4 4) u68 68),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2161,(R u57 Z2926 57)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4252,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1396 27),(R (R Z6765 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2350,(R u121 Z3144 121)⟩,⟨⟨Z733,Z4580,Z733,Z733⟩,⟨Z1642,(R (R Z6883 u4 4) u68 68),Z1642,Z1642⟩,(R u121 Z2525 121),Z3339⟩,⟨⟨Z901,Z5545,Z901,Z901⟩,⟨(R u37 Z1907 37),(R Z7523 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u120 Z2674 120),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3692,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z5769,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),(R Z7774 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6584,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,(R u108 Z2259 108),(R u57 Z2954 57)⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨(R Z1496 u94 94),(R (R Z6796 u4 4) u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2392,(R Z3210 u94 94)⟩,⟨⟨Z771,Z4676,Z771,Z771⟩,⟨Z1760,Z7091,Z1760,Z1760⟩,Z2579,Z3436⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨(R (R Z1015 u4 4) u24 24),(R (R Z5957 u4 4) u68 68),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,(R u57 Z2070 57),(R u120 Z2792 120)⟩,⟨⟨Z497,Z4100,Z497,Z497⟩,⟨Z1347,(R (R Z6729 u4 4) u68 68),Z1347,Z1347⟩,(R u108 Z2275 108),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z682,Z4440,Z682,Z682⟩,⟨(R u30 Z1518 30),(R (R Z6847 u4 4) u68 68),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2435,Z3267⟩,⟨⟨(R u8 Z795 8),Z5116,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1818,Z7254,Z1818,Z1818⟩,Z2616,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z5996 u4 4) u68 68),Z1095,Z1095⟩,(R u108 Z2145 108),Z2858⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R (R Z6749 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2317 101),(R u108 Z3098 108)⟩,⟨⟨Z708,Z4524,Z708,Z708⟩,⟨(R u91 Z1585 91),(R (R Z6871 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u108 Z2467 108),(R u120 Z3298 120)⟩,⟨⟨Z830,Z5433,Z830,Z830⟩,⟨(R u101 Z1889 101),(R Z7373 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2650,Z3579⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1169 u21 21) u24 24),(R (R Z6026 u4 4) u68 68),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R Z2191 u44 44),(R u121 Z2934 121)⟩,⟨⟨(R u108 Z595 108),Z4288,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),(R (R Z6773 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2355,(R u30 Z3167 30)⟩,⟨⟨Z748,Z4596,Z748,Z748⟩,⟨(R Z1655 u94 94),Z6911,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2544,Z3375⟩,⟨⟨Z909,Z5611,Z909,Z909⟩,⟨(R u37 Z1911 37),(R Z7541 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u120 Z2680 120),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z5774,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),(R Z7805 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z6713 u4 4) u68 68),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,(R u108 Z2263 108),(R u121 Z2974 121)⟩,⟨⟨(R Z670 u69 69),Z4384,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1504 30),(R (R Z6801 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2406,Z3221⟩,⟨⟨Z775,Z4700,Z775,Z775⟩,⟨Z1765,Z7134,Z1765,Z1765⟩,Z2584,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1028 88),(R (R Z5962 u4 4) u68 68),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u121 Z2106 121),Z2806⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,⟨(R Z1355 u94 94),(R (R Z6733 u4 4) u68 68),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u37 Z2284 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z686,Z4464,Z686,Z686⟩,⟨(R u30 Z1526 30),(R (R Z6852 u4 4) u68 68),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2443,Z3274⟩,⟨⟨Z807,Z5147,Z807,Z807⟩,⟨Z1830,(R Z7270 u104 104),Z1830,Z1830⟩,Z2623,Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1115 30),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2152,(R u120 (R u88 Z2894 88) 120)⟩,⟨⟨(R u91 Z557 91),Z4216,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2330,(R u57 Z3117 57)⟩,⟨⟨(R Z718 u94 94),Z4544,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1592 91),(R (R Z6875 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u108 Z2474 108),(R u120 Z3307 120)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5449,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1894 101),Z7401,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2657,Z3603⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3835,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1175 85) 88),(R Z6264 u104 104),(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,(R u108 Z2197 108),(R u121 Z2940 121)⟩,⟨⟨(R u108 Z607 108),Z4308,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1404 27),(R (R Z6777 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2371,(R u30 Z3176 30)⟩,⟨⟨Z754,Z4616,Z754,Z754⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6926,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2553,Z3382⟩,⟨⟨Z924,Z5637,Z924,Z924⟩,⟨(R u37 Z1915 37),Z7563,(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2688,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5787,Z989,Z989⟩,⟨(R u101 Z1997 101),(R Z7812 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2771⟩,⟨⟨Z475,Z4056,Z475,Z475⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6717 u4 4) u68 68),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2267 108),(R u121 Z2978 121)⟩,⟨⟨(R u30 Z674 30),Z4404,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1509 30),(R (R Z6805 u4 4) u68 68),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2424,Z3257⟩,⟨⟨Z783,Z4728,Z783,Z783⟩,⟨Z1788,(R Z7180 u104 104),Z1788,Z1788⟩,Z2589,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),(R (R Z5970 u4 4) u68 68),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2135,(R Z2829 u56 56)⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,⟨(R u27 Z1363 27),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2291 37),(R Z3073 u44 44)⟩,⟨⟨(R u30 Z690 30),Z4480,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1560 27),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2450,Z3283⟩,⟨⟨Z819,Z5181,Z819,Z819⟩,⟨(R u108 Z1858 108),Z7287,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2639,Z3568⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1127 85),(R (R Z6010 u4 4) u68 68),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2157 108),(R u120 (R Z2906 u104 104) 120)⟩,⟨⟨Z577,Z4232,Z577,Z577⟩,⟨(R u91 Z1392 91),(R (R Z6761 u4 4) u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2341,(R u121 Z3137 121)⟩,⟨⟨(R Z723 u94 94),Z4560,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1606,(R (R Z6879 u4 4) u68 68),Z1606,Z1606⟩,(R u57 Z2490 57),Z3319⟩,⟨⟨Z892,Z5468,Z892,Z892⟩,⟨(R u101 Z1899 101),(R Z7445 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2667,Z3616⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u88 Z1180 88),Z6340,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u108 Z2205 108),Z2946⟩,⟨⟨Z639,Z4328,Z639,Z639⟩,⟨(R u91 Z1424 91),(R (R Z6784 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2378,Z3196⟩,⟨⟨Z759,Z4640,Z759,Z759⟩,⟨Z1712,Z6956,Z1712,Z1712⟩,Z2559,Z3410⟩,⟨⟨Z931,Z5711,Z931,Z931⟩,⟨(R u101 Z1939 101),(R Z7743 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2697,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z5746,Z936,Z936⟩,⟨(R u37 Z1960 37),(R Z7771 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u101 Z2732 101)⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,⟨Z1194,Z6554,Z1194,Z1194⟩,(R u108 Z2255 108),(R u57 Z2951 57)⟩,⟨⟨Z647,Z4359,Z647,Z647⟩,⟨(R Z1473 u21 21),(R (R Z6790 u4 4) u68 68),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2385,(R Z3207 u94 94)⟩,⟨⟨Z765,Z4664,Z765,Z765⟩,⟨Z1737,Z7031,Z1737,Z1737⟩,Z2571,Z3420⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1012 u4 4) u24 24),(R (R Z5954 u4 4) u68 68),(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,(R u8 Z2029 8),Z2778⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,⟨Z1307,(R (R Z6726 u4 4) u68 68),Z1307,Z1307⟩,(R u108 Z2272 108),Z2998⟩,⟨⟨(R u30 Z679 30),Z4428,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1514 30),(R (R Z6844 u4 4) u68 68),(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2432,Z3263⟩,⟨⟨(R u8 Z791 8),Z5097,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1814,(R Z7249 u104 104),Z1814,Z1814⟩,Z2594,Z3508⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5990 u4 4) u68 68),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2141 u44 44),(R u120 Z2841 120)⟩,⟨⟨(R u27 Z522 27),Z4168,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R (R Z6746 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2311 101),(R u108 Z3092 108)⟩,⟨⟨Z702,Z4512,Z702,Z702⟩,⟨(R u27 Z1571 27),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2462 108),(R u120 Z3292 120)⟩,⟨⟨(R Z827 u72 72),Z5301,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1883 37),(R Z7354 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2646,Z3575⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3820,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u88 Z1137 88),(R (R Z6018 u4 4) u68 68),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2162,(R u57 Z2929 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4272,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1397 27),(R (R Z6769 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2351,(R u121 Z3150 121)⟩,⟨⟨Z735,Z4584,Z735,Z735⟩,⟨(R u88 Z1649 88),Z6896,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u121 Z2529 121),Z3341⟩,⟨⟨Z904,Z5550,Z904,Z904⟩,⟨(R u37 Z1908 37),Z7525,(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2675,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z5771,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1970 37),Z7789,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z6620 u104 104),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,(R u108 Z2260 108),(R u57 Z2955 57)⟩,⟨⟨(R Z666 u69 69),Z4372,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1501 30),(R (R Z6797 u4 4) u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2394,Z3211⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨Z1761,Z7092,Z1761,Z1761⟩,Z2581,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1016 88),(R (R Z5958 u4 4) u68 68),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u57 Z2076 57),(R u120 Z2794 120)⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,⟨Z1348,(R (R Z6730 u4 4) u68 68),Z1348,Z1348⟩,Z2276,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u30 Z683 30),Z4444,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1522 30),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u30 Z1522 30),(R u30 Z1522 30)⟩,Z2437,Z3268⟩,⟨⟨Z796,Z5120,Z796,Z796⟩,⟨Z1819,(R Z7267 u104 104),Z1819,Z1819⟩,Z2618,Z3514⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1112 30),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u108 Z2147 108),(R u120 Z2886 120)⟩,⟨⟨(R u91 Z550 91),Z4192,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),(R (R Z6750 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2320 101),Z3100⟩,⟨⟨Z710,Z4528,Z710,Z710⟩,⟨(R u91 Z1586 91),(R (R Z6872 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2468 108),(R u120 Z3301 120)⟩,⟨⟨(R u1 Z833 1),Z5436,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 Z1890 101),(R Z7374 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2651,Z3593⟩⟩,⟨⟨⟨Z300,Z3824,Z300,Z300⟩,⟨(R (R Z1170 u21 21) u24 24),Z6044,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,(R Z2193 u44 44),(R u121 Z2935 121)⟩,⟨⟨(R u108 Z598 108),Z4292,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),(R (R Z6774 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2365,Z3172⟩,⟨⟨Z751,Z4600,Z751,Z751⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6917,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2545,Z3376⟩,⟨⟨Z918,Z5612,Z918,Z918⟩,⟨(R u37 Z1912 37),(R Z7542 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u120 Z2684 120),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z5776,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R Z7806 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2753⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z6714 u4 4) u68 68),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,(R u108 Z2264 108),(R u121 Z2975 121)⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u30 Z1505 30),(R (R Z6802 u4 4) u68 68),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2414,Z3234⟩,⟨⟨Z776,Z4704,Z776,Z776⟩,⟨Z1773,Z7165,Z1773,Z1773⟩,Z2586,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R (R Z5966 u4 4) u68 68),Z1030,Z1030⟩,Z2112,Z2817⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,⟨(R Z1356 u94 94),(R (R Z6734 u4 4) u68 68),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u37 Z2285 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u30 Z687 30),Z4468,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1554 27),(R (R Z6853 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2444,Z3276⟩,⟨⟨Z810,Z5156,Z810,Z810⟩,⟨(R u108 Z1846 108),Z7278,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2626,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u85 Z1122 85) 88),(R (R Z6006 u4 4) u68 68),(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,(R u108 Z2154 108),(R u120 (R u88 Z2898 88) 120)⟩,⟨⟨(R u91 Z558 91),Z4220,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R (R Z6758 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2335,(R u57 Z3118 57)⟩,⟨⟨(R Z720 u94 94),Z4548,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1596 91),(R (R Z6876 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2477,(R u120 Z3308 120)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5457,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1895 101),(R Z7403 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2661,Z3604⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3837,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z6312,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,(R u108 Z2198 108),(R u121 Z2941 121)⟩,⟨⟨(R u108 Z610 108),Z4312,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1421 91),(R (R Z6778 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2374,(R u30 Z3178 30)⟩,⟨⟨Z755,Z4620,Z755,Z755⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6936,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2554,Z3384⟩,⟨⟨Z927,Z5641,Z927,Z927⟩,⟨(R u101 Z1936 101),Z7735,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u120 Z2690 120),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z5788,Z993,Z993⟩,⟨(R u101 Z1998 101),(R Z7816 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2774 u56 56)⟩,⟨⟨Z478,Z4064,Z478,Z478⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6721 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2268 108),(R u121 Z2979 121)⟩,⟨⟨Z675,Z4412,Z675,Z675⟩,⟨(R u30 Z1510 30),(R (R Z6839 u4 4) u68 68),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2427,Z3258⟩,⟨⟨(R u8 Z785 8),Z4732,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1791,Z7182,Z1791,Z1791⟩,Z2590,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1073 85),(R (R Z5971 u4 4) u68 68),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2137,(R Z2830 u56 56)⟩,⟨⟨Z510,Z4152,Z510,Z510⟩,⟨(R u27 Z1364 27),(R (R Z6742 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2299,Z3074⟩,⟨⟨(R u30 Z691 30),Z4488,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1564 27),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2451,(R Z3285 u56 56)⟩,⟨⟨Z822,Z5192,Z822,Z822⟩,⟨(R (R Z1867 u68 68) u104 104),Z7288,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2641,Z3569⟩⟩,⟨⟨⟨Z247,Z3814,Z247,Z247⟩,⟨(R u85 Z1128 85),(R (R Z6011 u4 4) u68 68),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u108 Z2158 108),(R u57 Z2916 57)⟩,⟨⟨(R Z586 u4 4),Z4244,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1393 91),(R (R Z6762 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2342,(R u121 Z3138 121)⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R u30 Z1622 30),(R (R Z6880 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2511,Z3321⟩,⟨⟨Z894,Z5472,Z894,Z894⟩,⟨(R u101 Z1901 101),Z7450,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2668 u56 56),Z3617⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3858,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u88 Z1182 88),Z6362,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2222,(R u57 Z2947 57)⟩,⟨⟨Z640,Z4332,Z640,Z640⟩,⟨(R u91 Z1427 91),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2379,Z3198⟩,⟨⟨Z760,Z4644,Z760,Z760⟩,⟨Z1726,Z6995,Z1726,Z1726⟩,Z2560,Z3412⟩,⟨⟨Z932,Z5712,Z932,Z932⟩,⟨(R u101 Z1940 101),(R Z7744 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2700,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25095 ok25095)
