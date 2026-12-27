import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s14382 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953575585) (lf 70926084153425) (lf 9445453619753585475598)) (node (lf 83418980840616371656237060) (lf 14832738501) (lf 141304358887615) (lf 738678305187987488)) (node (lf 122608365609119) (lf 1810525) (lf 3424599) (lf 122608365609119)) (node (lf 1958063) (lf 131407277777095) (lf 98415820636174) (lf 1958063))) (node (node (lf 303109) (lf 7822338331541218279556) (lf 2056371) (lf 882783597659455502)) (node (lf 10805780629) (lf 14966972615) (lf 9482761497348356702400) (lf 990882084149657636)) (node (lf 1008894837821505688) (lf 9371954918371161194654) (lf 3244397) (lf 1008894837821505688)) (node (lf 33538661720085) (lf 7449960547) (lf 12013142076) (lf 33538661720085))) (node (node (lf 13355901063) (lf 4899528773) (lf 2089207) (lf 8781641049076476379150)) (node (lf 981886983952621714) (lf 16443482325) (lf 3293461) (lf 130849266335804)) (node (lf 88255274414894044026257412) (lf 141302345490593) (lf 1135032458745249859) (lf 88255274414894044026257412)) (node (lf 9076653869361316282518) (lf 110016824881924623630630956) (lf 5903624714399380570126) (lf 9076653869361316282518))) (node (node (lf 113260302033030) (lf 1695949) (lf 2072701) (lf 1062930883168305172)) (node (lf 14832378013) (lf 14295834777) (lf 3260741) (lf 1153030364848586822)) (node (lf 15637749927) (lf 130307766132963) (lf 9298185920734395400222) (lf 15637749927)) (node (lf 68723570860085) (lf 140203773485287) (lf 8117261024846317568014) (lf 68723570860085)))) (node (node (node (lf 548883) (lf 1153027620231119008) (lf 141303419347177) (lf 8191093037137563779086)) (node (lf 7822122132367603810436) (lf 1941709) (lf 9445881521099734106334) (lf 891800692518862880)) (node (lf 122608365592731) (lf 105181121531399715726917660) (lf 3277149) (lf 122608365592731)) (node (lf 16040452239) (lf 9076870068535266394278) (lf 1062947927880466446) (lf 16040452239))) (node (node (lf 4630814725) (lf 98530627489893313900199942) (lf 9224480056518695862450) (lf 8707745986390446866446)) (node (lf 1269787) (lf 14966972559) (lf 3318163) (lf 1071946878650286116)) (node (lf 1335331) (lf 1843297) (lf 3285391) (lf 1335331)) (node (lf 1098979476296319140) (lf 16040943843) (lf 135802840023108) (lf 1098979476296319140))) (node (node (lf 598041) (lf 7047028805) (lf 17249018089) (lf 8781713106670514438158)) (node (lf 51129505521691) (lf 16443416725) (lf 3244315) (lf 990899676335702084)) (node (lf 1026913085091496068) (lf 17248821409) (lf 1134990677302935576) (lf 1026913085091496068)) (node (lf 16711622837) (lf 110016824881924623227781164) (lf 666610815545278478) (lf 16711622837))) (node (node (lf 663567) (lf 1794255) (lf 68726792364093) (lf 738675006653104154)) (node (lf 18144022454287) (lf 1117015867118911640) (lf 3227975) (lf 1071977664975962192)) (node (lf 15637881001) (lf 134705812644005) (lf 1135012667535654956) (lf 15637881001)) (node (lf 95509714816837451367415836) (lf 9372026984762365821102) (lf 8781343811501069385742) (lf 95509714816837451367415836)))) (node (node (node (lf 1335429) (lf 1630403) (lf 1153054011731837160) (lf 882783596854083598)) (node (lf 14429642899) (lf 7449747535) (lf 2105473) (lf 1062937480238071840)) (node (lf 8191210140627843072142) (lf 8265136760400524181660) (lf 3211615) (lf 8191210140627843072142)) (node (lf 16107700398) (lf 128108608659657) (lf 1071955127537877012) (lf 16107700398))) (node (node (lf 11074183301) (lf 8486466157489772093634) (lf 16980549845) (lf 990869989521752078)) (node (lf 85232590957988797898440714) (lf 14430134419) (lf 3211535) (lf 107757508788284)) (node (lf 1859747) (lf 70925010313297) (lf 3187075) (lf 1859747)) (node (lf 1515671) (lf 2056427) (lf 122057803939920) (lf 1515671))) (node (node (lf 13758603397) (lf 15638012103) (lf 17114833147) (lf 738671708118220820)) (node (lf 33537319477269) (lf 14967038163) (lf 3178813) (lf 1071964470836330564)) (node (lf 11745435815) (lf 15772475619) (lf 7084360458003596869660) (lf 11745435815)) (node (lf 16711622825) (lf 1135039063399416012) (lf 8707529813608332689422) (lf 16711622825))) (node (node (lf 14161191059) (lf 1053962173398220994) (lf 141304224653533) (lf 891797393983979546)) (node (lf 52228882915343) (lf 6376087579) (lf 3195211) (lf 1071978764487606352)) (node (lf 15704998062) (lf 9003074085041039229092) (lf 9298167929425630068808) (lf 15704998062)) (node (lf 17114341567) (lf 62129856946281) (lf 7231844330904412749838) (lf 17114341567)))) (node (node (node (lf 1335443) (lf 97926681115943860034904130) (lf 2007219) (lf 1062927584633257998)) (node (lf 1253401) (lf 5302181903) (lf 9482770506747171700960) (lf 1044925280483246116)) (node (lf 4362346527) (lf 105784551419033653416149022) (lf 3178857) (lf 4362346527)) (node (lf 1532083) (lf 9150666052579047833768) (lf 135800424103968) (lf 1532083))) (node (node (lf 4764852231) (lf 8486466157489704943750) (lf 16443416757) (lf 1071934784022380558)) (node (lf 837756402579759250) (lf 14832804051) (lf 3178773) (lf 120952453726268)) (node (lf 29140078338083) (lf 141302345490653) (lf 1026913080728641576) (lf 29140078338083)) (node (lf 1564823) (lf 68726792478765) (lf 135805524607056) (lf 1564823))) (node (node (lf 1671324) (lf 876621) (lf 17114816747) (lf 891794095449096212)) (node (lf 10805813403) (lf 14430036119) (lf 3350935) (lf 999907975236288582)) (node (lf 1384489) (lf 59930430971941) (lf 9372080982320913285148) (lf 1384489)) (node (lf 16845889723) (lf 110621361578709332567834702) (lf 6051225688587089690638) (lf 16845889723))) (node (node (lf 1220629) (lf 7315529805) (lf 1153060609204256988) (lf 1062934181703188506)) (node (lf 88521357582479) (lf 16846151899) (lf 3342667) (lf 1153049056546455632)) (node (lf 1433647) (lf 9003074085041038983332) (lf 9298240000213807661152) (lf 1433647)) (node (lf 17114325167) (lf 70926084202577) (lf 8191075022739054264334) (lf 17114325167))))) (node (node (node (node (lf 286725) (lf 17248559295) (lf 141303419363561) (lf 7231862345302922264590)) (node (lf 99516339626131) (lf 1679557) (lf 141304358756543) (lf 8560027928508030550048)) (node (lf 122606218076311) (lf 51133398294557) (lf 3178845) (lf 122606218076311)) (node (lf 16040452263) (lf 128108608413863) (lf 882803942785318926) (lf 16040452263))) (node (node (lf 565253) (lf 8412634141899923931268) (lf 1859795) (lf 8117450176030667472910)) (node (lf 12416393365) (lf 16040714439) (lf 3162371) (lf 999889283538616356)) (node (lf 1008911880453079196) (lf 9371954918371161129118) (lf 3260781) (lf 1008911880453079196)) (node (lf 101716973625493) (lf 15906726115) (lf 16576544828) (lf 101716973625493))) (node (node (lf 13356032135) (lf 5436416071) (lf 2023655) (lf 9445723835731228196878)) (node (lf 1286173) (lf 14832803989) (lf 3326229) (lf 140746078945340)) (node (lf 88255274414894044227608580) (lf 17248821469) (lf 6641530511643681980440) (lf 88255274414894044227608580)) (node (lf 12953526453) (lf 110016382146554406048989228) (lf 6051198666989325418510) (lf 12953526453))) (node (node (lf 113261375774854) (lf 1679555) (lf 70926889492573) (lf 1071938082557263892)) (node (lf 14832345237) (lf 1117015867253227720) (lf 3293509) (lf 999920069864292432)) (node (lf 12416524453) (lf 128108474425541) (lf 1026919677798285356) (lf 12416524453)) (node (lf 68723570860077) (lf 9372026984762366017742) (lf 8191048001141289992206) (lf 68723570860077)))) (node (node (node (lf 77978150488493595035746308) (lf 565315) (lf 16175177961) (lf 8560027918612425900046)) (node (lf 7822230220957683957892) (lf 1695823) (lf 9445881521099734106302) (lf 990879885126402080)) (node (lf 7010483411371519295630) (lf 105181121517887267174711324) (lf 3293533) (lf 7010483411371519295630)) (node (lf 16040452239) (lf 9076843046387410583718) (lf 1071955127135223822) (lf 16040452239))) (node (node (lf 1220741) (lf 98531217785703672605851654) (lf 8389566517) (lf 8781532962685419290638)) (node (lf 85231410240267290920763402) (lf 7584096337) (lf 3326211) (lf 1153011673150914596)) (node (lf 11208532131) (lf 53332690051153) (lf 3309935) (lf 11208532131)) (node (lf 1098979476296319124) (lf 16846282987) (lf 108863664291910) (lf 1098979476296319124))) (node (node (lf 9740205152083657146372) (lf 7047094345) (lf 141303956185273) (lf 9445795893325266255886)) (node (lf 33537051025429) (lf 9003002017000365523092) (lf 3277083) (lf 999906875724660804)) (node (lf 8412526037914533249156) (lf 1153045214564941984) (lf 9298023787849274884120) (lf 8412526037914533249156)) (node (lf 12953526441) (lf 9298240007368016167116) (lf 8117234003248553295886) (lf 12953526441))) (node (node (lf 663585) (lf 1925327) (lf 141304224768237) (lf 8560027925209495666714)) (node (lf 52229017165851) (lf 1794139) (lf 3293511) (lf 1153042459476590672)) (node (lf 1044936279962468516) (lf 128108474179749) (lf 1135032458745249836) (lf 1044936279962468516)) (node (lf 95509714830349899516968988) (lf 9372026984762097385646) (lf 9445426598155821203470) (lf 95509714830349899516968988)))) (node (node (node (lf 1597573) (lf 1728707) (lf 2023669) (lf 78070694772750)) (node (lf 10671546503) (lf 5436465167) (lf 141304359002353) (lf 1071944679627030560)) (node (lf 8191210140077751713934) (lf 9298167940976811278492) (lf 3318163) (lf 8191210140077751713934)) (node (lf 131954281660584) (lf 128108608430249) (lf 98416626106394) (lf 131954281660584))) (node (node (lf 13221666949) (lf 7896134315035445444742) (lf 16980549813) (lf 999877188910710798)) (node (lf 85232590957989897410068490) (lf 8043744303020015894674) (lf 3260687) (lf 990899676335603772)) (node (lf 1351717) (lf 70925010313249) (lf 3219847) (lf 1351717)) (node (lf 1564851) (lf 1941613) (lf 135804584968272) (lf 1564851))) (node (node (lf 1278084) (lf 15638012101) (lf 16980599019) (lf 8560027921910960783380)) (node (lf 51129505521685) (lf 14430134471) (lf 3277117) (lf 1153029265336959044)) (node (lf 15503532199) (lf 15504007331) (lf 9298023790048298139676) (lf 15503532199)) (node (lf 16711622809) (lf 1135037413930598604) (lf 8781316789903305113614) (lf 16711622809))) (node (node (lf 10403111059) (lf 1679437) (lf 1153060609606975724) (lf 990876586591518746)) (node (lf 88521357615247) (lf 14967087323) (lf 3244363) (lf 1153043558988234832)) (node (lf 15704998050) (lf 8707908163813707907236) (lf 8855464086054305038408) (lf 15704998050)) (node (lf 12819325103) (lf 70926084202605) (lf 7305631307199385174030) (lf 12819325103)))) (node (node (node (lf 873787397950718084) (lf 97926090784102505085681668) (lf 2056439) (lf 1071934784022216718)) (node (lf 2214797333) (lf 7449862223) (lf 9482770506747171700928) (lf 882795692287361060)) (node (lf 4362346521) (lf 105785658223678075989245982) (lf 3211625) (lf 4362346521)) (node (lf 1466531) (lf 9150666052578913616040) (lf 98417297195044) (lf 1466531))) (node (node (lf 10134610055) (lf 1646665) (lf 9298276040562678857908) (lf 1152999578523009038)) (node (lf 981871590655615122) (lf 14295916741) (lf 3195157) (lf 122052099571772)) (node (lf 88255274414894044227608610) (lf 123710025212065) (lf 98960543219756) (lf 88255274414894044227608610)) (node (lf 2023615) (lf 68727060930661) (lf 130853897093200) (lf 2023615))) (node (node (lf 13691486340) (lf 876623) (lf 17114816699) (lf 990873288056635412)) (node (lf 10537361557) (lf 122609976533143) (lf 3178821) (lf 1044943972181082182)) (node (lf 7046766629) (lf 57731139018789) (lf 900806791724892190) (lf 7046766629)) (node (lf 16845856923) (lf 110621361578709332567638062) (lf 693632411967373326) (lf 16845856923))) (node (node (lf 83417800140907063963435012) (lf 6241755205) (lf 2089087) (lf 1071941381092147226)) (node (lf 122606352326807) (lf 14967070875) (lf 3178833) (lf 1071986461069115472)) (node (lf 1433767) (lf 1892455) (lf 806232303759261710) (lf 1433767)) (node (lf 17114325151) (lf 70926084186217) (lf 8560009904213916385294) (lf 17114325151))))) (node (node (node (node (lf 155655) (lf 12953526433) (lf 16175194345) (lf 738668409583337486)) (node (lf 99516339658901) (lf 15906611405) (lf 140204578824415) (lf 87966299422752)) (node (lf 105014032031887) (lf 68725987057749) (lf 3195229) (lf 105014032031887)) (node (lf 12819226767) (lf 131407143526599) (lf 98415820800014) (lf 12819226767))) (node (node (lf 2483200005) (lf 8412670172895966150788) (lf 1859763) (lf 8191237152325639897102)) (node (lf 12416458905) (lf 13893165199) (lf 3227907) (lf 1044925280483409956)) (node (lf 1008911880453079192) (lf 9371954918370892693662) (lf 3309933) (lf 1008911880453079192)) (node (lf 134702322458773) (lf 16846266603) (lf 130853897093180) (lf 134702322458773))) (node (node (lf 891803995751956615) (lf 7047028807) (lf 2023639) (lf 8707863079980758712334)) (node (lf 18143888236565) (lf 16443416773) (lf 3162395) (lf 891820483728162884)) (node (lf 810740302977712260) (lf 15101304993) (lf 9371648634557661675544) (lf 810740302977712260)) (node (lf 12416622761) (lf 110016824881924623630434348) (lf 666610814203101198) (lf 12416622761))) (node (node (lf 113261375897743) (lf 1794253) (lf 70926889492541) (lf 1153002877057892372)) (node (lf 990879889489084564) (lf 1008923978503880856) (lf 3162439) (lf 1044956066809086032)) (node (lf 15637749925) (lf 125909316706469) (lf 1135006070465789996) (lf 15637749925)) (node (lf 68723570810925) (lf 9372026984762366017710) (lf 8559982882616152113166) (lf 68723570810925)))) (node (node (node (lf 1106053) (lf 581699) (lf 17248952557) (lf 8707601871202370748430)) (node (lf 10671562903) (lf 5436465223) (lf 9445881521099733975230) (lf 999887084515360800)) (node (lf 8191075032088930599054) (lf 105181121531399715324264476) (lf 3342685) (lf 8191075032088930599054)) (node (lf 12886327464) (lf 1908841) (lf 98416223453204) (lf 12886327464))) (node (node (lf 1351813) (lf 98531217821735768159698950) (lf 16980582645) (lf 9445615749340171108366)) (node (lf 85232590831888008332066826) (lf 101553901350691461298487368) (lf 3211529) (lf 8560280132286187012132)) (node (lf 1351843) (lf 70925010329693) (lf 3252619) (lf 1351843)) (node (lf 1098977826827436180) (lf 1958123) (lf 120958292295760) (lf 1098977826827436180))) (node (node (lf 122891) (lf 13490512069) (lf 17249018041) (lf 693635711844433940)) (node (lf 51129237069845) (lf 1761367) (lf 3326235) (lf 1044942872669454404)) (node (lf 1026919682161262724) (lf 15504023779) (lf 6641584557038233780252) (lf 1026919682161262724)) (node (lf 12953526425) (lf 1135039063399416036) (lf 8191020979543525720078) (lf 12953526425))) (node (node (lf 1812111379) (lf 1925315) (lf 141304224719085) (lf 84667764539418)) (node (lf 52229017165839) (lf 6376104027) (lf 3342663) (lf 1044957166320730192)) (node (lf 12483674274) (lf 134705543946405) (lf 1144052852273938476) (lf 12483674274)) (node (lf 12953575611) (lf 9372022478413690945710) (lf 6051252710184853962766) (lf 12953575611)))) (node (node (node (lf 1204359) (lf 1613893) (lf 2056437) (lf 990869989521588238)) (node (lf 14429642887) (lf 6375989319) (lf 141304358969537) (lf 1153009474127659040)) (node (lf 1318945) (lf 9298154428528259072156) (lf 3440993) (lf 1318945)) (node (lf 16107700392) (lf 9150666052579048063176) (lf 135800021450778) (lf 16107700392))) (node (node (lf 122887) (lf 8486430125394151096454) (lf 16443547861) (lf 1044913185855504398)) (node (lf 102815008792731) (lf 1744981) (lf 3293455) (lf 1153029265336860732)) (node (lf 29139809902627) (lf 12987084341976450596896) (lf 85764859985931) (lf 29139809902627)) (node (lf 1466519) (lf 68726792478821) (lf 127555362160720) (lf 1466519))) (node (node (lf 13691486340) (lf 127556839325892) (lf 16980599003) (lf 81369229656084)) (node (lf 51131384602653) (lf 14967038151) (lf 3309885) (lf 8707854102468317904964)) (node (lf 15503515811) (lf 1876069) (lf 9298167905236374257692) (lf 15503515811)) (node (lf 1531963) (lf 1135039063399366860) (lf 9445399576558056931342) (lf 1531963))) (node (node (lf 14161240211) (lf 5436448837) (lf 1153060609606910172) (lf 999883785980477466)) (node (lf 105014166282395) (lf 14832853147) (lf 3260747) (lf 1062977062656868432)) (node (lf 128655344124066) (lf 9003056068993060733092) (lf 9298185943824139583560) (lf 128655344124066)) (node (lf 12819325087) (lf 62129856946257) (lf 720654011073822734) (lf 12819325087)))) (node (node (node (lf 1089541) (lf 97926681079912863791333380) (lf 2056419) (lf 1152999578522845198)) (node (lf 10268893333) (lf 6375989263) (lf 9482770506746634698944) (lf 8560172045895129923620)) (node (lf 106113677910173) (lf 9371954918371161194702) (lf 3309929) (lf 106113677910173)) (node (lf 1466515) (lf 1925227) (lf 135800692539428) (lf 1466515))) (node (node (lf 11208351879) (lf 44535120453701) (lf 974935) (lf 8560280120191559106574)) (node (lf 981886983952629915) (lf 14295916693) (lf 3227925) (lf 127550328799292)) (node (lf 88255274378863047984037892) (lf 17248821471) (lf 131948912074796) (lf 88255274378863047984037892)) (node (lf 1368215) (lf 68726792429613) (lf 135805658841168) (lf 1368215))) (node (node (lf 1171471) (lf 876635) (lf 16846250171) (lf 999880487445594132)) (node (lf 14832345243) (lf 15101255833) (lf 3195205) (lf 1062958370958999622)) (node (lf 11342766245) (lf 59930162274341) (lf 1026907583170314270) (lf 11342766245)) (node (lf 1126004372998078618) (lf 140203907735787) (lf 7231817309306648477710) (lf 1126004372998078618))) (node (node (lf 83418980732527781374738436) (lf 7315497029) (lf 70927023726687) (lf 1153006175592775706)) (node (lf 105014166282383) (lf 14698569883) (lf 3211601) (lf 1153051255569743952)) (node (lf 1564847) (lf 61029942616135) (lf 1112477078420455438) (lf 1564847)) (node (lf 1581121) (lf 62129722695761) (lf 8707583856803861233678) (lf 1581121))))) (node (node (node (node (lf 286739) (lf 17248559265) (lf 17248952559) (lf 8117306060842591354894)) (node (lf 6641530511650192507012) (lf 1810637) (lf 140203773386943) (lf 882793493264105504)) (node (lf 122606218076303) (lf 105180088500219139439820828) (lf 3244381) (lf 122606218076303)) (node (lf 16040583343) (lf 131407143297191) (lf 135799216144398) (lf 16040583343))) (node (node (lf 4630683653) (lf 1630279) (lf 1728691) (lf 8560172033800502018062)) (node (lf 828750302635278484) (lf 16040845519) (lf 3260675) (lf 1062939679261327396)) (node (lf 1008911880453062808) (lf 9371950412022486253726) (lf 3342701) (lf 1008911880453062808)) (node (lf 828761849185206420) (lf 1941739) (lf 107764152664132) (lf 828761849185206420))) (node (node (lf 335897) (lf 5436416069) (lf 16712114409) (lf 8707908115977032499214)) (node (lf 33537319477275) (lf 14295802005) (lf 3195163) (lf 8560181070686570725444)) (node (lf 1026919682362613922) (lf 141302345474209) (lf 9297870665461944008728) (lf 1026919682362613922)) (node (lf 12416622745) (lf 110016824868412175078228012) (lf 7231790287708884205582) (lf 12416622745))) (node (node (lf 270351) (lf 1925325) (lf 70926889361469) (lf 720660608143589402)) (node (lf 1302559) (lf 1117015867253129368) (lf 3211591) (lf 1062970465587003472)) (node (lf 128105521160357) (lf 134706081112293) (lf 1144013269854748716) (lf 128105521160357)) (node (lf 95509714830349899919622172) (lf 8855513644349823500462) (lf 8707556835206096961550) (lf 95509714830349899919622172)))) (node (node (node (lf 1204357) (lf 1614019) (lf 17248952553) (lf 8781388847497343172622)) (node (lf 10671546515) (lf 6376005711) (lf 9408965512754617893054) (lf 1044923081460154400)) (node (lf 8191210140627843104910) (lf 9298167940976811344076) (lf 3162463) (lf 8191210140627843104910)) (node (lf 16107552936) (lf 108807456308923179341512744) (lf 135799618797588) (lf 16107552936))) (node (node (lf 1613957) (lf 127008023060679) (lf 16980549861) (lf 891790796914212878)) (node (lf 85232590957989897477251082) (lf 14430150867) (lf 3227913) (lf 8707908128071660404772)) (node (lf 1368227) (lf 53332690051105) (lf 3449251) (lf 1368227)) (node (lf 1564857) (lf 1925347) (lf 135804450734160) (lf 1564857))) (node (node (lf 221195) (lf 128106595147973) (lf 16712016057) (lf 720657309608706068)) (node (lf 51131384569883) (lf 12618104422856248573974) (lf 3309861) (lf 1062957271447371844)) (node (lf 1026919682362613892) (lf 15369789603) (lf 1134992876326191132) (lf 1026919682362613892)) (node (lf 12416524441) (lf 1080994218402152652) (lf 8559955861018387841038) (lf 12416524441))) (node (node (lf 10403094675) (lf 1925339) (lf 141304224719069) (lf 882790194729222170)) (node (lf 17044242358287) (lf 6241869851) (lf 3162443) (lf 1062971565098647632)) (node (lf 15704899746) (lf 9003074085041039229124) (lf 7896071253637961613364) (lf 15704899746)) (node (lf 12953575583) (lf 1974385) (lf 720654009731645454) (lf 12953575583)))) (node (node (node (lf 1335431) (lf 46734412161093) (lf 2007267) (lf 999877188910546958)) (node (lf 7895918115861830975622) (lf 7449731143) (lf 141304224686305) (lf 90165322678308)) (node (lf 2214846489) (lf 1826911) (lf 3424613) (lf 2214846489)) (node (lf 1482931) (lf 9150634525732254580904) (lf 98417028759584) (lf 1482931))) (node (node (lf 581639) (lf 8486466154191170060422) (lf 16443547829) (lf 1062927584633421838)) (node (lf 102814874558611) (lf 51132995510293) (lf 3326223) (lf 108857020432444)) (node (lf 55528088969251) (lf 15101321437) (lf 1134993975838007326) (lf 55528088969251)) (node (lf 1564839) (lf 59930565189677) (lf 129754385449040) (lf 1564839))) (node (node (lf 1671300) (lf 745549) (lf 16980598971) (lf 882786896194338836)) (node (lf 51131384569877) (lf 14967038103) (lf 3326269) (lf 990900775847329862)) (node (lf 11745419399) (lf 59930430971973) (lf 9298185919634883772444) (lf 11745419399)) (node (lf 12819325083) (lf 1957999) (lf 5903651735997144842254) (lf 12819325083))) (node (node (lf 7748434236364146507923) (lf 6241787981) (lf 1139548161054703836) (lf 1044919782925271066)) (node (lf 122606352326811) (lf 14967070931) (lf 3293515) (lf 1071984262045827152)) (node (lf 59927477723173) (lf 9003074083391570215076) (lf 9298185950421209350228) (lf 59927477723173)) (node (lf 17114325179) (lf 70926084202601) (lf 8117288046444081840142) (lf 17114325179)))) (node (node (node (lf 172037) (lf 97926681115943859833552900) (lf 2056403) (lf 7305793436785970806798)) (node (lf 10805780631) (lf 7449731087) (lf 9482770504547611443392) (lf 891802891542118436)) (node (lf 123708011454621) (lf 8265145767599913156766) (lf 3178861) (lf 123708011454621)) (node (lf 1482805) (lf 7449976939) (lf 1071955128611618852) (lf 1482805))) (node (node (lf 13355835527) (lf 57729259987013) (lf 2040055) (lf 8707854072781503954958)) (node (lf 981886983818403986) (lf 14832804037) (lf 3277077) (lf 129749620490300)) (node (lf 88255274414891845003001860) (lf 15101321377) (lf 138546787147820) (lf 88255274414891845003001860)) (node (lf 2023575) (lf 110016824881924623630630988) (lf 5682263785514463297550) (lf 2023575))) (node (node (lf 81605370723245044522893318) (lf 99740291233317385855844362) (lf 16846119099) (lf 1044916484390387732)) (node (lf 10805813397) (lf 16711868569) (lf 3227973) (lf 1071965570347958342)) (node (lf 128104447402149) (lf 107598678076773038304280612) (lf 9298023791147809767454) (lf 128104447402149)) (node (lf 68723839311931) (lf 140203907735727) (lf 693632413309550606) (lf 68723839311931))) (node (node (lf 83418980840616371454885892) (lf 7315628109) (lf 141304358887647) (lf 9445732849527552720922)) (node (lf 122606352326799) (lf 16846119067) (lf 3244369) (lf 122606352326799)) (node (lf 1433743) (lf 128108608643271) (lf 806234502782550030) (lf 1433743)) (node (lf 70922862567457) (lf 70926084186193) (lf 8781370833098833657870) (lf 70922862567457))))))
set_option maxRecDepth 524288 in
private def p14382 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129c28f83c306ba1a5c3b1c02d00a513de17782ed0cda13dc35d43bd8272184c29786b7041a1afc39486b904fe1b041cf80d901be19b432a804f05de129c26d87170d62009c15b824104350eee39486b90272184c35f86c1073e1c5c35883bb00b2014c13087628777036406f866d0caa013c01383bc82731b043c9813901761afc1f986c3040e0eec3bdc34902450eee35f879304fe01341cf80d901be19b432a82ef0e2e1ac41058027056e129c26d85030f120eec18541398d821e4c05d86bf073e1e4c09c827f009a1dec39386b104161cdc35e87970a3e129c17582ef0f2a19b23cbc6bf04fe0f141e1846306ba1b0c34b82070a3b103c28e472785061c9a3bdc6bf073e1e4c09c827f009a036406f866d0caa0bbc00f806d0e2e1ac410582b709f2129c261851f0a0601f41e2871f0132118c3bd8124827302ec38b86b1009a00d401181388177030c02c805304ca003c01580bb0caa033433641398e2e1ac410586bf04fe1e5c26183bd00b2014c132800f005600b405d86550d2e19b415b806d00fe04e425543bd84161afc13f80d901be19b432a82ef056e129c26d85030f120ef418547978e2e1ac410584f905d60bbc33680d90f2b02ec00780528f271ca435c479185360a7c35d80ff0c251e3e13783e28f1b05fc032478b85da13e21b6c46306150d961b2836d08511e2615b821e8ef7081c361449d88fe127238fc3290e3e0c22004c70505de0024056476d8e0a0bbc05880098012129a3b5c2ef0e9b01b4058474186fa08aa38fc46306921b0a14ac0ff0d760a6c14a86c10d6e00fc3a6419382c2064a299c26b02dd14c61c082348a5f0a9401f80608a5b08143b5451d82ca06520c4c28b00ca01840c4803f0d820a5c35b451784921472289c2a70ed9143e027874089fb0a8438f421b8416086a10fc20b043d08661058218843b082c10e422d841a08b2059c04f016502ae02780aa8163013c05840af809e02ba115c20d045502b602780ac80bf013402f4229841a08a227bc2a909f9136629785168957136425544d789b2135a266c4d90999130e26c84c2896f136425b44f18a6613c226ac51309a9129629684a489d314b427444a78a62129a251c531094513d6298850e84bf13d412f44f389e6097a278c4f104bd13be27b825e894f13bc12f400b894e002a255c4ab00151296252800a8947128c0054737841609241ab802304fa1dea388c4430e6d123e12487108473084411c4231842208c2244c4410911122e220848e85671104245421384260aca110c20f044101de0ce80768357065c0d5438b88860e2a1c4c443071108de1088236846708441194225841e0892111c20f04451bfe10786fe8f0f0a943c2c17f00c514ae289852a8f07012c09ac13500f51e0614380588eff08040c381928efb0e7c1ed477b843a1de626f83c28e530a1c07080588e030a043944167875a06040b7414f82ce07020a3c14f0022051a216c49d085a127a35ac44905d1131e29984c689fb0bec08384fc8d671acc23186b48a53066438045098a1214a427044fd89fa02ea0eec19903ea07723bbc33306111d7e0cc81dc8c87119423486428ebb037c05081208abf04b40b9454b8ebe1d72157c2af08510b0e19b82c287d30eb41f445058056036c037808a89fb005403041178abe045c2a544bb8a0a13f2256c4ad0a6612ea3bac099024912f629684bc898b131429884da8a0314bc280477387620ebc2144499889212623a2c2f30e891dc61d583a908511d5e07b87568edf01b403d40bd85f602f23b6c487064510b621684768ed70294092432d865a0c223b4c02d0ecf04b40a244d38a52134a161c2c30621141629985048ecb1d543b1c00d00c11d8638583088ebf0bcc23f833906451d7619d828701c20bcc1918311062612143adc43108e50dae1078283005e0dac1114759875a05d23abc2fb01751d5614380e100a91d4e2228441064d1d4613282610e9f1114220831c8a3b008c1ad815b0a3a08723a6c18900c5132e29484ca8e97101c1f44749889a0b9a292c12d029103f614283a704e103e607c80fd03810c96289852486430c9413483208e8f09ac137831e891b11040fb848c8e8b0cec18944f989f2097a26ec4dd09f912be29684ae8e8706c40d7810a8e830bc407880ac896312c426ec53309b91cfe0dc80a68e7b0ae4214473b8142021a1f3c1f907cd1ce62208451091106b60cb81ac8387065c0e181aa821f07ec085410d821a06e40874737869a0e2a246c45b09191cd621081c08353065c0d44733825a05ba398c4e1097f14a425f447985ea02ea0d3c197034d11d623c841508e91cbe20e8370882f10c423b4379888605541a9838886e70dcc20b83788e5b06bc0db816a8e5701bc05d472981c21c9e01780548e4b10d41b7472381be1c8601580548e3f0b54119451d89c60e3c254c4a90a391c76144871b805a015a26fc521087b14b426f42cf887a0b3a38cc2870056038c02a46ff805e1bfa11ac21104691c5e017828300ad1c560e581cf02491c4e0c083e68e23082c13e835700460872387c27d06ae0f0a386c1c304111c2e29485088e13082c13e835d005208720a0c029041608740a0870789c6133e28984ce89cb14c427247058a621312381c4c70a6612c20a9c44302a60702380c1f708b6077237fc283044505860b481610381) (q (ReplayFast.packedGroup 6 0xbcc15382708587083416144a986560ab21c7c38f095213aa35bc45702e50fe619883f9055903ce079872a8d6309ac3a3831d03f60aca0fac1f50e551a5e07f81248d0b0bd4188466d867204e232ac2fb0c27036c39545a381c20e0a2d0c0a5013e070209cc2a70271018615480ff00c1151607b81228a5f081c09344fb840e065227ac4a709f50b0e3a0839f058513c623f832088bb0bbc27842c580da0b12075c2fb0221024e07580930d0a13d414386b901a61954015826100ce1174309451181861d8a27ac0eb01860162263c4570ebd03ae263826101d613a60158056898f03ac3df802b08b904f6383813c895f00ac245c28900ad11760bf80570633018c133801702dd0b7619284ee85b30be4138421f80520d7410f42c7825a1eaa161c4e909e508ce16c8232854b0bcc07182c28537036c393428b858e1eea083c0dd00a903ae08386b9050e03ac06e805881d7041c3da800d0f7e19b407580370f0e1ada10bc3510471041616a87c3071208e2075c65501261a1407581070f6a00b434b800d0f7e026c38b86b1004e082c08284c908b61aec1548784820b01b402784af097a1e0c25240eb820e1ed4009800d001e1ae414387bf01261a1432a809b0e2e1ac42d085a30476090412486b70d7a13f415285310d7608d411986c106fe0b4c075866d01ba0bd423c80bf04e21f1c082845d06860b7424585450d8503ae08387b5001a1c5c35882410d6e08ec3df82a504660b3412486bd0a621b0400984fd0d761ae404986850caa026c013820b009e01b422d84c9098e133425e851101d6085c03e41078f7e1c5c358865501261a1413d82b7020e1e7c11d824104921adc35e82a5007e14bc29887c30466039c36086bb059a0bb4197828b05360c6427a8502820f024c34287170d62195415b827b0f7e026c01384e1097e1c2c03e828b00da1aec33682a9020e1e322a2c47d0a891f1e18983110862114c21447c584a214c23e1c21104a213f23dac6b9050e015a22dc06d0f6907de22d81f7056507d60fa80be8f3f009c3cf47c18e16097a3dfc0930d0a019c30944b58a5612d23dec2bf0f77093411047b981ba1c9a3dbc337061d1afe14d84a68357071c0d5449989861432145c32f05150d8e03780be863708841118363052903ae14d80930d0a03ac17884f906360c641cf847b08fa0ca435f86c3081211c424c47b581d60bc40564135826a128a3a0c2970e81052e16382208147005c0a5409d814602740e047b3808607023d8c2d1042514c6151853086eb00b402d409381260dd41c1c28900b108de1c182368f5f12f426447ad82f605ba1d2c087087202221d1c3a5074610a23d5c087011210e40d442eb87a209c423082eb061503f614b80fc85ff0bfc0ed80be8f5301c410947a7874e05ba3cfc27b0f3d1e961ad821c8f3f0adc10d437581260a241ba83a700ae00440bf816e86eb037c32a80e10d72036404982890186184c38b871b06e907160e281aa8f3b11241a484a08f27128424f845188a2122a3c8c1f708b6122a3b2c34d071112c6130826b079d00ee030803b03810dd6358820b01260e9c00f866d00da0bbc027803507760e9c144817d00ae00440b9818b8ebe105420e845707a2102c0c542c585e213e426680ac852b0aec162842885170bb4183418b86ea0f4a07ec35b047e03f20c4c4e509b503f610e837d09b6139411540bb83e61d7a058c2f3054203f2049c0bb0516024c05841758f3e1e8a049c0bb053e1b041dc80bb0516024c058c613052a062405d409381760a7c36080df0caa036433680c301261ae435f87170d620eb4058413988fe0c72049c0bb02721e4436080e1050e0a2c02a801100260eb413882f505e6024c35d8175053a062c309413981760a2c3b28613053e0a7436081390d7502ee35f879301760e7c1dc86c081771e7435c86bf0962184c3c987270d6209f410580bb01fe1aec079866d05e2013c073825f09961e8c2a586548f4701b406680ac8f3b1e043c9c0bb0962184c07f86bb01e619b4178804f01ce1afc06180e101be1e8c35c8655099a09fc3d2409388be0772047c08f0126006a258c0bb0f26039c3ce86bf0e4e1ac4011803504fe01640298267002200ac016816f0caa1a5c0bc835d00be12c43c4479d81761e4c3ce86bf04fe013407380c301be1e8c32a84cd0f4b1c5c358820b076a13e23d1c0c301b2037c33686550f4301b4056479d85de0bb433680f70d75152e0158052817702ec2a583b982ce004402943b5856e009c13f84c90e0a10f42818789076a0c2a1dbc2b7004e09fc1dc83b7061614243c4454b8d7e02ec3c9854b0f3a099c06180d90cda037c32a80b1804e01b4177827f03021ccc0b8869703aa0d74058879f898a1e223cec0bb0f37015c3ccc01102cd1e5e1c082308ef7136c17784a68e3f0d641c7454b8e2e1ac229ac70300bd13de16a8230877b07540b943bb82de05c409481d5094a13240584139854e152a05dc6bf0d8202ec1f986c3040e04e4061877a82731b0435f80bb07e61b0c103877b0d821afc05d83f30d86081c09c86130a5e1adc10687290d7209fc1cf80d901be19b432a804f05de01b427c84a70e2e130c28186b10e3e009c15b8125013201f205dc7290d7202ec1dd83bd0a6a1afc360839f0e521ae409c86130a5e1adc10683bb077a1c9c35884f704fe) (ReplayFast.packedGroup 6 0x1c4e1d687128eb3061c0e04697880a06040c7449b83021d62209c33d02710fa60c083e885530dec3e8418588ca07fc0f540ff848e090437040658826106c220849a80c30e7c1ab83f10ef100f623287ea807701940c2833f01fe1fe4030803d0552168401d82050d2d05fe0bf806489bf087426f881a904b0d743fb482381ee14c2410c35d0785207e23187ea8103138425f8080835710dc0d5481d82020c7a3bdc77b0f3d0b6e39082db0471206e1cf83f3077d20661cf83f1077d205e2328258902b0d741ab80f29027039c05547a586ba1e94384481183461c823f5c3f30fd5203e1ae847987e611e2225c44b024d203639083e68f2f03ec3cb444b811a048a1cdc40f05460e04225869907360582405c39f07ea0f12225c40f08951e4e22487928a630b54150831e89030da4219814688970a8c1c0853107321a64021844b03820e6e0c3848104d50d361cd8399069a0dda404c35d078d1dde15183810fa11cf6160873c8907118c3bb443b8906127a0d2c447034a0b2421d47d5865e1f52387c39f07e21c3a3c6c4490692127a293c2b705da1e32278c33d09e1025e16b80968807100c2248526900f0dec3ec4805876205ba401c44f05cd05d617781748a1b0c1c28687868f430fd43d0480181be1d8a3ffc47507fe0cc42bc47fd8f3e142418347fb81be049a183c2ef056e033418347f9888a110419044a988d2033c184428f851e12a23f9c43f05cd1dbe011809b034203443f98140818f031c04d81a10edd1fde13e821d0feb137c1e347f3800e01ea3f8c39f052e129a3f7c34306250a9615e82a48fdb0e1c11c42a580e20a92168c2d1027111be237830e8d07013c34147eb873e0f123f4c02d0a490d8e06d8362893711dc24d468385de1a0a3d2c4e3064a0962162c04f05891e861ae84788a4f11fc293474180521e92293c33d093d135e272874088f30e7c3bc401980320512062c0c50f41057e26b852680e702340398478829f057c0a747e7850e0c5606e82f506291f9619283c68fc701bc06d808883530bec0d447e1848e092412086da898b1e7c26287868fbf081c30e4169840a05a40ca47dd874e0f3a3edc29708a91ed601b87da8f630bbc1768674879706740cc80be8397102c1e540bb82e602ec0b74065855203fc03241a980de030207cc437035100ee07c803a82d7063c0c881cb02d504f6014813c8637094c18d4175804e05d23b6c04f0ed9002602780088f131c743da4107850e041a341c2790d0503f601480fc820b0a8408243b584ba0ed21dbc25d076d08a614c82288ca7009c3c442f78532194a10fc27d043d0a9617b87b085170a1c152403380660a2a3b5c0cd0ed51de613e877904391c460178710844b0a0c11247db847e1d02058c211016113f60c0819087cf084427e43e387ce0f8a07ac0f50402048a0a5c0330295002e25f800a8fb30a34121822a8f6f0bcc3db44dd89ba0ab23ebc2a104e108f611e87088c4f0b5412886268fab0bb4184445b818a116a3e9c3ad02e11f461d684050e251ef612282c28c3b024c03480630c390a0614087bc8d0b0a1c342413d827a0872114c24104511f3e01782bf0e211afe16a82e487d70bb435f43e5848a1d02135c3eb04d60f923e6c2d7063d1af60c086bc8f9710cc0d447c9887a13ca381c0f10a1e1c0c35247bf85aa0c7201fc211007d069e0e381a689ef0a8427b47bb85aa191a0ebc1d702d909b6136801a8d9f1b3c031853289eb13d4156453380d218a2256c2970455012e02584ad00f50fe604c832902490c6614882750f3e13741fc406382fe0c6402b800d002214cc031431982fe098418c47b58e2e1ece14487a3874e015c008818b82de05cc0be818a845700dc11547978b4204923c1c4e30e970c941df473f8422093427e4237808608da390c0410f651c4614182208e0f07ec060468581ba1a12323c2f305420c72112c02f0449150e0d085428c4f0a8c3cb4209839a0822051c00d014518360e6873f0411182e140822487930a6411443c18782180c30583570c190f061e0835b06ba191a1e0c62906b2189a12cc3c104b20f22361c21d0e0e050a357c0910035145e10585168d5b00d402f46a580720a6402f424b8496092412286c48d3b1b2c078862084d309bc134844308820f8a34cc04104690e461c88710812f003c00680968d070e7c14884a68cd711fc3a5403f807e13f2329c039045503ce07986c30d0501560078054845300e411443d585f603dc18f40f381e61ab407086a500d20f5430540f38f06138438584bf09b61c143908653003e03cc35282770e2e1a7415b87a30d5e0e0c06c866b0d3201b417787ab8ed601fc0f0830a8f471c8432986a50e2e1a7415b80690c1609dc3c184e10e1603cc1ea80d90cd61a64177878d88d20c2a3c3c2ef0f451e161d381728f071a94034860b0f061ab407083d48f071c8432987170d3a091c3cf472b8a120c2a390c6a500d601a4341860b01be0f52286c4cd0a191b0610d8509060d03ce36186830d82030c390871904ca1ab4352869900d2033c30580f30cd51b0e03586a48d83194c36086ad01ae1a62360c0c30f01115601b8228820f003408343d582fe0f54031800d00a50f561308058879b0f3413383d488a7114c22a827086230a1c07083108d7b0eb439946bb83da1d7a0eec0b503b90cb6176832c8d73))) (q (ReplayFast.packedGroup 6 0x7742fc82ed06560b6a0eec243051a01a438b85f1091600ac2e085f70f3e136c2728455059a107c270870b09c614ac18c8601056e09d414480590186004419e83a70fba1e9c0b983d106aa05e40ee846106420c3422b847b055609741ed459180d2018c2f6871d0bf910d6179866c844b0afc11243e9898a0dda174c06900c617ca157c2e9055e0b9a1bcc2a707d10246203826b06f20a8c048442780d2109a157c435055d11ae066846a8b17091c12086d88b07090412386dc8b0301a431544ef840e1e720dac26f0d6106c60da81b0865b035c2774155880e05520f8c27f065907160f881c48aff0cdc415454780561f8a11ac2a30469149e008848a8017009400544f584f61dea109c02704250b6e13d86c0836306c416d44ef84fe149a21fc2670f79019621f8064890709fc24140c78042031a275c0f106ed137607d87cc88ef032c13d802708d502f607b80bc88af09ec39585b6888b115c23b44438e4208e21bcc379080e0fa21f2c4450fe50df61be84eb07c90d162228443046108de1a282f3046d126e0d881af022107460e781d105cd0536096814d0fd1098e0f6870c8027098c0098056892b138438584e3064a035c234830b04ba0efa235c06d05de0adc3cf84db09c21c1425f870b0f55114e229875a821f043c08387c28433082c13b8218884f01ac2f744258d6e0f421c3c3a7051209c20e2c495056505360e2814c846b010c1c3823486ef0ddc333441981ca1c9a1bbc06300d2175a17ec3fd09ba123a115c2f90639025604a86ae836711a43e3419d81721c5c0ccc5a700c613d20aac20702a902e605c8198833709041154197873e0a7c27c40b9833a02e4049414782ca051a05cc19d07661c5c0cd859b0172065c39a858c81730ecc0cd8063033a166c0bb835d0e2e109420c83b306ee165c0d981b50b0a02e4085859301d215720cec19d0af61c5c17e81970936167c2d287350b210676031819c884305dc3c2419d85fa13bc3c2817708d506663878588817315ec1d98421083206cc21381b5033206741e580b90b5a11dc04980db08d2163416585468aef0cf43df4365805a0d922a3c2b70aed13d6034858289df01a42bf446d88da018c2c5446d893601a42dd446b80d21602040c0270b6e0adc04040eb849603aa0abc46b025e055c0b6446b825e09b40b94085810a039222fc09301ae033c326440984c20994191440380860a8c3f643cd850e1c6a095c12b02910ebe1d786b30c310ebe23384650da903ae3f086c704861b3205cc0eb01710d6e3c484da865b118c196413d86b6056c09e423785aa0f9c2988101046e1c841d1c5a110050c161038402843313bc27a84a7064a136c1df830504310d9e0c087d286cb157c13380568277102409d40038342000a1b0c12d0dfe20141b24143819a0eba087c33705e60b541f385310c8e0104087413b82760e8c2368367079904ee1e783d106ce0d8423540038286000c09d445188be02ea1bfc4150e5d0b2613e87090236138412e8760823700a44124119882a10741bb4117822e046408d854681430b5415080a1067e0a9412887c3105213dc17382c906fe113c214872105f2207218dc2fb0a610b6619f82fb1045083e132820f05b20c6a024c07d00921e7a211c4350596108c39241f983f21142286c27b0a19091613f8244800308fc00041a586d20692183c27b060d1f1e13c880a8f1f09ec3fe428f84ee0a3a0bac27b02e9194e19d878e83eb01bc0fa42fd8e3a066a03ac2fd00e916de13d86528b2f15ec2cb45898b1216da1ddc04f077504d601281348097007c02542c3852e0b0a3dec26f0f8d1866049806900c618623dac0a10ff51e3e179831082730dec166847f02720a9c3c74789841a1fc2335c2a70cd50e6e128839a8a97037c2a54617812601a403186168f0b091c3d0478181b21c9a1e9c6b707a518761c1849d81b21e22238c12d0d6d0fe623184690c390ebe01383f88717010c1a8435388e21fba108c2fb04221f5a158c3a7075e0dc20aac341093902460aa8353071501de158809100ed1cee06e87808b1301a438780630b11065e01580df032e067439d477984a20e041cc436b85121c8a129c25306d515ee03180690af5066e21284190336065c01687170ef20dbc0a6457b80d615ea3bcc02d0ef1126e0cd819909351de60b287788e6b0ecc2128419032e04cc0d0817706ba0ddc2b1470f833606643c243cb81ba0bd41e540898112071c04544d786aa0efa1a8c351071101d6169807480030184387800109ae147a275c73509d51c460b2852484370afc12987108427020410d407580ea084a1f2c03707c9057e06881a102ee11940af400b8016204a256c037052e1ef21c7c27f103d062624781890f690916231881a830b0df41f8824502b60d641c784ac82bf06140af8258905f035c234830c8edf1c2427084bf06ba09f40bb876e905b10cc0d64813804a03440d0807a8f4300a43d043478e0a204a093c207068e049a39ac52b07b1106e20d873481d703ac05f475982fa058a15cc7590439084e15c821290570bcc298416382c605740e041d782fa075a1fcc79f09c21c2c25f82b7098a01b418380e707f201f235bc6b7017520a612886be904f119c19646bf867e1afa3f5c3310c0111ae23584288963102c258475989ae136a0c1c1830eb11de60cb819b0289) (q (ReplayFast.packedGroup 6 0x172c2f086150186206403681e503c61adc03d80ab040e16ea149c069052618fc1c1840b01b21092149c0690046091c13a839f07ea08dc30388010c2a09ae0b2802d0a4a1d9c1aa8369043a070c271851d064a190c1df42378f0a05dc30a41bb85260a44320403f846e00fa03ac0750375085e071859a83f7112413541bd850e0ba4229833707521cf43424159885e0dfc239410780c6056438b82e30e520c9a03ac0dd05ea01d414382a105aa0cdc10881070e9e085c21f41bb850e0a8416a82f3037615fc14a803f04e21d0c0fd8443021606f41a842e380d2188a159c06b00d217da14ac3370f75093e207878c819714943ac8732809701b406581a1009508d606a80cf06ed020e11a8082841f0e9c1e840838106083a111c13102dd08861268220841f0934150873f05aa0cfc27b8345001a010c3b28389044610741328531063a0404159880d0b421d22041c24f05421cfc16a833f068a010c10781010746020a107c2a1067e1cfc16a8531001a1d1c10740a5814a200a11ac2a7046a09341a241598e2e056213bc15b0e3d08d6126823505460cfc16a84f70be60e142d082950d7d030615080c084d70b5419e82e283d317a42d285e6837f17f42d285fe8367189c1d7416b8e3a1eca0acc16b04d6018c0ac81bf036601a43d9862883671c742994159837e0a4413b830107660e7c1fa80690bba184402782ef019e11a40f4860302ee06cc28f852300121a0c3c4870b01ce14f429f861f02b211d424b84930c4a0b5419041e990021c6c096836504ce075405d876d082a147c26b814c837f03641c1853301b2164c03486030c2211a40bb81b30a46134c02c805304ca003c01580bf0b8e07a4357861082d7018c2c080630b4a14cc13581bf00c601a40b543af8546061c137c251068905ae0b5840504de189419587770c3e0df42ee861106a6140c27288070a090df606c83b884df10142d28301060a0cfc316833107fe0eba0b5c5a502660c041b983c102ce0604097816b0c22101c234817708ea15aa135c063064d061e202838105461f14227839b002a061c24683e304d609bc38341bf80c6160403481be864f01ac1be41bf8d7a180a060c7c305aa0bec18d8015064e06fc06044ed88c213ba12ec46903df09ec1ae821f03da138c12e87e483db09ec395821e835307b40f781a8879313b41e446b986ba205a35bc6430c290ebe24883af08ea15e2359c27d0f0616da358c35708ad0bde17b85e88d4b0d5c1cf821885ef174c235861a82730bdc09c83c885a30b443b844ed89da12dc35246af81ae171a344c0eb04aa15ca284c32d0a121e7a25dc28f0976056233fc6a10342196a2a1c0d10a8517c615b82fd0f3d126603f8499061515de290843d091d0df603485f084630b4c11842d1867a0b42156c27705590a5e14b837c88d7009c235410f84ea043a01fc251007d13d602784f489070a842bb435384fe120a11ec26f04790a16142835289df103c27741b1854206c224ac0290d8508de128823685fb09fc24a410f84920bf201fc03f021d13d610584f4875f12441d7414d805a05320cbc04d032d04f6124813c8227023c089466d867e1e5a246c48d03e609aa119c13b0d11020e390823303810066041800f003119ae08e81948ccf0cfc18e462b88fe0d0424f424b84761f3c12545f38202121c19045d781ae0b6a0acc27702b116ee0738774889f1f14020844e8b5b035c413444f8e420584227877888af0adc22b4401830e08040c842db856e009c16d42ad8662100415645a784ee0874270870b02b2178c30b84770b9916963cc848a884b0a2421244eb81da13aa289c1010a25167e033864e895301bc00d42bb8f5e1e1a110c2bb04410a5614a84850455120e17784a88193032417784828a5f0d24297443b80da032c03f4097813e03ec04b4203840610ea0f4c1d5034207a22cdc79900b5164e06c8762827f001c09f4591875a0ba22bec181075a0eea2bdc40f09f5149e1d681810cd500ee2f5803b0cfd050e23b87df02850f4e1d3852707a510961d385270849151e06c87568a0b06041b3852904d5114e153845288bb0d5422ac19f028d104e17d841288a70be41d58270837f0cf40fb41bb837e06ec085875288a306fc0dd810b0ff106ce0bb81b284d30a9c134874e87b70a243ee41c78a8e14140e387ca870f013c22e430d81960dda009c01308a5023e009808e812b004c04a42eb80260e1a174c0130d710aae00982ea84e3004c138401b8026006a146c12902cd062e2458059002203741d3818a84f311a40bb82c905561e92121c1650fd108f6228817282b30bb41958308827704ec17480630e2e01a413c82430be2008c11e82870e321c6c2e084270bda06840bb835d0d861e840ac815b0bfe1a5c2fd423d80d217c414682430bee0c3435e85ed047a136c27287d906f609e40b3801100ae09843e887130bf6101c3f582fc861b01a42ff8069031217ec1cf83f50bee090c18685ed0f0a05dc213430d804609e40b287e906aa087421384e308d21d2a09dc13b00d20ba401b80630bfa17ec38e848b0e2e17b400885f104ea03f40ee413b8b2201a417480630bfa122c008813b03bb059c2ff413b891600441448059081604ec06e83a7084904ee034848b00561704144805901861c5c2f8840b0afa0084121857b0bee0c6415b86010276) (ReplayFast.packedGroup 6 0x12a40eb8810893f0d7410f81770fe9061e313818687cb09f424f43cb8052203a12ec27f105d06f60bb825c83730f2c0de412b868604aa060c627018104be09787ac836306e40d842af87ca0aba0a1c27b0285113e202844e894309fc0cb449f84160a7c026839f09d507e624f81f9094103f613d80fc89d71f2410f443989d611ca219c0dd0126150c18ac287035a10cc21c831481db03b41a84011802219fa2c6c0110f61161e008859e88bf004422f458580221a722c0c0110df515fe00886f68af700442da4579802216522bac0110b7115c600885ae81270044049456b802216c22a2c0110b5514f600886928a6700442c6452b8022197a294c0110b79144e00885b289ff00442cc44fb8022161a19ac011066913d600886f489df004435344d780221b72269c0110ddd12ee00886fc896b004434844a38022198224dc0110dcd125e00886e489270044375448d80221b8a241c0110de511ce008868c88df0044362446b80221b22229c0110d9510fe00886d288630044366442f80221a1a213c0110c4110960088656884300442d4440d802219721ffc0110cc50ff6008865a87eb004433243ed8022163a1efc0110c9d0f6600886d087af004437843d380221ba21e8c0110ced0f2600886948783004434543af802219ba1d1c0110c990e4e00885de8713004433c4385802219ea1b4c0110cd10d46008867486830044339433b802219f2198c0110ce10cae00886ec864f0044347431980221be2189c0110dbd0bf6008865885ef004434f42e380221b6a16dc0110dad0b4600886e0858f004434d42c180221a8a159c0110d550ab6008868085570044350429380221942148c0110d510a3e008859c851b00442e44279802218e213ac0110be909be008863284d7004431a425b80221812123c0110c6108de0088584845f0044317420f802218da0f4c0110c75079615082f304e1028613e80a083bb0044143871b0d02024c1cf83f102ee1c5c39b8686837f1cc421d413b850e0bd409d41bb81e20b120c6c177056e035c12e418b840e13f209cc4070271057614684a282a30a1c2c8413b81ba0c4a095c2c108dd047e0bb86b882230a241e9410782c215ea047c4b50ef90236015806f01b6016c132861303ea126c088808d058e023a050c17710410246206820e80d704b413082670abe1ccc05d852902f208ac20482cd01ce0f22034c1770f49018601580db00a500ee150826f01410046031803b020e0044143871b050e08540c5401180d200ec083806b050e1c6c39485fd050e17b402b85ef002210840ee4013850e03843a2865308620cec17982a705d21d3c16880128077018c083819d00c21694034803b0c7e01a403583d7037e1694123827506fa07a42a5812b0ba100ee034806b048e09d40f2811f007617ec1fe8357091e138c21e832509fe0a3c2fc81bb07fa118c156825b077d00ee08f81e500d200ec35e854b042a16941e08023048e06040b383b906ce030c06c85290b4e02441fc403b823e079403485a5048e09d410a8317054e152c09d85930ec61c6c132833f00ca144c3a883f908ea00ec19883ff0ae215e412a82d50a620c7407d811d07be058c0c6413b8b4a08541b983c1048e04ea032c407040e18ac03284fb0802064422681510cda060a09dc2a70b4a08540c08167075a149c1dc836700220fe423a80d90a52015c2ba83ed04ca09541178666823f01ac08f87770275047e11b81e50a9601a4123837d04ea0574195840503020ee434b83670a0a10040c884c70726081c08f83f90ae108de0f2806b046e0df4035826b062e101403485a5048e09d419f830500760fe43ff426b8a9608de313813a83cb01a4035824704ea17dc30a86bd0a96172c303835d02ee06840b38129028100ee01d81430ba906ee293860082571e3c198814280c3041c123806100d601a40dd85ff04ea04ac324854b0ba60bdc30d85930c1e035c13c41bb80d201ac12381bb03ca08dc2e085f906560bb42eb8426846f01ac03481bb03ca091c13a821904d6164c3b1815d01860cac17682db0ba208dc2df426b848e09ac32285d106560bb42eb861884d70fd4123826b0f3e10f427f828f0c12108430b426b8b8a10842e141e5848e00ac245854b0bfa17e42f783f508d2108425d85110bd906ee034806b048e09d40dd81e50512016406182190b8204ec18c82b70f3e0a8430084e1081a1c2c1d382aa84330a2402c871d042a03643d141e580d601a40dd8291048e07942fe85c102760e7c1fa83190f3e13d430084e306ee14ac17d848308f60f641bd84f704a217ec1ab85f1084d0796123821907ea07942c982370b7e176c18c82b70f3e0bf42f58357040e14742f2423787ea0e7c1488023048e09d402782ef09ea1a942e2826b0b9d086613a85d10632192c0a182070682043c2f341e583ca036407b82fb0f2907961238291073e0fd40f285d90842176a0f2c04f05de13d410c835d0b8506ee14882470056122c2a585fd0bde0e7c1fa84210bda1d8c06d8377009e0bbc10c86a506aa1c442fd415d8c2e173423585e282570e0c1b580d905ed043e06c854480c3041c03082b2815705740954061837608540348641052618f4030863f00f71c741c180d90f650186011824704ea08dc247835700c2043c30384e309b6138419488010b261d8c1928705097e)))) (q (q (ReplayFast.packedGroup 6 0x41c0db8201008a048c028801a820f01dc14486cf033205840e0810705be0e641cb840f06aa091421f410783aa0484028815680af002414486cf03320cfc3a880e7020203dc1d7805508de0b5412880a5101901561778013041a128426687870a961092004c71b007a1e8c01e8009075d00f606c80550a8d002600986cf073e09fc38d82c7053e06643918425067e033401e846f05420b5402b800d012e0f9c3e18239047610c41b9837b07e20d640ad82770a3614641c380090a72039c396871502a500f61778723084a0334036803500260e7c13f871b058e009414f81990842013410684ad0f1213e427984a50862147c26681290e9a015c0ea809702da024c0be8177007a041c21f401380260f6207dc4f707ce0e2c0f240f9867e07042d080fb05ae0b9c17281250642111c165841f038903ae22481f90321028e15f865281170d2429780f50b41018638b80138026018406f83b880c3028c2d280eb09d601840458067064e123c27183250126149c35e83c9055a0fec08f408b880a04e2044c08b0112150c07c855681d7169403380eb00c2017408684b5064e03b41ab86bd06e60ab404981770ab903ae030805d021a101425a80ed01260eb435e8777025e1414156823306ba05dc120855d0722156a034c20b04f61e2a030c0610027169403486cf00d21094075806901460674009801f006a11ac1be8119075e10c403682ef019a04f41d685270d7a06041b98417077611d42a0413d88c2118c0aa843e82330df41d780cd05de01b4313846f041a15f2075c069084a01a422980eb00d20174394846b06fa0ebc2c280cd0f0e1c1428181f1087e101c0c540eb80d2028e033842e80d301a425180a3023213d412480ea8233128c313858301d7162403384b500260df424d81830711028e03484a309a613ac07584f504921ca4051849a81d701a425184eb09a60a742c4857504161014394849b04f603ac26b82a30702113c0c383e307120e7406681ba81d71ca424d824101470e541be838880d3028c08c853301d604f4295824900260ff435e82930a4e0fd423183fb00d2024a09ec40506fa04e61bc84fd090a1aec1b340eb8b0e028e09e8119054e057407582d5080604e419f82d90be6028c0c783010362050c19f82a70676101c23f8207045610b20c7c79f09c21c2c15b827d07a20bbc06684c50616039c23184f10631028e16c833f05aa0c0411d8249068a0f9c2bd83d10b421c8417780cd05ca0b9c0e88423089a072418c80a308c6205422b413985aa16bc033818f064d03ae08c813d02ba03ac0cd833f02720b8c1be83310362050a09cc79f09b613941538229059a0f540d9879f09b613940d8814302720cea0d8c3570f3e138c192827d08c60fec0d88259076e030c1dc41b38f3e138438582b704fa0f44177836c83371e7c26d84e500ce08cc1938229059a063e0c7818306ed063e1ab841307920fec2f8809282bb008c1058035009a05740c782d90336125c1a08599091d063e0d7805d02170a9c19b82f30e9e0b5417481b9021505760c7815d067e0a9c0cd8497091e136c2728229059a0f5435e859a833702e4009418f831e06bc0cd85aa835f019c1e0419b89ca08a4166825501d60a9c1798337086a0c74033832707920f34174835707f60dcc1ee8572831f136c033848f064d05a608187cc82bb151400982da827b04f408c816901720df415b8405054e189c182833f04d2059c0ae833105a20bdc17780cd08c607b20c1c477012505a631385ab054e057614c82410f3e136c27282a9033504f605c81190046082c01a804d027a15c431382db0482019c1e0837d068201b40b382ab02ba1c220b3c33f080a0a9c0b2871b0ec605a40c7866b04ca1f340c1413d82a2046613e81af023214ac35e8167052604a41f0813c823306bc206859f07fa019c1ef840506fa0e8c07886bd03020ee427e82930fa610042638207023a0d743af83f9023215820d7c59f035e08c424681b3065609241be83510b1a03340a184630d6106ce24682b704fa06cc2c5879f09c21c2c1d483510b1a0db6066836d02850ea62c98093055f063416041b3880a0adc2b585130366113c1cd83510b1a1dfc24180cd02ca118c0f682c0846306bc2cf8231004600d41d48249055d0ea614e827d0416125c176837d07a201b406680f1058a0ed40564231835e167c011803504620abe1be8509055d0e5607884c4855f082c1a0806d05e20eb40c083b901860eea118c2410eee0a7413e820b05b608c42d383308463164c21c82f6835f16c42cf85b30b5e02e42da80ed07d208ec12085ab05460e0434c8231068a1014227839b035e0f8c1a580a707560ea43b88447055e0e521f4c06707d20f022dac0b90b6609040d985aa8b67019c1e085098a12024a2d8c06708e516be1248067064d16ae03382328b531ca41ef45a7819a03c416283b50f0d167e143879a8b3b0d54359459b804e09f4105804d05560b6c24b8341007208fc3a0859980da05760ae84da8873063404940ed81da10e2186c0d1061916561e983ff0126063414842e9850e0ba22c7c46508d2124a20bc815082d121e40a8431082f0d6416343e182ee024a0d8c46307f60efa085c2f3054e1d3c323831f090e0f840d8810a838f105c0e34543811602243e540ed81d203b2275c067096900c6018812d0ece) (q (ReplayFast.packedGroup 6 0x1c5c0028049005a164c38d8093075e099c23485850abe11c4096873303e6044c29b40498062152c38b820b058e024c0bb8469084a068429f882d0a7500c6180803100b6019c0248419085d0126006804900ce00741cf827f010a016c1bb806d019a0bbc14f804d0416009c15b8197094e0f9426184db055a01fc2db819f06aa0d5c0a3832680fb0cf403e40858062161a024c0310b0e016c076806706ee03340368787099212f421e801f0e2e10bc15b804880f3114c157840c80d30d5c2bb88188027063400982c080b7019c02d809300620f7c06b800d053e013413d82b700d211cc1768013096a0a2403c85ad06160f24230809080f3141c21e85b70f3e0d5412483db08160c9a009c2ed04f6082c1cf801280d300c41ef82b70126035c00e81bd055a04b401682fb00ba01a4270870b04ba0ca43b1871b06ca098413380b7016a05a4097801b06360112034c03107be0adc04980d7003a06f415685b70f3e123c1aa823b00f100c604984af001a0a7c026803101aa08d425a839f00d20ab4042829b085d0216234827f093e0c0c02a40698a2200c6257802b001a0a7c180804d00ce12d413f839f08d200c41bb82ef00a601a438b842f0416129c28f84db0a060d4c1858329056a008c247832702ca14943b48355010a206c10e83c904761ad2034c39f055a015402dc717085d015610582dd00ad00c625a84ff033a017403780db011a0bfc01881c7011e0ab2009c7c10659003603080130b02019c29e800d070a03641c1401380c20144030801306021c5c2a5859507b1004e030800d070a164c028400d80c2016c1ff806d019a01541eb850f099612cc078829d001a05e4356400d80c20284189805b07fe01b4066805507ae143c266829d001a00b4294846d009a027c03480130506093411083608143018402a83d701e20a7402d83ff00da0334006820d0e0605e438e858104fe0b1404fc39d0e65016e030805110020036006854b00b50036030829107fe0094066806d001a0f5c28784c9097a1c5c1ec82b700fe0684049400d80c20ffc17780a90602003400e853d01d20314264843d013e1064009409f86ba16da02dc06100a100c609681d7005a1954254805b020605ec0b18031008902761b287e90ed202d421b81ab0386111408b408f82ee153a02dc2fb054a00ac1b1806f01b607d40ed805b011e099c1d2812f013902660bb8564811f1dcc111842880fb1124207820280f30c9c01684ff0b2e090411983e70182005c0208109029e052200ec01d000a13aa03bc27b0482087200ec00500aa1c7404983a705120c04245871700b2007401580c301ca161c17d821105d600d403382ad085e08cc0d0827b056e090407e879f04260c9c27184e1008e12c426784bf06aa04fc03f405f874616dc1d7405580c20014028c0670a7900261dd80ad02f214d2002c54b000a018419f803d00120854028816b0711014600480b9001a0014030833f007a0e8c0498579073e11a40c683690e3600b4130826509ba01441028201040e070419d80ab07e61672028c33f00c200f40028009017200341d18093031a0da438d826104ca1374133802d08d20e7c2bc8733019605f41aa81630d660fbc0ca4005812601441778061067e00f4006829f001202e413d82150416013406780550f6a0fb40b584a3073e128423484f3094e12dc266843d0a3e00140738125013e123c295805705261c6c01681650ece099c0d580ca80af05dc4044005815a02bc00281d500be0d940bc829303220fbc05040558a960144177800d001202e413d820707ea0fb4100820500c20cfc01e805500ee0bf415082d500ae110c128837b0a560fdc28b82930e361d8c132811d0a6101de0118215009a01dc0b5821d06b6128a03bc3550222128c0c4835d0a56090c149405587da08ec120880d05f90146177800d053e002405c804d019a024c23b823b00a20814100820700aa015e15083451019015615b827b04161f8407f84670616115c2818355094e0e741cf85830512102c1e7405180120cfc15b8027012611dc066806d00f20bbc006829f04f6082c08a8317009a0144092809900fa12e425f84bd09861c1425384e10a0e12843b58787073a16dc183830b01de0d5423081df03c2119c19a85150a0201542c187e10512072a02ac317044e0b5429882cf04ca15bc38d81a680a3002415b8027012611dc066806d05de003414f827b0416045418b804d01ce14343c381750992132c38284cd097a097c28184a100fe0e84185842b0342119c19a851509b209241af400d80120cfc030800d0626152c1ff8241007a060c1c2403d81ee036403b80bd007a07dc204400d80c20024006854b07fd003616c8385001a15fc1248182801b0b641c280cd00da0adc03c82ef004609ec18087c3001a122c049858108d2165422b845d0931002638b801300120a24367839f04ce0994130833f00c200d4028843107e2015c07380f7075e015423782d5063a11ec047817902de04bc00b81310209023e14f808f00bd015e191853108f60a5c237405180120cfc130826509ba1d440308057063e0c8c298805101b202f40fb8077840e043a028c46f041a0b3401a801305121b3c1cf829f04e6013402e83af05de0e1c3c484a109e6139c28f84cd045a1f6c1bd823b0eba109403b801f00da1dac25281290a5a) (ReplayFast.packedGroup 6 0x2a026c3cd004101260858074808f010c03180050072024c023871b0041011e04d80d304f606840c682130102004412483550fba102c012404380c600f2000c0010c8500fe00084fa807b0004213403b80020e4a01cc001051900d600082788063000413a4029800209ba012c00104d50086000825a803b00041234017800208da009c001045d0046000820e801b00040f44009800200242c8827880130004179839f078e0f0c23083f3061e0ce40f4400580020a3415b8426800300143948001001a16c2003c1a1004a06fc10f4001800a0a1c38d8001000a00c4003800900220d74033801680230014394802880130004003801d000a0a2c008803100120a4c15982c7004e0084120827d09bd00260498001000e0074002803100220e7c0bb8009006a00e400983c8807309f414380e10ca601543a24035800a005e394842e800f001410d800680130024000801d000a0a2c0088031006a00e400b843f04360c6201cc0050092109201ac177044e004c1fa80ff0edd0026000801d044e0044018806107660e341f88411007600d400383730d11001e002828700620ecc01782bf0c1605643db4001800a0a1c38d8007003a00e4002828b002200c401a800101e60a4c00482c7014600a2004c27d004e08fc15c4001803a001c01a800505e60a1c095828b035a024c008803102ee0024024852b0002109201ac00500620d5411284868013024c0d0803102ee00141d9856306e60dfc1588371069e1ee405d4007800a024c19b8287006200441cf805d0436001c22084210012114406e805b06ea0a3a003c19d000e1124207807d000a086c14382f3025600d2003c0050436024c00e8039041a0cdc145803100220e7c0268067085e0f7c13e824100760ab41ae81770342016c384849502820c3426d84e1008e001c25f813480770f340024035866e00c41d98755005a025c01a8161069900862328092803b00742d587290009007600282f3066e0a1c030805d05420b5414a81e50e9e00740da819d00ea00fc01a80fa802f0fcc0af4011800a018403387290a790016030800507a6019c0068061000a067424680930ae20f0419f803d00a2125c00882ab0e36200438b826508d6005c16d87c305aa09442988043014a040407c4017800a0034246824100d50046002819d01260f040288497006205dc00b82db00220084018839f000a0d7412084790fee13b42494017800a067404983c100a2125c030800d091a0cfc01e857101061f0c16a82510076005c02180a501f2040411e853080a30014006848d00620e7c1f88051055605dc0c2873705b6020c235405180620fc40028061001a123419f803d06820e7c3b1871b10021c5c061827304ca0ff4235806900da0624247873703c60b6c26d83470a61011613e835d0fea087a006c045000a0034033854b0781011638c800c806b038409382e10621000e0bb8002801b001401a800d035d00d6006806100a200c401a827d050e0034022831700c20e7c0338071079211f4049805f08ca03741ba82ad062a06840bb849f056a1f9c39c856680e3019c018839f0686024c01a8287001a0114018805f01ba016c1ba82ac80bf00c413e820b053a0c5c0768377061a0b1202dc27d0d0a04ec02ac2b508c2127a01ac00d00ce00c4030853d085e086c0ee8326801b1ca4002800d00231c5c235400d808a007c01a800d000a0d0403682f101e200c403083d3073e0a74026820b04fa0b140cb80c3099a12ac02c80b30252099c1de400d801a0c5c01880610766001439d859307a6124c155847d00aa004420a8489012611d40bb856c80ab1cec018858f0125004600282ab00620ecc0498475035a004404c400d800a003439d878108d5003618b834901b201540188061000a1cec2c982070172112c07a83d30ae20aac1cf800d092e0f8439b400d840e0034207819280ab03640188061000a0fbc39d820707a60fc41a4849701ea1e4a024c7010b0d011600280450b520ff2022c1150b0d00c60188005008a012430e81ae80930a24099838301ba1c5c3d14045800a126c39484ea806300c438e8005079a126a018c00509de0aac2d1802980ce0ab200ec2f908b209c2009c2410795003e3b983b1047a0af403887a904da02541698045036e1d7c0ab400d86921124207820703f10026103824e800b0014018821900250016002801d09a6004c02f84a3056e15d400480290062067400680610602024c0d080d700920e2406c805900a60994133800f017e04bc3c8808b097611d423e84670ab1012607882bb0875004e018861d000a1c5c3674009800a00c4009800900921c5c38e86ce80931c5c163401386d620042774009841600c4002800d053e004c38e85930e36128c00e845f0b1a0e24133802709a603c403680350011004e10a8031000a01ec2774005812600c4002804900b600341cf829f009a004c02f846904fe103414982ed00a9017e2a58030809300c42a5809300b60124006839f04fe00c4030804d08d21c5c163842502ee00140d080d700f20bb41f5851f09a2140c1e383c5071e07ac184848707de10fc0fe832901d5016e006839f00620a7c38b88010b26024c234871b04ce117c016827f0766157c09681d50176105420e814d06de0d540b28145038606541f783bf0a3e14843b6843d00bd0126018805d0416))) (q (ReplayFast.packedGroup 5 0x242d28011012611a4005800d040e006406f8039000a1ac4010851d0049003e00f80c300121694008809308d2002c006827f0046002404980190b4a004400f80c308d2002c0068017007e0e6c0098241004e00a419782c9001d009e005800d0a4e0022011c025091e138438587d50a4e00a200fc3b90011006e35e80088017002c01880090b4a004435e83b90e2e008406f8026800b00242d28011007a00140f7400b812607fc00485a509220c0423a81150022118c0058039013600642a4860d0ad100662d2801102ee003e35e80208017024c0ff80d50666045400485a50022118c24883010056002c01d806f01b615542a9834b05f606a41b1820904c6021a005c0d50012169400883530a16135435e83ad030205c401081d502ee079a004c009006900060bf8001000f1c5c01e4001842a05fc004803506fa152c01d800705de05fc01e8009006a002c0088017007e0c0401c8027019a00840b3802500ca024c00086b0800f05fc00e800702a200d2005c0090b4a00d2004c00900220a24005849d00b1002e0048011051213a400480110512002a003c01d00120044144800f0e5200c438c8727000d003e004801105120384071800b8e2e0052004c00900161c6400e400b8016008400c802502ca003a00cc09308d209fc0048069007a0a0c14d814b006600ec11d8013009e0bbc01b82c2801f002c01080190902003a00cc009001600840d2800f8012002c010876301b600ec177804f0032094c01e802304fe00b400b803f025a1da43f4800f0176006c0d183550abe04bc0ec841b0082004c3c484db00ed002638b8045003a024c234800b004200242c9803104fe00b41d9803d00d200940b2809d00a5002601c8045003a00ec06682ef00da09fc0058021003e024c2348717007a0014004806909320d5422a8024808b0134005c7170016009c00e828700871ca400a4027807210e401e4015800e00c2005c0930e2e00f438c801d00560d7413e8133073e11a40bb805700d2011408d8523004a0ad411d82410e16004c2a5803101aa1f5401483e7002a022406d803b019207ec0064009819a115a003c039000e03440494007808e007402681330072026c00380dd05ea024c2198315034201cc05381cd03a6073c2a8854d03fe056c006802506860a14095840f0d0a0b841a640078086011c00e804d007200ec00384c9097a031c049400780720134049845b005201b4027809b004e005c10580c7097e1384003874d04ae01240098241006e087400581370095001e06384c1064a082c028801104fa0d740038177056a0022028c1d500da013c04d83a70162004c0b980370252) (q (ReplayFast.packedGroup 2 0x6c0108003000200741438217012600c40ad8001003a0a1c01c8015013600bc14087b90026092c01d80370095000e2d2801100420d640ad8001003a024c00384cf00061c6401c4007800200742d2801109c6123c380803c800b000400e82870e32086c0214001800e003c018800100520bb410a801f0186) (ReplayFast.packedGroup 0 0x18c0048005004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14382 : (runProg 6 (evenMask 217) (s14382,get4 s14382 0) p14382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 49] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h70 h85 h88 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u86 := (R u88 (R u85 (R u70 Z1124 70) 85) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s14382 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u88 Z1640 88),Z2876,Z7081⟩,⟨Z485,(R u101 Z1936 101),Z3246,(R Z7403 u104 104)⟩,⟨Z760,Z2329,Z3719,Z760⟩,⟨(R u88 (R u85 Z1178 85) 88),Z2626,(R Z6126 u94 94),(R u88 (R u85 Z1178 85) 88)⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z1760,(R u121 Z2941 121),(R Z7129 u104 104)⟩,⟨(R u108 Z604 108),(R u101 Z1995 101),Z3316,(R Z7540 u104 104)⟩,⟨(R Z825 u72 72),Z2431,Z3813,(R Z825 u72 72)⟩,⟨Z1324,(R u37 Z2712 37),(R (R Z6502 u94 94) u104 104),Z1324⟩⟩,⟨⟨(R u65 Z129 65),(R u4 Z1822 4),(R u121 (R u91 Z3038 91) 121),Z7161⟩,⟨(R Z670 u69 69),(R u108 Z2155 108),Z3418,(R (R Z7710 u94 94) u104 104)⟩,⟨Z908,Z2471,Z4687,Z908⟩,⟨(R u91 Z1393 91),Z2775,Z7038,(R u91 Z1393 91)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R u101 Z1889 101),Z3158,(R Z7269 u104 104)⟩,⟨(R u70 Z712 70),(R u108 Z2264 108),Z3637,(R Z7775 u104 104)⟩,⟨(R u88 Z1022 88),Z2568,Z5301,(R u88 Z1022 88)⟩,⟨Z1507,Z2843,Z7062,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1655 u94 94),Z2896,Z7090⟩,⟨Z507,(R u101 (R u70 Z1941 70) 101),Z3258,(R Z7453 u104 104)⟩,⟨Z766,Z2353,Z3746,Z766⟩,⟨(R u88 Z1184 88),Z2642,Z6158,(R u88 Z1184 88)⟩⟩,⟨⟨(R u1 Z45 1),Z1787,(R u121 Z2945 121),Z7134⟩,⟨Z618,(R u101 Z1999 101),Z3326,(R Z7544 u104 104)⟩,⟨Z830,Z2435,Z3823,Z830⟩,⟨(R Z1355 u94 94),(R u101 Z2738 101),(R Z6540 u104 104),(R Z1355 u94 94)⟩⟩,⟨⟨(R u8 (R u4 Z159 4) 8),(R u4 Z1834 4),(R u108 Z3095 108),Z7170⟩,⟨Z675,(R u108 Z2159 108),Z3445,(R Z7742 u104 104)⟩,⟨(R Z932 u86 86),(R u108 Z2480 108),(R Z4964 u86 86),(R Z932 u86 86)⟩,⟨(R u91 Z1424 91),Z2779,(R Z7045 u104 104),(R u91 Z1424 91)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),(R u101 Z1895 101),Z3178,(R Z7312 u104 104)⟩,⟨Z726,(R u108 Z2275 108),Z3645,(R Z7806 u104 104)⟩,⟨(R u88 Z1033 88),Z2582,(R Z5462 u86 86),(R u88 Z1033 88)⟩,⟨Z1525,Z2856,Z7066,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1698 65) 101),(R Z2906 u104 104),(R Z7118 u94 94)⟩,⟨(R u91 Z554 91),(R u37 Z1961 37),Z3264,(R Z7465 u104 104)⟩,⟨Z775,Z2377,Z3752,Z775⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),Z2676,Z6226,(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩⟩,⟨⟨(R u65 Z69 65),Z1812,(R u121 Z2978 121),(R Z7146 u104 104)⟩,⟨Z643,(R u121 Z2106 121),Z3384,(R (R Z7689 u94 94) u104 104)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2449,Z3866,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1381 91),(R u101 (R u85 Z2746 85) 101),(R Z6610 u104 104),(R u91 Z1381 91)⟩⟩,⟨⟨(R u70 Z291 70),(R u108 Z1852 108),(R u121 Z3132 121),(R Z7207 u104 104)⟩,⟨Z683,(R u108 Z2197 108),Z3598,(R Z7746 u104 104)⟩,⟨(R u91 Z967 91),(R u121 Z2525 121),Z5116,(R u91 Z967 91)⟩,⟨(R u91 Z1429 91),(R Z2803 u86 86),Z7050,(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 (R Z1904 u69 69) 101),Z3198,(R Z7362 u104 104)⟩,⟨Z739,(R u37 Z2291 37),Z3663,(R Z7810 u104 104)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2589,Z5772,(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u91 Z1586 91),Z2860,Z7072,(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1733,(R u121 Z2934 121),(R Z7125 u94 94)⟩,⟨Z565,(R u37 Z1971 37),Z3311,(R Z7518 u94 94)⟩,⟨(R u8 Z785 8),Z2404,Z3793,(R u8 Z785 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2698,(R Z6320 u104 104),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R u1 Z101 1),Z1817,(R u121 Z2982 121),(R Z7150 u104 104)⟩,⟨(R Z665 u69 69),(R u108 Z2144 108),Z3412,(R (R Z7706 u94 94) u104 104)⟩,⟨Z888,Z2464,Z4291,Z888⟩,⟨(R u91 Z1388 91),Z2762,(R Z6620 u104 104),(R u91 Z1388 91)⟩⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u86 86),(R u37 Z1876 37),(R u121 Z3142 121),(R Z7257 u104 104)⟩,⟨(R u70 Z699 70),(R u108 Z2205 108),Z3613,(R Z7771 u104 104)⟩,⟨Z989,Z2554,Z5192,Z989⟩,⟨(R u85 Z1488 85),Z2827,Z7054,(R u85 Z1488 85)⟩⟩,⟨⟨Z459,(R u37 Z1908 37),(R Z3210 u94 94),(R Z7374 u104 104)⟩,⟨Z755,(R u101 Z2316 101),Z3670,(R Z7814 u104 104)⟩,⟨Z1148,Z2593,Z5848,Z1148⟩,⟨(R u91 Z1597 91),Z2867,Z7077,(R u91 Z1597 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u88 Z1641 88),Z2890,Z7085⟩,⟨Z491,(R u101 (R u70 Z1938 70) 101),Z3247,Z7407⟩,⟨Z763,Z2336,Z3742,Z763⟩,⟨(R u88 Z1181 88),Z2630,Z6130,(R u88 Z1181 88)⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),Z1761,(R u121 Z2942 121),Z7131⟩,⟨(R u108 Z607 108),(R u101 Z1996 101),Z3317,(R Z7541 u104 104)⟩,⟨(R Z827 u72 72),Z2432,Z3814,(R Z827 u72 72)⟩,⟨Z1347,(R u101 Z2732 101),(R (R Z6504 u94 94) u104 104),Z1347⟩⟩,⟨⟨(R u65 Z130 65),(R u4 Z1825 4),(R u121 (R u91 Z3040 91) 121),Z7162⟩,⟨Z671,(R u108 Z2156 108),Z3420,(R (R Z7711 u94 94) u104 104)⟩,⟨Z909,(R u108 Z2473 108),Z4908,Z909⟩,⟨(R u91 Z1421 91),Z2776,Z7039,(R u91 Z1421 91)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R u101 Z1890 101),Z3172,(R Z7270 u104 104)⟩,⟨(R u70 Z715 70),(R u108 Z2270 108),Z3639,(R Z7803 u104 104)⟩,⟨(R u88 Z1026 88),Z2570,(R Z5437 u86 86),(R u88 Z1026 88)⟩,⟨Z1509,Z2853,Z7063,Z1509⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u37 (R u1 Z1666 1) 37),(R u88 Z2898 88),Z7091⟩,⟨Z510,Z1958,Z3259,(R Z7462 u104 104)⟩,⟨Z771,Z2354,Z3747,Z771⟩,⟨(R u85 Z1190 85),Z2644,Z6162,(R u85 Z1190 85)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1788,(R u57 Z2953 57),Z7135⟩,⟨Z639,(R u8 Z2031 8),Z3327,(R Z7545 u104 104)⟩,⟨(R u65 Z859 65),Z2437,Z3824,(R u65 Z859 65)⟩,⟨(R Z1356 u94 94),(R u101 Z2740 101),(R Z6570 u104 104),(R Z1356 u94 94)⟩⟩,⟨⟨(R u4 Z165 4),(R u4 Z1837 4),Z3096,Z7171⟩,⟨Z677,Z2168,Z3446,(R Z7743 u104 104)⟩,⟨Z933,(R Z2485 u104 104),Z5010,Z933⟩,⟨(R u91 Z1425 91),Z2800,Z7047,(R u91 Z1425 91)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),(R u101 Z1896 101),Z3186,Z7316⟩,⟨Z728,Z2276,Z3649,(R Z7807 u104 104)⟩,⟨(R Z1039 u68 68),Z2583,(R Z5497 u86 86),(R Z1039 u68 68)⟩,⟨Z1526,Z2857,Z7067,Z1526⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2930 121),(R (R Z7120 u94 94) u104 104)⟩,⟨(R u91 Z555 91),(R u37 Z1962 37),Z3292,(R Z7466 u104 104)⟩,⟨Z776,Z2379,Z3756,Z776⟩,⟨(R u88 (R Z1252 u72 72) 88),Z2683,(R Z6262 u104 104),(R u88 (R Z1252 u72 72) 88)⟩⟩,⟨⟨(R u65 Z70 65),Z1813,(R u121 Z2979 121),(R Z7147 u104 104)⟩,⟨Z644,Z2112,Z3386,(R Z7691 u94 94)⟩,⟨Z883,Z2451,Z3868,Z883⟩,⟨(R u91 Z1383 91),Z2753,(R Z6612 u104 104),(R u91 Z1383 91)⟩⟩,⟨⟨(R (R (R u70 (R Z294 u69 69) 70) u72 72) u86 86),(R u108 Z1858 108),(R u121 Z3136 121),Z7211⟩,⟨Z684,(R u108 Z2198 108),Z3602,(R Z7747 u104 104)⟩,⟨(R u91 Z971 91),(R u121 Z2529 121),Z5146,(R u91 Z971 91)⟩,⟨(R u91 Z1430 91),(R Z2804 u86 86),Z7051,(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z443 65),Z1905,(R Z3206 u94 94),(R Z7371 u104 104)⟩,⟨Z752,(R u101 Z2304 101),Z3665,(R Z7811 u104 104)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z2590,Z5775,(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u91 Z1590 91),Z2861,Z7073,(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1734,(R u121 Z2935 121),(R Z7126 u94 94)⟩,⟨(R u4 Z576 4),(R u37 Z1972 37),Z3312,(R Z7523 u104 104)⟩,⟨(R u8 Z794 8),Z2408,Z3794,(R u8 Z794 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2699,(R Z6370 u104 104),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1818,Z2998,(R Z7151 u104 104)⟩,⟨(R Z666 u69 69),(R u108 Z2145 108),Z3413,(R (R Z7707 u94 94) u104 104)⟩,⟨Z905,Z2465,(R Z4319 u86 86),Z905⟩,⟨(R u91 Z1389 91),Z2764,(R Z6622 u104 104),(R u91 Z1389 91)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u86 86),(R u37 Z1880 37),(R u121 Z3144 121),(R Z7266 u104 104)⟩,⟨(R u70 Z702 70),Z2214,Z3632,(R Z7772 u104 104)⟩,⟨(R u4 Z1005 4),Z2557,(R Z5212 u86 86),(R u4 Z1005 4)⟩,⟨(R u85 Z1493 85),Z2830,(R Z7057 u94 94),(R u85 Z1493 85)⟩⟩,⟨⟨Z480,(R u37 Z1910 37),Z3211,(R Z7375 u104 104)⟩,⟨Z757,(R u101 Z2317 101),Z3689,(R Z7815 u104 104)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z2594,Z6110,(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u91 Z1598 91),Z2870,Z7078,(R u91 Z1598 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u88 Z1649 88),(R u88 Z2892 88),(R Z7087 u104 104)⟩,⟨Z497,(R u101 Z1939 101),Z3251,(R (R Z7436 u94 94) u104 104)⟩,⟨Z764,Z2341,Z3743,Z764⟩,⟨(R u88 Z1182 88),Z2632,(R Z6138 u104 104),(R u88 Z1182 88)⟩⟩,⟨⟨(R u1 Z43 1),Z1763,(R u121 Z2943 121),Z7132⟩,⟨(R u108 Z610 108),(R u101 Z1997 101),Z3321,(R Z7542 u104 104)⟩,⟨(R Z828 u72 72),Z2433,Z3816,(R Z828 u72 72)⟩,⟨Z1353,(R u101 Z2734 101),(R Z6526 u94 94),Z1353⟩⟩,⟨⟨(R Z139 u68 68),(R u4 Z1828 4),(R u121 (R u91 Z3041 91) 121),Z7164⟩,⟨Z672,(R u108 Z2157 108),Z3441,(R Z7733 u104 104)⟩,⟨(R Z930 u86 86),(R u108 Z2474 108),Z4920,(R Z930 u86 86)⟩,⟨(R u91 Z1422 91),Z2777,(R Z7042 u94 94),(R u91 Z1422 91)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R u101 Z1891 101),Z3173,(R Z7271 u104 104)⟩,⟨(R Z720 u94 94),(R u108 Z2271 108),Z3642,(R Z7804 u104 104)⟩,⟨(R u88 Z1028 88),Z2577,(R Z5441 u86 86),(R u88 Z1028 88)⟩,⟨Z1518,Z2854,Z7064,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1672 1) 37),(R u88 Z2900 88),Z7092⟩,⟨(R u91 Z544 91),(R u37 Z1959 37),Z3260,(R Z7463 u104 104)⟩,⟨Z772,Z2355,Z3749,Z772⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),Z2647,(R Z6202 u104 104),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1791,(R u121 Z2973 121),Z7136⟩,⟨Z640,Z2032,Z3352,Z7553⟩,⟨(R u85 (R u65 Z862 65) 85),Z2438,Z3854,(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1358 u94 94),(R u101 (R u85 Z2742 85) 101),(R Z6606 u104 104),(R Z1358 u94 94)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u108 Z1846 108),(R u108 Z3097 108),(R Z7180 u104 104)⟩,⟨Z678,Z2170,Z3449,(R Z7744 u104 104)⟩,⟨(R Z934 u86 86),(R u121 Z2516 121),Z5075,(R Z934 u86 86)⟩,⟨(R u91 Z1426 91),(R Z2801 u86 86),Z7048,(R u91 Z1426 91)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1899 101),Z3195,(R (R Z7345 u94 94) u104 104)⟩,⟨Z733,(R u37 Z2278 37),Z3651,(R Z7808 u104 104)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z2587,(R Z5508 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u91 Z1580 91),Z2858,Z7068,(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1712,(R u121 Z2931 121),(R Z7122 u94 94)⟩,⟨(R u91 Z558 91),(R u37 Z1969 37),Z3297,(R Z7467 u104 104)⟩,⟨Z777,Z2380,Z3760,Z777⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),Z2694,(R Z6264 u104 104),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1814,(R u121 Z2980 121),(R Z7148 u104 104)⟩,⟨Z647,Z2117,Z3388,(R Z7696 u94 94)⟩,⟨Z885,(R Z2460 u44 44),(R Z4129 u86 86),Z885⟩,⟨(R u91 Z1385 91),Z2758,(R Z6614 u104 104),(R u91 Z1385 91)⟩⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R Z1867 u68 68) u104 104),(R u121 Z3137 121),(R (R Z7240 u94 94) u104 104)⟩,⟨Z687,(R u108 Z2201 108),Z3603,Z7756⟩,⟨(R u91 Z977 91),Z2541,Z5176,(R u91 Z977 91)⟩,⟨Z1447,(R Z2805 u86 86),Z7052,Z1447⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1906 37),(R Z3208 u94 94),(R Z7372 u104 104)⟩,⟨Z753,(R u101 Z2311 101),Z3666,(R Z7812 u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2591,Z5777,(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u91 Z1591 91),Z2862,(R Z7074 u104 104),(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨Z35,Z1735,(R u121 Z2939 121),(R Z7127 u94 94)⟩,⟨(R u108 Z595 108),(R u37 Z1973 37),Z3314,Z7527⟩,⟨Z806,Z2429,Z3799,Z806⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2700,(R Z6372 u104 104),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1819,(R u57 (R u27 Z3015 27) 57),Z7159⟩,⟨(R Z668 u69 69),(R u108 Z2147 108),Z3415,(R (R Z7708 u94 94) u104 104)⟩,⟨Z906,(R u108 Z2467 108),(R Z4355 u86 86),Z906⟩,⟨(R u91 Z1390 91),Z2771,(R Z6624 u104 104),(R u91 Z1390 91)⟩⟩,⟨⟨Z300,(R u37 Z1885 37),(R u121 Z3149 121),(R Z7267 u104 104)⟩,⟨(R u70 Z706 70),(R u108 Z2256 108),Z3633,(R Z7773 u104 104)⟩,⟨(R u88 Z1016 88),Z2560,(R Z5216 u86 86),(R u88 Z1016 88)⟩,⟨(R Z1496 u94 94),Z2834,Z7058,(R Z1496 u94 94)⟩⟩,⟨⟨Z481,(R u37 Z1911 37),Z3219,(R Z7376 u104 104)⟩,⟨Z758,(R u101 Z2320 101),Z3690,(R Z7816 u104 104)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z2600,Z6112,(R u88 (R u85 Z1176 85) 88)⟩,⟨Z1606,Z2871,Z7079,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u88 Z1652 88),(R u88 Z2894 88),Z7089⟩,⟨Z506,(R u101 (R u70 Z1940 70) 101),Z3257,(R Z7445 u104 104)⟩,⟨Z765,Z2351,Z3745,Z765⟩,⟨(R u88 Z1183 88),Z2639,(R Z6140 u104 104),(R u88 Z1183 88)⟩⟩,⟨⟨(R u1 Z44 1),Z1765,(R u121 Z2944 121),Z7133⟩,⟨(R Z612 u68 68),(R u101 Z1998 101),Z3323,(R Z7543 u104 104)⟩,⟨(R Z829 u72 72),Z2434,Z3817,(R Z829 u72 72)⟩,⟨(R Z1354 u94 94),(R u101 (R u85 Z2736 85) 101),(R Z6538 u104 104),(R Z1354 u94 94)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u4 Z1831 4),(R u108 Z3092 108),Z7167⟩,⟨Z674,(R u108 Z2158 108),Z3443,Z7737⟩,⟨(R Z931 u86 86),Z2477,Z4935,(R Z931 u86 86)⟩,⟨(R u91 Z1423 91),Z2778,Z7043,(R u91 Z1423 91)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),(R u101 Z1892 101),Z3174,(R Z7299 u104 104)⟩,⟨Z724,(R u108 Z2274 108),Z3644,(R Z7805 u104 104)⟩,⟨Z1030,Z2578,(R Z5442 u86 86),Z1030⟩,⟨Z1524,Z2855,Z7065,Z1524⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1692 65) 101),(R u88 Z2903 88),Z7093⟩,⟨(R u91 Z550 91),(R u37 Z1960 37),Z3263,(R Z7464 u104 104)⟩,⟨Z774,Z2376,Z3750,Z774⟩,⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),Z2670,(R Z6204 u104 104),(R u88 (R (R Z1250 u72 72) u86 86) 88)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1799,(R u121 Z2977 121),(R Z7137 u104 104)⟩,⟨Z642,(R u121 Z2093 121),Z3353,Z7561⟩,⟨(R u85 (R u65 Z868 65) 85),Z2439,Z3861,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1379 91),(R u101 (R u85 Z2745 85) 101),(R Z6608 u104 104),(R u91 Z1379 91)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1847,(R u108 Z3098 108),(R Z7194 u104 104)⟩,⟨Z681,(R Z2195 u44 44),Z3495,(R Z7745 u104 104)⟩,⟨(R Z935 u86 86),(R u121 Z2523 121),(R Z5100 u86 86),(R Z935 u86 86)⟩,⟨(R u91 Z1428 91),(R Z2802 u86 86),Z7049,(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1901 101),Z3196,(R Z7354 u104 104)⟩,⟨Z735,(R u37 Z2285 37),Z3661,(R Z7809 u104 104)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z2588,Z5600,(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u91 Z1585 91),Z2859,(R Z7071 u94 94),(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1723,(R u121 Z2932 121),(R Z7123 u94 94)⟩,⟨Z560,(R u37 Z1970 37),Z3304,(R (R Z7514 u94 94) u104 104)⟩,⟨(R u8 Z782 8),Z2382,Z3778,(R u8 Z782 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2697,(R Z6318 u104 104),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1815,(R u121 Z2981 121),(R Z7149 u104 104)⟩,⟨Z650,Z2135,Z3390,(R (R Z7697 u94 94) u104 104)⟩,⟨Z887,(R u108 Z2462 108),Z4247,Z887⟩,⟨(R u91 Z1387 91),Z2760,(R Z6618 u104 104),(R u91 Z1387 91)⟩⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u86 86),(R u37 Z1875 37),(R u121 Z3138 121),(R Z7249 u104 104)⟩,⟨Z690,(R u108 Z2203 108),Z3604,(R Z7770 u104 104)⟩,⟨(R u91 Z979 91),Z2553,Z5181,(R u91 Z979 91)⟩,⟨(R u85 Z1487 85),Z2806,Z7053,(R u85 Z1487 85)⟩⟩,⟨⟨Z455,(R u37 Z1907 37),(R Z3209 u94 94),(R Z7373 u104 104)⟩,⟨Z754,(R u101 Z2313 101),Z3668,(R Z7813 u104 104)⟩,⟨Z1113,Z2592,Z5805,Z1113⟩,⟨(R u91 Z1592 91),Z2864,Z7076,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1737,(R u121 Z2940 121),Z7128⟩,⟨(R u108 Z598 108),(R u37 Z1974 37),Z3315,(R Z7531 u104 104)⟩,⟨Z819,Z2430,Z3810,Z819⟩,⟨Z1307,(R u37 Z2703 37),Z6394,Z1307⟩⟩,⟨⟨(R u65 Z127 65),Z1821,(R u121 (R u91 Z3029 91) 121),Z7160⟩,⟨(R Z669 u69 69),(R u108 Z2154 108),Z3417,(R (R Z7709 u94 94) u104 104)⟩,⟨Z907,(R u108 Z2468 108),(R Z4363 u86 86),Z907⟩,⟨(R u91 Z1392 91),Z2774,Z7037,(R u91 Z1392 91)⟩⟩,⟨⟨Z326,(R u37 Z1888 37),(R u121 Z3150 121),(R Z7268 u104 104)⟩,⟨(R u70 Z708 70),(R u108 Z2259 108),Z3635,(R Z7774 u104 104)⟩,⟨Z1019,Z2563,Z5266,Z1019⟩,⟨Z1504,Z2841,(R Z7060 u104 104),Z1504⟩⟩,⟨⟨Z484,(R u37 Z1913 37),Z3245,Z7391⟩,⟨Z759,(R u101 Z2322 101),Z3691,Z759⟩,⟨(R u88 (R u85 Z1177 85) 88),Z2623,Z6114,(R u88 (R u85 Z1177 85) 88)⟩,⟨Z1622,Z2873,Z7080,Z1622⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14382 ok14382)
