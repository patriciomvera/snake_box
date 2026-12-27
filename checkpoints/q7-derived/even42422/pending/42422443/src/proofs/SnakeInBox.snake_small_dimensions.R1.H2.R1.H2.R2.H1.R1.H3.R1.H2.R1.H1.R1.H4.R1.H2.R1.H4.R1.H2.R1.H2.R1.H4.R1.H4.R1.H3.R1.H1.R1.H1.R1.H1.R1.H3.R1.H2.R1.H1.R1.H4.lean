import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s23805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563585773596) (lf 57349) (lf 57349)) (node (lf 89464347790445215167578120) (lf 98416626335770) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6375989319) (lf 1152999578523009038) (lf 6375989319) (lf 6375989319)) (lf 16443547829)) (node (node (lf 900812294652502150) (lf 8412471988117571960860) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695672361) (lf 122057803939932) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690001951) (lf 87968178733088) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808625)) (node (node (lf 85232590957989897477251082) (lf 9150539918246993887276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 9529573388) (lf 12953526425) (lf 12953526425)) (node (lf 108203214782563847118798918) (lf 884828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359007)) (node (node (lf 10625756950164884652056) (lf 806241099449761800) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 1044943972181000204) (lf 17114325167) (lf 17114325167)) (node (lf 140203773452463) (lf 1071978764487606352) (lf 140203773452463) (lf 140203773452463)) (lf 3277151))) (node (node (node (lf 1335443) (lf 138550008840236) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 16577429564) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 103364428267546) (lf 14430134419) (lf 14430134419)) (lf 141303956283577)) (node (node (lf 11678236815) (lf 7084387479601361141788) (lf 11678236815) (lf 11678236815)) (node (lf 417827) (lf 74772964802568) (lf 417827) (lf 417827)) (node (lf 53332690051153) (lf 7305703376888051138596) (lf 53332690051153) (lf 53332690051153)) (lf 116061638501487749844697152)) (node (node (lf 51129237069837) (lf 1035937878343729216) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 84668569567244) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 891809490490933296) (lf 62129454243941) (lf 62129454243941)) (lf 3522863)) (node (node (lf 6644080675) (lf 417804) (lf 6644080675) (lf 6644080675)) (node (lf 106115557171361) (lf 122053039210508) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084186217) (lf 140746079174748) (lf 70926084186217) (lf 70926084186217)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 16644636792) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 16577839214) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553853078) (lf 999883785980477466) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727732019293)) (node (node (lf 2080579607) (lf 9298185919634883772444) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574692) (lf 96766150443016) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510223393) (lf 999889284478255140) (lf 6510223393) (lf 6510223393)) (lf 9482770504547611443392)) (node (node (lf 12617777309) (lf 1135030264822464608) (lf 12617777309) (lf 12617777309)) (node (lf 95509714830349899919622172) (lf 891802890870751244) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 132506789404841) (lf 8560181066288524214332) (lf 132506789404841) (lf 132506789404841)) (lf 3408193)) (node (node (lf 95119098552453) (lf 122052099334156) (lf 95119098552453) (lf 95119098552453)) (node (lf 1745097) (lf 6493992582353198022670) (lf 1745097) (lf 1745097)) (lf 140753663541424) (lf 3449251))) (node (node (node (lf 22541666164743) (lf 8264916047727113371672) (lf 22541666164743) (lf 22541666164743)) (node (lf 105015240155279) (lf 1153030368271532102) (lf 105015240155279) (lf 105015240155279)) (node (lf 8255152219) (lf 792721500716531744) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634616894)) (node (node (lf 1677910025) (lf 9150620980841263448104) (lf 1677910025) (lf 1677910025)) (node (lf 1368215) (lf 9445624753240890982408) (lf 1368215) (lf 1368215)) (node (lf 59930430972003) (lf 12617351228) (lf 59930430972003) (lf 59930430972003)) (lf 3162383)) (node (node (lf 88521357582479) (lf 9150666047623862812768) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 17180917772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429734148749317144620) (lf 8560289158177139441734) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342667)) (node (node (lf 15503515811) (lf 16577052686) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575462789254) (lf 792711605917188110) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1728691) (lf 16107044931)))) (node (node (node (node (lf 90119) (lf 138548935098396) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 135800424103968) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 1071934784022478862) (lf 6375989263) (lf 6375989263)) (lf 1040503)) (node (node (lf 221195) (lf 6641602571436743295004) (lf 221195) (lf 221195)) (node (lf 11216124835161333661736) (lf 16576774236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 105784551419033653416149022) (lf 9445732852826087604256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023743041)) (node (node (lf 102265185861787) (lf 9150593961442522431532) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711622809) (lf 78070694395916) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777123) (lf 130856782774366) (lf 131407277777123) (lf 131407277777123)) (lf 3211553)) (node (node (lf 88521357631641) (lf 74774777298952) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 6174670860) (lf 70922862567473) (lf 70922862567473)) (node (lf 1144046262788341934) (lf 1153049056546455632) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342691))) (node (node (node (lf 73733) (lf 105565599039546) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 1466448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7852499029) (lf 10335649818) (lf 7852499029) (lf 7852499029)) (lf 1153058410315284664)) (node (node (lf 221203) (lf 1080973872201596956) (lf 221203) (lf 221203)) (node (lf 1466531) (lf 1071931485486940168) (lf 1466531) (lf 1466531)) (node (lf 8657838175) (lf 846766897147379748) (lf 8657838175) (lf 8657838175)) (lf 141304358969585)) (node (node (lf 6241394717) (lf 9150593972437638709312) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311931) (lf 738678302235164684) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454243881) (lf 96764271657008) (lf 62129454243881) (lf 62129454243881)) (lf 3326257)) (node (node (lf 1351717) (lf 96765009592332) (lf 1351717) (lf 1351717)) (node (lf 141300197728417) (lf 1071984262045827084) (lf 141300197728417) (lf 141300197728417)) (lf 70926084186161) (lf 3162479))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (node (lf 12617908397) (lf 135801498075184) (lf 12617908397) (lf 12617908397)) (node (lf 8120967255) (lf 1153006175592775706) (lf 8120967255) (lf 8120967255)) (lf 70926889361469)) (node (node (lf 10268893331) (lf 9298275991627431346204) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 122054918258696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17181712606) (lf 103365904662576) (lf 17181712606) (lf 17181712606)) (lf 3547567)) (node (node (lf 18144022421519) (lf 1117019164847833190) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 1044925280483049484) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803273) (lf 103361341521980) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 99517413499013) (lf 135805256138764) (lf 99517413499013) (lf 99517413499013)) (node (lf 1876101) (lf 738668411462385678) (lf 1876101) (lf 1876101)) (lf 2056437) (lf 3375485))) (node (node (node (lf 9740061028098481635332) (lf 9371720692151699734552) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458745999) (lf 16576643152) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255135771) (lf 846764697050382368) (lf 8255135771) (lf 8255135771)) (lf 141304358887647)) (node (node (lf 2214797321) (lf 9297969755648862617644) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 74774039101448) (lf 4362543157) (lf 4362543157)) (node (lf 15638241507) (lf 122059079008326) (lf 15638241507) (lf 15638241507)) (lf 3293455)) (node (node (lf 87421577519247) (lf 9150621013826612281444) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 999895880608120844) (lf 4362592287) (lf 4362592287)) (node (lf 1957999) (lf 1044943972449714246) (lf 1957999) (lf 1957999)) (lf 3260753)) (node (node (lf 1384489) (lf 78073312182286) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 8560136005003482988558) (lf 128106595147913) (lf 128106595147913)) (lf 8121131109) (lf 1008900880973791243)))) (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 792723697793630244) (lf 101716705222821) (lf 101716705222821)) (node (lf 184724396580942) (lf 1044913186124136462) (lf 184724396580942) (lf 184724396580942)) (lf 2089207)) (node (node (lf 9887652997285959254020) (lf 7822194192156302082076) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132503030833321) (lf 135805256171624) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202699579551) (lf 108862657576996) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 2214830107) (lf 9298239971626505338924) (lf 2214830107) (lf 2214830107)) (node (lf 11585104751533025091634) (lf 78072573444108) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407143526599) (lf 140753058660456) (lf 131407143526599) (lf 131407143526599)) (lf 3227941)) (node (node (lf 123708011454617) (lf 1044933528968298504) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288176160) (lf 130849266335756) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70926084202605) (lf 1044957166320730204) (lf 70926084202605) (lf 70926084202605)) (lf 3424615))) (node (node (node (lf 303109) (lf 131954281152576) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 2023516) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151175) (lf 8781442897289941483546) (lf 5839151175) (lf 5839151175)) (lf 8389615707)) (node (node (lf 14161240211) (lf 8412670146501176623132) (lf 14161240211) (lf 14161240211)) (node (lf 4094074917) (lf 693629114774667272) (lf 4094074917) (lf 4094074917)) (node (lf 70925010329633) (lf 891802893421166628) (lf 70925010329633) (lf 70925010329633)) (lf 141304224686273)) (node (node (lf 4093878285) (lf 9298276011418640646208) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 891800691847462924) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500738601) (lf 96764271755312) (lf 66527500738601) (lf 66527500738601)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 135802974158860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 1153052355081388044) (lf 141300197630113) (lf 141300197630113)) (lf 62129454063665) (lf 3309935))) (node (node (node (lf 11208302727) (lf 139654083887216) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 108859637760070) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510256153) (lf 8560027928508030550048) (lf 6510256153) (lf 6510256153)) (lf 141304224768189)) (node (node (lf 10671546515) (lf 1026930677478359080) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 792708306576998408) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 122057602613296) (lf 6913040483) (lf 6913040483)) (lf 3227913)) (node (node (lf 86440483642843358226989070) (lf 9150548947436481200212) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115557138605) (lf 12616957964) (lf 106115557138605) (lf 106115557138605)) (node (lf 8855486620552901755048) (lf 999907975236288582) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 130853897093132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 9530114062) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023651) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 1135017067461705752) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731410574) (lf 7248412723) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 68725987057693) (lf 8781541979780278698016) (lf 68725987057693) (lf 68725987057693)) (lf 140203773386943)) (node (node (lf 828750302635278472) (lf 9298023798844391161900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 74774039199752) (lf 4362543145) (lf 4362543145)) (node (lf 15638241445) (lf 753744) (lf 15638241445) (lf 15638241445)) (lf 3227925)) (node (node (lf 122608365592719) (lf 9372063014101892137072) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 1153018270220419084) (lf 4228243487) (lf 4228243487)) (node (lf 69826438324271) (lf 1153030364848816198) (lf 69826438324271) (lf 69826438324271)) (lf 3277139)) (node (node (lf 26940786647049) (lf 806234503587856410) (lf 26940786647049) (lf 26940786647049)) (node (lf 876623) (lf 8560181040999756775438) (lf 876623) (lf 876623)) (lf 7852564533) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 13423181868) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 90167940087844) (lf 128104447385737) (lf 128104447385737)) (node (lf 184725470445649) (lf 720660608143589402) (lf 184725470445649) (lf 184725470445649)) (lf 8121131113)) (node (node (lf 9961593105864873598986) (lf 9297933718055750565916) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1080969475564880040) (lf 9126903816) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1144037465621446814) (lf 127554355527716) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926620958785)) (node (node (lf 1946378253) (lf 1080973873409556526) (lf 1946378253) (lf 1946378253)) (node (lf 855787295844221082) (lf 792718200033984524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076870068535266394278) (lf 891809488611885104) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522857)) (node (node (lf 1008911880453079196) (lf 98415820259340) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 7248510988) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856913457) (lf 127550597431388) (lf 62129856913457) (lf 62129856913457)) (lf 3228009))) (node (node (node (lf 1105927) (lf 15034024032) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 16577790056) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976533143) (lf 8191246166121964421146) (lf 122609976533143) (lf 122609976533143)) (lf 16980598971)) (node (node (lf 10182981059645553180690) (lf 9150593952646429409308) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 134702591025317) (lf 738665111048454152) (lf 134702591025317) (lf 134702591025317)) (node (lf 70925010313297) (lf 1071946878650286116) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171700960)) (node (node (lf 103914654638235) (lf 1008923977697722454) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311901) (lf 87968178241548) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044840) (lf 8781695110963702595632) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277117)) (node (node (lf 99517145063587) (lf 16576544780) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602263833815416992) (lf 7305631307199385174030) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141303419363505) (lf 3539315))) (node (node (node (lf 13355835527) (lf 8264843990133075312664) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567662002214) (lf 108859637858374) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12691900407449786155032) (lf 122056528871456) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 139105000128700)) (node (node (lf 14429642887) (lf 8486529186987256873000) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 891787498379329544) (lf 1466519) (lf 1466519)) (node (lf 15369789603) (lf 108864268189756) (lf 15369789603) (lf 15369789603)) (lf 3244301)) (node (node (lf 88521357615255) (lf 9298276022413756923988) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 14898937868) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449976939) (lf 999907975236386886) (lf 7449976939) (lf 7449976939)) (lf 3195211)) (node (node (lf 6912598055) (lf 140754065293324) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 130851414065166) (lf 127008023044231) (lf 127008023044231)) (lf 2056403) (lf 3506559))) (node (node (node (lf 756688309476966532) (lf 8265105198911463276568) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 130853897093200) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861148) (lf 87968178634784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841401)) (node (node (lf 828750302635278472) (lf 1080973873275338796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 1071931485487726600) (lf 8120639513) (lf 8120639513)) (node (lf 57731273482311) (lf 15972810832) (lf 57731273482311) (lf 57731273482311)) (lf 3195163)) (node (node (lf 53328528793629) (lf 806229004821676040) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 103361341259788) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567638062) (lf 130849266434128) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3244381)) (node (node (lf 57727112224777) (lf 98416626106394) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 78071500242958) (lf 5436465223) (lf 5436465223)) (lf 16712114357) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 13423050780) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582280) (lf 1071955127940530202) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731143) (lf 999877188910809102) (lf 7449731143) (lf 7449731143)) (lf 16443416757)) (node (node (lf 900812294652502148) (lf 8486258964412544385052) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446957) (lf 122053777408092) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364451415) (lf 1071944679627128864) (lf 69825364451415) (lf 69825364451415)) (lf 70927023808609)) (node (node (lf 85232590957988797898440714) (lf 8265105209906579554348) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 792711602964119564) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798886) (lf 15972810844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440927)) (node (node (lf 10625756967207516225564) (lf 891811141637423112) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 108858899480588) (lf 17114325151) (lf 17114325151)) (node (lf 139654084813030) (lf 1153043558988234832) (lf 139654084813030) (lf 139654084813030)) (lf 3318163))) (node (node (node (lf 89070240841860) (lf 13423198254) (lf 89070240841860) (lf 89070240841860)) (node (lf 6789194545579406164104) (lf 13289021510) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661972979858) (lf 10335420442) (lf 117661972979858) (lf 117661972979858)) (lf 141303956185273)) (node (node (lf 95668115988614) (lf 8265006121918684200988) (lf 95668115988614) (lf 95668115988614)) (node (lf 417811) (lf 999873890375270408) (lf 417811) (lf 417811)) (node (lf 70925010329693) (lf 792723699739787300) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002361)) (node (node (lf 51131384569883) (lf 1080973874617516096) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 999883785980035084) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500755045) (lf 96763197915184) (lf 66527500755045) (lf 66527500755045)) (lf 3178801)) (node (node (lf 11208532131) (lf 1466380) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728441) (lf 1071978764487606284) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129722695761) (lf 1071978764487721054) (lf 62129722695761) (lf 62129722695761)) (lf 3260781))) (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 17181335680) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272597) (lf 1044919782925271066) (lf 6510272597) (lf 6510272597)) (lf 68727732019261)) (node (node (lf 1677910023) (lf 9150620974244193681436) (lf 1677910023) (lf 1677910023)) (node (lf 516153) (lf 108860778528776) (lf 516153) (lf 516153)) (node (lf 8657838113) (lf 8781650068370359042084) (lf 8657838113) (lf 8657838113)) (lf 9482761497348356702400)) (node (node (lf 1302559) (lf 1080989268317175908) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 90165322481676) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136904835915945) (lf 891816087560699964) (lf 136904835915945) (lf 136904835915945)) (lf 3440961)) (node (node (lf 125905692598437) (lf 122057803939852) (lf 125905692598437) (lf 125905692598437)) (node (lf 1876169) (lf 7305649321597894688782) (lf 1876169) (lf 1876169)) (lf 140753663492272) (lf 3539321))) (node (node (node (lf 9740061028098481635332) (lf 8855211858086892765208) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458762415) (lf 6174670899) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869851) (lf 792721501521838112) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186097745982)) (node (node (lf 2214797321) (lf 9150666016837537234984) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 74772965359624) (lf 2023591) (lf 2023591)) (node (lf 59930162520101) (lf 140750105870396) (lf 59930162520101) (lf 59930162520101)) (lf 3211535)) (node (node (lf 105014166282383) (lf 9298240000213807661152) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808193998979228) (lf 891809487940616204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788193594314407980) (lf 999907976175927366) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178833)) (node (node (lf 15503581351) (lf 891811142040076302) (lf 15503581351) (lf 15503581351)) (node (lf 126458200121478) (lf 792711606990929934) (lf 126458200121478) (lf 126458200121478)) (lf 9224480056518695862450) (lf 1008889885857349643)))) (node (node (node (node (lf 155655) (lf 94569274638376) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 98417028988960) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731087) (lf 1152999578523107342) (lf 7449731087) (lf 7449731087)) (lf 974951)) (node (node (lf 1206980094170578948) (lf 6862963500321660567580) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318524526761) (lf 130853897093212) (lf 97318524526761) (lf 97318524526761)) (node (lf 140202833862871) (lf 1071944679627259936) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590897)) (node (node (lf 102265051635858) (lf 8486529189186280128556) (lf 102265051635858) (lf 102265051635858)) (node (lf 9150449853405299277976) (lf 78071499702284) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 128108608643271) (lf 140752387571806) (lf 128108608643271) (lf 128108608643271)) (lf 3277089)) (node (node (lf 106113677910173) (lf 98415418245128) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 122052099571724) (lf 70922862469153) (lf 70922862469153)) (node (lf 139654017630382) (lf 130849266565200) (lf 139654017630382) (lf 139654017630382)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 138550948364346) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 974928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 761941) (lf 792718202181648410) (lf 761941) (lf 761941)) (lf 1121531563521933496)) (node (node (lf 679955) (lf 1117002669220626460) (lf 679955) (lf 679955)) (node (lf 1466515) (lf 6051171642093026263048) (lf 1466515) (lf 1466515)) (node (lf 6510338081) (lf 891802891542118436) (lf 6510338081) (lf 6510338081)) (lf 141304358904033)) (node (node (lf 33537319477261) (lf 9298167925027583557696) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 10737680396) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500754985) (lf 1071953475720052784) (lf 66527500754985) (lf 66527500754985)) (lf 3391797)) (node (node (lf 55528357437477) (lf 135801497583628) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288670369) (lf 1153049056546455564) (lf 106115288670369) (lf 106115288670369)) (lf 62129722499121) (lf 3211631))) (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (node (lf 12617883812) (lf 891816085010481203) (lf 12617883812) (lf 12617883812)) (node (lf 6510272537) (lf 84669643849754) (lf 6510272537) (lf 6510272537)) (lf 68727329366109)) (node (node (lf 10671562903) (lf 9372062967922403770396) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 127552476479496) (lf 1515699) (lf 1515699)) (node (lf 15101313184) (lf 108863462883376) (lf 15101313184) (lf 15101313184)) (lf 3383707)) (node (node (lf 34636831121423) (lf 1117024662405972080) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187741) (lf 90167201529868) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904835670185) (lf 1071960072789917756) (lf 136904835670185) (lf 136904835670185)) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 12013371404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125358554284164) (lf 96766553096206) (lf 125358554284164) (lf 125358554284164)) (lf 2007267) (lf 3391869))) (node (node (node (lf 1188972293469052932) (lf 963880281621315608) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 855780697969049742) (lf 122057803939920) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68725718605853) (lf 891800693324169248) (lf 68725718605853) (lf 68725718605853)) (lf 141304358887615)) (node (node (lf 3825410057) (lf 7084387488397454164012) (lf 3825410057) (lf 3825410057)) (node (lf 3825639465) (lf 1071931485487497224) (lf 3825639465) (lf 3825639465)) (node (lf 128108474425509) (lf 127556637229126) (lf 128108474425509) (lf 128108474425509)) (lf 3326223)) (node (node (lf 105014032031887) (lf 9150666049822886068324) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 1044931877552914444) (lf 8523358271) (lf 8523358271)) (node (lf 62129856929895) (lf 8781695123058330501190) (lf 62129856929895) (lf 62129856929895)) (lf 3293521)) (node (node (lf 22542605918217) (lf 98415820898318) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 891790796914212878) (lf 15638012041) (lf 15638012041)) (lf 8121131061) (lf 1080969471201902603)))) (node (node (node (node (lf 548883) (lf 95669054717996) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 792723702357032996) (lf 97318121808009) (lf 97318121808009)) (node (lf 184725470322766) (lf 1071934784022609934) (lf 184725470322766) (lf 184725470322766)) (lf 2023655)) (node (node (lf 1171471) (lf 7895981168451274506268) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 693629111150673928) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139653010940118) (lf 11006509092) (lf 139653010940118) (lf 139653010940118)) (lf 70926889525313)) (node (node (lf 18143888236557) (lf 9298276000423524368428) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1071934784021839884) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143526567) (lf 15972810860) (lf 131407143526567) (lf 131407143526567)) (lf 3309861)) (node (node (lf 864779649745649816) (lf 1112516660436992008) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268019740704) (lf 140746078945292) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856946257) (lf 122053039210588) (lf 62129856946257) (lf 62129856946257)) (lf 3457383))) (node (node (node (lf 11074084997) (lf 136352327729216) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 14899634270) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054855) (lf 7305757414586021543962) (lf 6376054855) (lf 6376054855)) (lf 8389615675)) (node (node (lf 945853788618670227) (lf 8855392004271011168284) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7852171301) (lf 720650713344245768) (lf 7852171301) (lf 7852171301)) (node (lf 6510321745) (lf 90166128148516) (lf 6510321745) (lf 6510321745)) (lf 141303956250849)) (node (node (lf 6241361933) (lf 1035944475950366804) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977629) (lf 87966299193356) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642281) (lf 1071953475720151088) (lf 66528037642281) (lf 66528037642281)) (lf 3473719)) (node (node (lf 88255274414894044026257412) (lf 5369126924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7121298999747529801888) (lf 693632413309550606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70926083956785) (lf 3482023))) (node (node (node (lf 13355786375) (lf 139654620758136) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 135802974240838) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120868889) (lf 108862389141536) (lf 8120868889) (lf 8120868889)) (lf 141304224719037)) (node (node (lf 14429642899) (lf 1035937876733116456) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 792708307382304776) (lf 2023609) (lf 2023609)) (node (lf 7181492323) (lf 127555160834096) (lf 7181492323) (lf 7181492323)) (lf 3326217)) (node (node (lf 86441664369572614550798358) (lf 8412724220483030745172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557073053) (lf 13288128524) (lf 106115557073053) (lf 106115557073053)) (node (lf 9150634525732254580904) (lf 108858899562566) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511)) (node (node (lf 8412526040113757855876) (lf 140746078707724) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736546106338197510) (lf 9530212366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635) (lf 3408255))) (node (node (node (lf 110511187370117) (lf 7896161310237346398232) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715618958) (lf 12013371472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725718556701) (lf 87967104892960) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106302)) (node (node (lf 87971199107208) (lf 9371810775139363586092) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120705081) (lf 1071931485487595528) (lf 8120705081) (lf 8120705081)) (node (lf 16443547813) (lf 14898937936) (lf 16443547813) (lf 16443547813)) (lf 3277077)) (node (node (lf 8191210140627843104918) (lf 9372081028500401651824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 891816085010481164) (lf 8523341871) (lf 8523341871)) (node (lf 110621361578709332567834702) (lf 122052099670096) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3227993)) (node (node (lf 57727649128485) (lf 12013748250) (lf 57727649128485) (lf 57727649128485)) (node (lf 647179) (lf 891790798793261070) (lf 647179) (lf 647179)) (lf 16980582645) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 90166127910948) (lf 101716705222793) (lf 101716705222793)) (node (lf 102157552558725185994768402) (lf 720660608948895770) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8658034793)) (node (node (lf 95668115988614) (lf 8855220867485170778140) (lf 95668115988614) (lf 95668115988614)) (node (lf 1080969475564863656) (lf 792708304429219848) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139652943757470) (lf 11006738468) (lf 139652943757470) (lf 139652943757470)) (lf 70926084087873)) (node (node (lf 4093878299) (lf 8855446057362144362542) (lf 4093878299) (lf 4093878299)) (node (lf 1126004373065261234) (lf 846761396367736844) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076843046387410583718) (lf 891809489417191472) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440943)) (node (node (lf 1008911880453079192) (lf 135799215603724) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 130849266434060) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084202577) (lf 1071984262045827164) (lf 70926084202577) (lf 70926084202577)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 15302459492) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 1466476) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951430) (lf 8560181047596826542106) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816699)) (node (node (lf 10182981059645284696068) (lf 8486529180390187106332) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 846777897163571364) (lf 738665111853760520) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555735073) (lf 999889283538714660) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171700928)) (node (node (lf 10738704538) (lf 1117010368754810966) (lf 10738704538) (lf 10738704538)) (node (lf 33538661785629) (lf 11006148620) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196226605860028456) (lf 1071953475720282160) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309885)) (node (node (lf 125905424130211) (lf 6174433292) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 720654011879129102) (lf 581699) (lf 581699)) (lf 141303419314353) (lf 3252619))) (node (node (node (lf 13355901063) (lf 7084324427007554584600) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 108863664521286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956272664) (lf 127554087092256) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 140754468896956)) (node (node (lf 7895918115861830975622) (lf 8855464068462118993960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 8191246156226359771144) (lf 1564839) (lf 1564839)) (node (lf 15504007331) (lf 12617121852) (lf 15504007331) (lf 15504007331)) (lf 3260685)) (node (node (lf 88521357615247) (lf 9150593984532266614870) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905906333) (lf 15570108428) (lf 139100905906333) (lf 139100905906333)) (node (lf 8255283307) (lf 108858899660870) (lf 8255283307) (lf 8255283307)) (lf 3244363)) (node (node (lf 11745435815) (lf 806229005224329230) (lf 11745435815) (lf 11745435815)) (node (lf 126458200129735) (lf 140747018862606) (lf 126458200129735) (lf 126458200129735)) (lf 2056371) (lf 3539327))) (node (node (node (lf 900803497552822404) (lf 9150548914451132366872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622125) (lf 140746078945331) (lf 35737416622125) (lf 35737416622125)) (node (lf 12839492372788973043740) (lf 1153009474127659040) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841393)) (node (node (lf 101165808427144) (lf 1117002670294368300) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622761) (lf 693632409685573644) (lf 12416622761) (lf 12416622761)) (node (lf 61029942616135) (lf 17180917840) (lf 61029942616135) (lf 61029942616135)) (lf 3244315)) (node (node (lf 53328528793625) (lf 806234502379896840) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 108857020432396) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735783) (lf 140746079043664) (lf 140203907735783) (lf 140203907735783)) (lf 3277149)) (node (node (lf 57727649128457) (lf 84670381948954) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 999877188910710798) (lf 6376005711) (lf 6376005711)) (lf 16980549861) (lf 94568469331996))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 89464347826477860678565896) (lf 12013797408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5302181903) (lf 1044913185855602702) (lf 5302181903) (lf 5302181903)) (lf 9298276040562678857908)) (node (node (lf 106507) (lf 8855193845887406506012) (lf 106507) (lf 106507)) (node (lf 11216124826914795126824) (lf 135804584968284) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 69825364451359) (lf 1153009474127757344) (lf 69825364451359) (lf 69825364451359)) (lf 70927023808577)) (node (node (lf 837756402579759250) (lf 9150548925446248644652) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 846754799297871884) (lf 12416524441) (lf 12416524441)) (node (lf 108203214755541699262988326) (lf 127558247841886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490079)) (node (node (lf 10625756967207516225560) (lf 74772159815688) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 1071965570347876364) (lf 1581121) (lf 1581121)) (node (lf 131957436235950) (lf 127550597431376) (lf 131957436235950) (lf 131957436235950)) (lf 3514795))) (node (node (node (lf 1089541) (lf 131953073193006) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 16577511494) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 10335518746) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 1204243) (lf 8855301932278463594524) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 1044909887320064008) (lf 1482931) (lf 1482931)) (node (lf 53332690051105) (lf 792723700545093668) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002353)) (node (node (lf 2214830093) (lf 1144024269400817728) (lf 2214830093) (lf 2214830093)) (node (lf 35738222026797) (lf 1044919782924828684) (lf 35738222026797) (lf 35738222026797)) (node (lf 57731273498665) (lf 999895880608383024) (lf 57731273498665) (lf 57731273498665)) (lf 3211569)) (node (node (lf 15235063971) (lf 2023436) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 1153043558988234764) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129722695729) (lf 1071984262045859944) (lf 62129722695729) (lf 62129722695729)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 891811144321777712) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120885333) (lf 84669643751450) (lf 8120885333) (lf 8120885333)) (lf 70926889492573)) (node (node (lf 5838675991) (lf 9150666010240467468316) (lf 5838675991) (lf 5838675991)) (node (lf 466983) (lf 9127460872) (lf 466983) (lf 466983)) (node (lf 70925010214945) (lf 1071946878650515492) (lf 70925010214945) (lf 70925010214945)) (lf 3162371)) (node (node (lf 18144022454287) (lf 1117018065336205412) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 90166127788044) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506789388457) (lf 8781541995173441486908) (lf 132506789388457) (lf 132506789388457)) (lf 3473729)) (node (node (lf 125906229469349) (lf 135804584968204) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646725) (lf 738668410388643854) (lf 1646725) (lf 1646725)) (lf 111830139851395718072385586) (lf 3187075))) (node (node (node (lf 1188963496369373188) (lf 9150359763266782461976) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403519221903) (lf 12013240400) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376087579) (lf 8191147090228696973344) (lf 6376087579) (lf 6376087579)) (lf 115457101795695841518534718)) (node (node (lf 270361) (lf 6862999537914772619308) (lf 270361) (lf 270361)) (node (lf 2023575) (lf 999873890375827464) (lf 2023575) (lf 2023575)) (node (lf 59930430971941) (lf 13288210502) (lf 59930430971941) (lf 59930430971941)) (lf 3244303)) (node (node (lf 122606352326799) (lf 9298276029010826690656) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 96762392346636) (lf 1564735) (lf 1564735)) (node (lf 13429788191944845590572) (lf 8781650087062056714310) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211601)) (node (node (lf 15503515783) (lf 78070694699022) (lf 15503515783) (lf 15503515783)) (node (lf 15638012103) (lf 7305757407988951777294) (lf 15638012103) (lf 15638012103)) (lf 2007157) (lf 1008889885857701912)))) (node (node (node (node (lf 286727) (lf 13423149096) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 12013830180) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192783) (lf 999877189850349582) (lf 62128917192783) (lf 62128917192783)) (lf 974935)) (node (node (lf 1206988890263601156) (lf 7084324429206577840156) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132503030849709) (lf 140749501890652) (lf 132503030849709) (lf 132503030849709)) (node (lf 123710025162911) (lf 96768029491236) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590881)) (node (node (lf 102265185853586) (lf 9150611975841031946284) (lf 102265185853586) (lf 102265185853586)) (node (lf 1531963) (lf 999877188910170124) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 15570141288) (lf 131407277777095) (lf 131407277777095)) (lf 3326241)) (node (node (lf 123705863954585) (lf 135798813589512) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241712) (lf 127550328799244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1974385) (lf 140746079174736) (lf 1974385) (lf 1974385)) (lf 3391845))) (node (node (node (lf 106501) (lf 13423345728) (lf 106501) (lf 106501)) (node (lf 8560118009301034107016) (lf 2023504) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16376307922) (lf 792718202986954778) (lf 16376307922) (lf 16376307922)) (lf 1153058410315186360)) (node (node (lf 1812127763) (lf 1144024266984898588) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 639585920051429384) (lf 1482805) (lf 1482805)) (node (lf 70925010329681) (lf 891802892347424804) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751857)) (node (node (lf 51129505521677) (lf 9150666030031676768320) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 792721498568917004) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642341) (lf 999895880608481328) (lf 66528037642341) (lf 66528037642341)) (lf 3424565)) (node (node (lf 88253503491431971867082756) (lf 108856349188108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 130849266565132) (lf 141300197695665) (lf 141300197695665)) (lf 70926084153425) (lf 3244399))) (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (node (lf 103365905588388) (lf 108857020432435) (lf 103365905588388) (lf 103365905588388)) (node (lf 8120885273) (lf 90170691190816) (lf 8120885273) (lf 8120885273)) (lf 68726792364093)) (node (node (lf 10268893319) (lf 8412490009113151242280) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 9127690248) (lf 1564857) (lf 1564857)) (node (lf 140752589668512) (lf 11811815472) (lf 140752589668512) (lf 140752589668512)) (lf 3178761)) (node (node (lf 52229017165839) (lf 1135039060915486832) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 1071946878649925644) (lf 103916399599773) (lf 103916399599773)) (node (lf 9150666052579048063176) (lf 8781695117560772362300) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211591)) (node (node (lf 8412526040113757855906) (lf 16576774156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 103363622961166) (lf 1630279) (lf 1630279)) (lf 2007251) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 1008916277895102488) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410598) (lf 135804584968272) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057749) (lf 8191246169420499304480) (lf 68725987057749) (lf 68725987057749)) (lf 141304358756543)) (node (node (lf 88520954929289) (lf 8855301941074556616748) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639449) (lf 999873890375925768) (lf 3825639449) (lf 3825639449)) (node (lf 15369789605) (lf 13288439878) (lf 15369789605) (lf 15369789605)) (lf 3178773)) (node (node (lf 122606218076303) (lf 9150666050922397696102) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 96764271394828) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574827) (lf 9445777909713082318918) (lf 69826572574827) (lf 69826572574827)) (lf 3342673)) (node (node (lf 26940786663433) (lf 98415821029390) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325832) (lf 891790797719519246) (lf 127556839325832) (lf 127556839325832)) (lf 8389566565) (lf 1080981565829988363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266124582956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 891811143516471332) (lf 128104984289445) (lf 128104984289445)) (node (lf 1513271053890756686) (lf 87971265249306) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023639)) (node (node (lf 9961593097067773902854) (lf 8855211860285916020764) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8855301943827497320616) (lf 720650709317550088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123160269340830) (lf 11006607396) (lf 123160269340830) (lf 123160269340830)) (lf 70926621089889)) (node (node (lf 33537319477275) (lf 9372062976718496792620) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 1152999578522468364) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407143297191) (lf 17180917868) (lf 131407143297191) (lf 131407143297191)) (lf 3375401)) (node (node (lf 1008894837821505688) (lf 98415418376200) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228420168508112928) (lf 122052099670028) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 62129856946225) (lf 1071978764487606364) (lf 62129856946225) (lf 62129856946225)) (lf 3539303))) (node (node (node (lf 1122437) (lf 139650862661696) (lf 1122437) (lf 1122437)) (node (lf 59926672416805) (lf 16577708126) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839052823) (lf 846761398515499034) (lf 5839052823) (lf 5839052823)) (lf 8523833435)) (node (node (lf 10182836931263069306884) (lf 8412724189696705167388) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 93091568025198314593337380) (lf 90169080578056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838173) (lf 1044925280483409956) (lf 8657838173) (lf 8657838173)) (lf 141303956250817)) (node (node (lf 6241624093) (lf 1080980472224153684) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 87967104499724) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 999895881548021808) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522871)) (node (node (lf 88255274414894044227608580) (lf 12013142028) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595480224) (lf 693632414114856974) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141303419363561) (lf 3359091))) (node (node (node (lf 10134610055) (lf 6346382606463792283672) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 108857825738803) (lf 61027123585039) (lf 61027123585039)) (node (lf 8120967193) (lf 10738073632) (lf 8120967193) (lf 8120967193)) (lf 140754468946164)) (node (node (lf 10671546503) (lf 1080973873006903336) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 8191147077034557440008) (lf 1564851) (lf 1564851)) (node (lf 106993846205060452603936802) (lf 11812044848) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3178765)) (node (node (lf 86441664369572614550765582) (lf 9150593983432754987092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472877) (lf 655372) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150666052579047833768) (lf 1071965570347958342) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342663)) (node (node (lf 3154452519) (lf 140749501890572) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 127552879132686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023603) (lf 3441023))) (node (node (node (lf 110512261111941) (lf 8265096191712208519192) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 7986839632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861204) (lf 999887084515360800) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099733975230)) (node (node (lf 101165808427158) (lf 963880282963492908) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825541145) (lf 8560289124092278980616) (lf 3825541145) (lf 3825541145)) (node (lf 1099005867797004452) (lf 15570108496) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326229)) (node (node (lf 1318945) (lf 9372081032898448162936) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 103360267517964) (lf 8523341855) (lf 8523341855)) (node (lf 110621361578709332567834670) (lf 127550328897616) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3178845)) (node (node (lf 31338833158153) (lf 846775146571595802) (lf 31338833158153) (lf 31338833158153)) (node (lf 876635) (lf 8781541969884674048014) (lf 876635) (lf 876635)) (lf 16712114405) (lf 94568200896536)))) (node (node (node (node (lf 1204359) (lf 126455380754476) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 98417297424420) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 90170288537626) (lf 14430150867) (lf 14430150867)) (lf 8121032761)) (node (node (lf 10604372102) (lf 6862999529118679597084) (lf 10604372102) (lf 10604372102)) (node (lf 434227) (lf 846751500762972168) (lf 434227) (lf 434227)) (node (lf 1843297) (lf 130852890460196) (lf 1843297) (lf 1843297)) (lf 116061638510497148659695712)) (node (node (lf 6241361947) (lf 7084387492795500675124) (lf 6241361947) (lf 6241361947)) (node (lf 9224227824150620029082) (lf 891797393312530444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266164902) (lf 8191246178216592326704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457327)) (node (node (lf 1008911880453062808) (lf 98416625664012) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 140746079043596) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084202545) (lf 1153049056546455644) (lf 70926084202545) (lf 70926084202545)) (lf 3178861))) (node (node (node (lf 1543577607) (lf 15436677222) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 2023532) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951382) (lf 891797395863027738) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139654890217658)) (node (node (lf 10182981059645553131524) (lf 8855464061865049227292) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1098981675520925874) (lf 738665112927502344) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 70925010313249) (lf 90167201988644) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506747171569856)) (node (node (lf 103364831715482) (lf 1080987069293920352) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570810909) (lf 792723697592205324) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506789404901) (lf 891816086486958140) (lf 132506789404901) (lf 132506789404901)) (lf 3350935)) (node (node (lf 99517413499043) (lf 12013240332) (lf 99517413499043) (lf 99517413499043)) (node (lf 680003) (lf 8560009904213916385294) (lf 680003) (lf 680003)) (lf 140753663541480) (lf 3375481))) (node (node (node (lf 13356032135) (lf 7822194189957278826520) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 135802974470214) (lf 97318524477583) (lf 97318524477583)) (node (lf 1549304248956256280) (lf 10738303008) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2089087)) (node (node (lf 1253401) (lf 9150611973642008690728) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 891787500258377736) (lf 1564823) (lf 1564823)) (node (lf 126459139874978) (lf 12617220156) (lf 126459139874978) (lf 126459139874978)) (lf 3293453)) (node (node (lf 105014166282395) (lf 8855464099248444571744) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 884748) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68727060930661) (lf 1071965570348056646) (lf 68727060930661) (lf 68727060930661)) (lf 3260747)) (node (node (lf 15503532199) (lf 806232303759261710) (lf 15503532199) (lf 15503532199)) (node (lf 117661167575174) (lf 7305703364793423233038) (lf 117661167575174) (lf 117661167575174)) (lf 1859795) (lf 3309953))) (node (node (node (lf 900812293645844612) (lf 9150593950447406153752) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622121) (lf 140746079264848) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441811996) (lf 999887084515459104) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841377)) (node (node (lf 1269787) (lf 7896161321232462676012) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 720654007852449804) (lf 12416622745) (lf 12416622745)) (node (lf 57731273252903) (lf 14898937948) (lf 57731273252903) (lf 57731273252903)) (lf 3277083)) (node (node (lf 53328528777241) (lf 1112479277041090568) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 108857825738764) (lf 17114325179) (lf 17114325179)) (node (lf 132507192058031) (lf 1044957166320730192) (lf 132507192058031) (lf 132507192058031)) (lf 3342685)) (node (node (lf 57728185999369) (lf 135800021450778) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449747535) (lf 78072573984782) (lf 7449747535) (lf 7449747535)) (lf 16980549845) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 131951865233436) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 98417028759584) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 78072574083086) (lf 7449862223) (lf 7449862223)) (lf 991351)) (node (node (lf 122891) (lf 9150341751067296202780) (lf 122891) (lf 122891)) (node (lf 11216124835161333678124) (lf 127555362160732) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 105785658228184424664186958) (lf 999887085454999584) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023743073)) (node (node (lf 86871888846994) (lf 8855446056262632734764) (lf 86871888846994) (lf 86871888846994)) (node (lf 16711622825) (lf 891790796242665484) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563297027211302) (lf 14899052638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178785)) (node (node (lf 10625756967207516209176) (lf 98415418146824) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 1153030364848504844) (lf 35738221944865) (lf 35738221944865)) (node (lf 139654084812974) (lf 1071984262045827152) (lf 139654084812974) (lf 139654084812974)) (lf 3195235))) (node (node (node (lf 872488965) (lf 13423247412) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 655411) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 696403) (lf 127553684439066) (lf 696403) (lf 696403)) (lf 9445854497302812360888)) (node (node (lf 188435) (lf 9150449837458353291292) (lf 188435) (lf 188435)) (node (lf 1532083) (lf 74774038544392) (lf 1532083) (lf 1532083)) (node (lf 6510338129) (lf 792723701618835492) (lf 6510338129) (lf 6510338129)) (lf 141304359002337)) (node (node (lf 4093911069) (lf 8855446067257749012544) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026781) (lf 84669643309068) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 1044931877553176624) (lf 66528037642343) (lf 66528037642343)) (lf 3309873)) (node (node (lf 1017911383462019235) (lf 96760446189580) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728433) (lf 127550597431308) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084186193) (lf 1153049056546488424) (lf 70926084186193) (lf 70926084186193)) (lf 3342701))) (node (node (node (lf 4764852231) (lf 136354475212896) (lf 4764852231) (lf 4764852231)) (node (lf 11812577444) (lf 135801497845808) (lf 11812577444) (lf 11812577444)) (node (lf 5839167513) (lf 1071941381092147226) (lf 5839167513) (lf 5839167513)) (lf 70926889492541)) (node (node (lf 5838725143) (lf 9298239962830412316700) (lf 5838725143) (lf 5838725143)) (node (lf 417831) (lf 9127559176) (lf 417831) (lf 417831)) (node (lf 141302345490593) (lf 1153011673151143972) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 52229017165851) (lf 1080990367828803686) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 999889283538255884) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835899561) (lf 9445624781828193304636) (lf 136904835899561) (lf 136904835899561)) (lf 3522881)) (node (node (lf 125905424130181) (lf 127555362160652) (lf 125905424130181) (lf 125905424130181)) (node (lf 1876181) (lf 8191093037137563779086) (lf 1876181) (lf 1876181)) (lf 2023669) (lf 3219847))) (node (node (node (lf 1188972292462395396) (lf 9297933715856727310360) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131403384938639) (lf 7986708560) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586587) (lf 7305757417884556427296) (lf 6107586587) (lf 6107586587)) (lf 141304358985967)) (node (node (lf 204809) (lf 7084360466799689891884) (lf 204809) (lf 204809)) (node (lf 9076653869361316282518) (lf 1044909887320621064) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 13134604255219359170596) (lf 13288308806) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260687)) (node (node (lf 122608365609119) (lf 8855473108646722584676) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 96763197653004) (lf 4362592303) (lf 4362592303)) (node (lf 13429788193594314358828) (lf 9445732873716808532038) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 98415820800014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 846754801445732366) (lf 13490512009) (lf 13490512009)) (lf 8389599349) (lf 1080950779503951883)))) (node (node (node (node (lf 548871) (lf 131952670539816) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 16577232932) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756686) (lf 8781650056275731136526) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2040055)) (node (node (lf 1206988891270258698) (lf 900814493943431196) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849705) (lf 135804585082974) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202833862815) (lf 103365099356196) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 1286173) (lf 8855473077860397006892) (lf 1286173) (lf 1286173)) (node (lf 34638710399003) (lf 1044913185854963724) (lf 34638710399003) (lf 34638710399003)) (node (lf 128108608413863) (lf 130857453863016) (lf 128108608413863) (lf 128108608413863)) (lf 3195173)) (node (node (lf 123705863938201) (lf 999897532694511624) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241696) (lf 7248412684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946281) (lf 1153052355081388112) (lf 62129856946281) (lf 62129856946281)) (lf 3408231))) (node (node (node (lf 2483134469) (lf 123158187999296) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1466460) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8191147086930162090010) (lf 1761367) (lf 1761367)) (lf 8523849851)) (node (node (lf 10403111059) (lf 8265096193911231774748) (lf 10403111059) (lf 10403111059)) (node (lf 3825639461) (lf 7305604282303086018568) (lf 3825639461) (lf 3825639461)) (node (lf 53332689952801) (lf 8191246171619522560036) (lf 53332689952801) (lf 53332689952801)) (lf 141304224686305)) (node (node (lf 51131384602653) (lf 9298239982621621616704) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 846764694902669324) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454227497) (lf 1044931877553274928) (lf 62129454227497) (lf 62129454227497)) (lf 3359031)) (node (node (lf 88255274414894044227608610) (lf 108863664209932) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695649) (lf 140746079174668) (lf 141300197695649) (lf 141300197695649)) (lf 70926084153393) (lf 3285391))) (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 108863664291910) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 738678305187987488) (lf 8120967253) (lf 8120967253)) (lf 114852675792889672658288700)) (node (node (lf 14429659287) (lf 954873083440300072) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 130851011411976) (lf 1515687) (lf 1515687)) (node (lf 17181712544) (lf 11811913776) (lf 17181712544) (lf 17181712544)) (lf 3211529)) (node (node (lf 52228882915343) (lf 8265105231896812109908) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 11811553292) (lf 139100906021021) (lf 139100906021021)) (node (lf 9150666052579048063144) (lf 108857825820742) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 130849266098188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 108861181181966) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2056439) (lf 3359103))) (node (node (node (lf 110511187370119) (lf 1117002668952191000) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071953480082833550) (lf 135805256138832) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332555767837) (lf 891800694397911072) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824415)) (node (node (lf 101715631349897) (lf 9150449846254446313516) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 1044909887320719368) (lf 8120639541) (lf 8120639541)) (node (lf 16443580645) (lf 130855172161606) (lf 16443580645) (lf 16443580645)) (lf 3195157)) (node (node (lf 122606218043535) (lf 9298276037806919712880) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1071953475719790604) (lf 4228341791) (lf 4228341791)) (node (lf 69826438324327) (lf 1071965570348187718) (lf 69826438324327) (lf 69826438324327)) (lf 3195219)) (node (node (lf 57727112241161) (lf 1153019920428040206) (lf 57727112241161) (lf 57727112241161)) (node (lf 745551) (lf 8191246159524894654478) (lf 745551) (lf 745551)) (lf 8389566517) (lf 1080987063388209163)))) (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 90165322604580) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 7305631313796454940698) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2039929)) (node (node (lf 9961593105863866925062) (lf 9150359765465805717532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1080961229026328744) (lf 738665108095467528) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139653010940062) (lf 122056797306916) (lf 139653010940062) (lf 139653010940062)) (lf 70926621089857)) (node (node (lf 51129505521691) (lf 9372080991117006307372) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001528610971) (lf 10334978060) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076870068535266394310) (lf 846773494217146416) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424553)) (node (node (lf 8265006124671624773784) (lf 1071955126732570632) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421857) (lf 127550328897548) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856913489) (lf 1153043558988234844) (lf 62129856913489) (lf 62129856913489)) (lf 3211625))) (node (node (node (lf 1351813) (lf 14362935382) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 15570722920) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976631495) (lf 891797393983979546) (lf 122609976631495) (lf 122609976631495)) (lf 17114833147)) (node (node (lf 10182981046451145162756) (lf 8855446047466539712540) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 103916265447589) (lf 6493992579054663139336) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321697) (lf 90167201890340) (lf 6510321697) (lf 6510321697)) (lf 141303419248833)) (node (node (lf 51131384569869) (lf 1117009269243183188) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 1044923081459761164) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282160193960349040680) (lf 1044931877821808688) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522875)) (node (node (lf 95119098552483) (lf 7986610188) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933327044768) (lf 87970459942926) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507192074417) (lf 3424627))) (node (node (node (lf 11208351879) (lf 7822122132363240767512) (lf 11208351879) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 108863664390214) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1549291054145634328) (lf 10738171936) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 140754468946108)) (node (node (lf 14429708439) (lf 1117002670025932840) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 792708308456046600) (lf 1466535) (lf 1466535)) (node (lf 15504023779) (lf 140749300564016) (lf 15504023779) (lf 15504023779)) (lf 3195149)) (node (node (lf 86441664369572064459407374) (lf 9298185950421209350228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103915996946589) (lf 753676) (lf 103915996946589) (lf 103915996946589)) (node (lf 9150666052578913616040) (lf 1153030364848586822) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162443)) (node (node (lf 6912548903) (lf 140746079264780) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 9530343438) (lf 127008023060679) (lf 127008023060679)) (lf 2056419) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 9150539907251877609496) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 16576774224) (lf 1450033) (lf 1450033)) (node (lf 12839366271999406669852) (lf 1044923081460154400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105473)) (node (node (lf 101165338640520) (lf 1008916279237279788) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639529) (lf 999873891315466248) (lf 8120639529) (lf 8120639529)) (node (lf 1892455) (lf 884816) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 18144022470681) (lf 98415417589768) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 1044938474622779404) (lf 17114341567) (lf 17114341567)) (node (lf 110620845065368920025317422) (lf 7248511056) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195229)) (node (node (lf 57728185999397) (lf 891811142845382682) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328519692063621130) (lf 9445624756539425865742) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114389) (lf 13423018008)))) (node (node (node (node (lf 1335431) (lf 131952938975276) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 12013928496) (lf 128104984289417) (lf 128104984289417)) (node (lf 14295916691) (lf 738675006653104154) (lf 14295916691) (lf 14295916691)) (lf 113643749955258445950943288)) (node (node (lf 11678113926) (lf 7084360458003596869660) (lf 11678113926) (lf 11678113926)) (node (lf 483379) (lf 74772159496200) (lf 483379) (lf 483379)) (node (lf 6510338141) (lf 6936768495413189017636) (lf 6510338141) (lf 6510338141)) (lf 116061638510497148122693696)) (node (node (lf 33537051025421) (lf 9298023803242437673012) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 84667764260876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 8560181059691454447664) (lf 1908841) (lf 1908841)) (lf 3506479)) (node (node (lf 1335331) (lf 98417296834572) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 1044957166320730124) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856716849) (lf 130849266565212) (lf 62129856716849) (lf 62129856716849)) (lf 3195245))) (node (node (node (lf 2617319431) (lf 16107765872) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 15973376110) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108003719927611542) (lf 84668570009626) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072701)) (node (node (lf 10182981059645553180676) (lf 9150611967044938924060) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1098979476296319140) (lf 8781388844198808289288) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8657838161) (lf 1071946878650384420) (lf 8657838161) (lf 8657838161)) (lf 9482770506746634698944)) (node (node (lf 12617752730) (lf 1117015866312949856) (lf 12617752730) (lf 12617752730)) (node (lf 68723570745373) (lf 846766893925957644) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608659625) (lf 8191246184813662093372) (lf 128108608659625) (lf 128108608659625)) (lf 3375425)) (node (node (lf 125905692565667) (lf 16576643084) (lf 125905692565667) (lf 125905692565667)) (node (lf 811075) (lf 90169483231246) (lf 811075) (lf 811075)) (lf 132507124957360) (lf 3424633))) (node (node (node (lf 1122313) (lf 7895981166252251250712) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 1071965574978715718) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376104027) (lf 130852622024736) (lf 6376104027) (lf 6376104027)) (lf 70927023726687)) (node (node (lf 204823) (lf 8855473075661373751336) (lf 204823) (lf 204823)) (node (lf 2023615) (lf 8781541966586139164680) (lf 2023615) (lf 2023615)) (node (lf 1876069) (lf 127555966140476) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 122606352326811) (lf 9298185957018279116896) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 15972810764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 1153030364848685126) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515)) (node (node (lf 11745419427) (lf 12013649934) (lf 11745419427) (lf 11745419427)) (node (lf 126457260597382) (lf 792711605111881742) (lf 126457260597382) (lf 126457260597382)) (lf 1859763) (lf 15033172035))) (node (node (node (lf 7379454317793297612932) (lf 900812294920142876) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 122052099670067) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 1044923081460252704) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 85232590831888008332066826) (lf 8265096202707324796972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 738668406630367244) (lf 16711622837) (lf 16711622837)) (node (lf 61029808365639) (lf 15570108508) (lf 61029808365639) (lf 61029808365639)) (lf 3326235)) (node (node (lf 10625612834976808796184) (lf 12013600776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 999907975236206604) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735727) (lf 122053039210576) (lf 140203907735727) (lf 140203907735727)) (lf 3162463)) (node (node (lf 89464347826477860678582308) (lf 98416626204698) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 1071934784022380558) (lf 5436465167) (lf 5436465167)) (lf 16980549813) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p23805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1854308849a8927185430884928e430b5c2ef8518831716dc2c240fb81161b5436b87c50f8e1bdc36780ff0016019a061c4c103160ffc07d80c309661c840c580591c8612fc64247218966062c1fc84bf1abd198e01380668317030c0c586628dfb31bc71e8b308cc712cc1fc83fd07fe12746ae8bed0cd2125c0b284c118d5190e0898e091c5d0c3e3d786fc8317030c24e818b092619a424a84c1061d062e26080c313d61e6c1fe83ff03160c3c2598c09081b016404e430f87fa0ffc2598c0902ca320a0c5c3ff093a19a424b830f0966103408f818a881b10345dd816d183510360b2815f17690c3e2598be702ca31a20c5c3ef07e6127433484970286381407e83fb081a0ff41ff83f10966198c1218563011e190c36e86d50f061f1439386f702020c3c33486770cc6090c2b1832903161c8462b47db8b72161a390c66902ca2f8455983b10b720f5c491466399020594603418b850e0a2412781d50b16096c1eb87210e921f6c3318925115a062c09e49eb81860ff41ff849d13d612cc5cd84c10cd22cd40b2849694ff19a424b49eb89662c2a3cdc0c3081a0ff41ff849d09661e6c6048669092e124c724861501ae10dc2608bbb13d6301460383a902ce2acc1ec85110a2a0f5c17386510d7a1afc18383091c8a16e45568a7f17c1391601a807e8ca3194432985e295673924602858b0b06093c2dc8be1047637745568a8380a60f9c1ef479b893a030c259840d1c8a19a424b849302ca130402c8e4700b2320454183d70f352a0e02c83df0b160f9c127826515662a0c6314e498b6a14342c14e479c7631fa722c05907fa030c25984c11906390e0b2809c9c0b1e743d287c50f061bdc36e8e049c832a140464e3f848a0a4a71ec64d048604dc1d7c5631b5a023a1cec39d075e0b9a6fbc2ab0552008a542cdad0ac52a0e11d8ddc94ff07ec406479b813e15f441f40c387f6030c29cc4b3098231f2061c3fb09c2390c7208e4500b238ec71e809f013a09941338e3f00b20fec25980c3150a2a045768e2b006a0f9c283c0ef00f513862598b948187009c0fd83f907f610341fe83f10966364c53f8a83047602346ee86dd0dae1e0c3e387a50e4e1e6c36785610512019c03584e106ce030c01f80eb08aa0b2429c87351bee141a722c3fb07fe12cc6014e4387f20fec2598d589c830fec1fe84b31b2938fe2598d2c9bbb009c0fd8ddc9c7b12cc6c84e3b8a1a0f941ef4e398d8615fc35e4e378f061c9a71ac76d0efa10441f784769c6712a471984a70966365a719c4a91af6127c6c144a9895212fc25a8d729c6323841ef4e2f810a00b4092808a9c5b01f403d830501e938ae0b0816305cd38a625d84189c4f00b40488dad0ac138963c187a49c4700dc1e54e21860a03e270fc0d3087919d630886749c3b0a9417e82bc9c370194370c6e10f8a1b3270cc03b1c2f023470ac6d70f8e1b3c03247618ec20fda709c08d0da31044316c6df0e7a1db2314c60f0c51152e307854a8a931eec36843038c1e0c0c2a4862c8f9f183c31647bd8f7a1f3a708c6e31c1f1f1c3cf4e0d8e7e1f443e7472b8e560e32705c465029e03fa1dbc2dd076d382636a87c50dee381e05480fe9c0b022c00180fe9c0703fc43dcdaf0da9152e2a5887a8dcb1d3c3dd86e49c031dfc3e287628e5b1f0439646278c1e151c313459d8b6616a42ce8d8a9bff0e042c24dbf83fe0b246df87149bcb054c1648de50e0537f609a8b209bf7184c29e87408f7b1f443de47bf96562d5c08b8b168f671d0c3e087be85830a94160474783021b5c3e387088baf175c32a46c98d921d1a3c9c7b30f251ed630785f905fe189a365c6cb0f6a17123a0c4d70a351cae3a087cd0e551cbe365872f059137e63a187178f821c5a6fbc6c90f290afe15282be8c6733541208b4e8623090c66442718c660a7c188426f84de0b6c138444f90ca113c42e46f38346079a32dc7af0de50aee15282ba8caf196c2e486569beb1854067841d087937ce30785f510ed37c62eb84f486330a9c18c496f8c1e25ba6f7c36718170e4c1648dbf0e7d21e6307887892e3184c0f084db0a310ee62e485d9085903ee1dc8c0b09663002079c0fb05a203ca1dcc4bf096a2fe21dac3b9059a0ed24b7c3070bee18aa496c92d12de19fc4b84ded875a0e6c17346c78d8e1e6a6f5c3030c5937a61648de78e3637963e0873090fb183c43dc3070c591e5e3cf87c70f2d1f5e3eb871d8f661c72116c1dd0a39089e11382cf045921de183862a90eb21d443b887b088621f26f1c3090c5921e6184862a90eb21cc43c844510e921ce224844f10e537862fa86249bbf00bc1198ddd811a376e1428dd98dae1f1c3924dd7813a027c03e807b01ae0dfc18288e09bab1b6c6e9c7af0ef5374601581f900cd1c4e3c187129b9f094c6e4496d805e25b4046c085011937360f88dcb8082019a6e4c087012d371e10f807c9b8b01f403d8dc3860a08923a5c7c50e9537062ca85609b7f1f443974dbd842601f26ddc0e3030136e602380969b6f086403e4db58daa36ce3e286e09b6303b41734daf8f8a1bda6d6c7a50f061b724b6c1b10db21c463dd871091c3184c0ee82e6838f0d3c0a041bb8376071c01145218a4225b429788e08a43148429288e29b57077428c421d819e10f2106c21d041a0b9a6d4c4d10a0507060db81c10045) (q (ReplayFast.packedGroup 6 0x20a5dcc64d08f12ace020866294ff03a425b818694fb01041f941d3849207360e9801b039929ee02b8267013d29d60b482e694e7350c20084031b0129c611082e6822b29c4095811494e32ccc08f8c188e6b0b243a4873493d71afc63686c08df31f1c37c4925806608640e9472982da1ca2488c23b16a11e9636786d78f8e1b5a3cfc0410f2300a41f9473984763382323c0270c8d1ca60838727803a0272392c64d0ac51c1601381fb011a376414440fb804e03ea37bc42b016d0dee1248910863b0a9c1bd831c87e703a4032434587e20fbc32686f6830712f423c40ad83060fe466d8183015a0d12080c7c10f2102b6056818308020fe4080816519e504060c183f902020e26098813517110db639e8728820338140c183f907e60fc41c4818307f21e9420081011ae62e2c6bf864d1c9504060c180ad02020fe438287a504ee0fcc1b68a7314ee35dc5c7808f0dba1e0c393873b050e0a2412781e903e2028c65b8017003e015c02a8e470c9236341ce892486db060c08083f90f4a09dc1f8872507f20db2392ce4b0ac61e7c3d187c70f5e1c9439c82870512093c0f481f101462acc5a141019c0a060c1fc83f307e204041c4ca9f15c638f4574410183060fe420083f307e204040c180ad0e0a0fe43d28389070a249467b80ad03060fe47258e07172524961fc83f30c7e27ac3268b8f1b1a009c2638669011e1afc36b85b50f8e24946c249eb87f20fcc5c48d7b004e131c334808f0d7e1b5c2da87c71aea249636786468f4b08e467b478581ba02da382c3f107f2100c6c58b9107e638f46bc46fd883a178a37bc9250ac5191e0fd8dca815b060c1fc80ad19b50ed627881d086db193467842eb803e073a056c18308020fe41f983f1015a04066b98b8b1c7a35fa056c183080a0fe41f983f1015a2c245fc8e3d17f902b60c183f9080a0db41c3840305d6060c1fc840506da100c1f88239015a050c0b681010c9a158c3ce87a50f8a1e0c37b86dd13d504065338a631712040461f40ad83060fe41b682390dfa0e1c13b8249015a1c141da865711e2191c3268d7a8e0b050444686b711290ebe3c28704815b0fe4201836d075e29fc05646fd825604bc5c443af87e60fc46bc8e3d17210db61f983f118f231cc71e8b32822b045458f434587f210145e842eb94e229d45c782370dfa1b743c18727050e093c050814302da040462240ad870e100c20283f907e208e41d7814302da29ec32385630f3a1e7c3d187a50f8a1f1c3d787830dee1c9439c86dd0dfa0a2414389b7163e04540ea8403080a0fcc1f78341068a0a7c175836d01fe02b46f34a7b972629f453d810118910ebe11c838704ee100c1fc83f10142125c12783af0c8e158c3cf87c717710ebe1da83af1b1d040608a838707e60fbc11b86fd0dba1b5436b87830f8a1f1c39386f70e120a1c14480ff020205fc0ea836d015a0bd46f3c2c91bce096a4f5c6fd163e04544f54e6f885611da736c0e900d539ae3bb87649cd31e7c3e387649ccf10bc22b418399b2060c673864d19d91bbe3e386ee9ccb03740cd4e638db61c2c0c34e6181ca02da378c7bb0de1397e0ed826c9cbb07ec72dc0e700d700a4035431b854e0c6a72bc6f70f8a1c1a386c73d0e19381e0b28e589acb0e7417386230d85351e00b801f0492073a6a1c8ed1aaa101c6a848ed87fa0fec6b243af8afe0924476418399b239440c183ae9a7f19c424b4c838cd2161a636c5f30cb10ebe5bd8131075d31ae31c831a98cf128c23c477b8f5e1dec5fbc42b08f50ebe1f983f11aa60ebc5bd4bf58f5e1ce256ec73d0dbd060e0c183ff179d1bf61f98c8283071bf41fd818302ca33a20c1c6fd0286394c1fd81831a7e350c633816d18660fc42b1879d0f8a1bdc08889eb87e60fbc70341839ca60fec0c18c6d13d60e1c3cf87c70e4a0a1c1278add15b62b86026809e95bb060c1fd8c6d13d60e1c3cf87c70e121bf40a18adc955f199c2c3470b8f5e1c2a0c1cae11ca61bf40a1816d18a60e1c557811503052abe1f88c3d155e158c026879f013e1f1c1278bb98e4a0a1a0c1c3f117720e1c0c147778f8e1dda570c6fd1ca60fc45708bb98ac633b2570c1430f3e1f1c3848c53070e2b7609380e302fd2ace00b801f1c8d060e3cf87c70e1213040c146fd87fe0ff472983fb07e22b7437e8bf517e62fbc5fb8be50cd2158c5f687a30f5e1dec5598ae117712b7e0f4807895670fbc63546fd87fa394c56e83fb07e21bf469f8d471a862acc2b187a31a7a1ebc3bd8adf18ce2b86263849695bf0fbc25d812908f11bf61fe8e5315ba0fec37e8e051cae2b6c56f8ae11cb3131c53f4e579ca6395a21fc615087d395e6768e4b16a51bf672986fc9cab130420c4c6b89763932492c7a31ba611e237ec6fd070e24943e38725050e093c05046fd87e60fc437e8c6a9ca73364728c23919d9393e25c84189c9b04bc23c4add87e22b742b1879f0f8e1d947044e4b804e22b256ec3ff17e6350c1c48d4304ee2e0c49287c70e4a0a1c144824f03d2028c00b801f009a2b7401381f1011a32c436e87830e76391c09b8d5a9c8f0d1415682490395382625f8418924b2494702c04d0139320e095808e98df1b7c39e876d08312ace6a386691a8927ae1f88d631a7e08e42b149258dae1e7c1f8856315ba2e0c491c027011922b61f88e408f37) (ReplayFast.packedGroup 6 0xbbc30f4f4385c209b27a0c0b7001601920a3c0a9028d18ee31d837d0ce53cfe20e842c8dcf053425286e69e7b10bc334849a9e77110c1e84f3983c2136c0d347c587ba1f141ef4f378866240a79ac0d7088137062ac8dc094e3083c5384f338bf613d2733ce6707c53cc620387308f6302743d8809e9e5f108c2f14f2d8dea1df2795c26704d20b9a741c04d1d051ec61bf87b09e5300cc0268dbc9e4f108421f4f2582860272768c4a51da13c8e00580b69e43093c04f4f078dae00b40454edf8286103239bc0271e0e29f22e2c7370b89051e0a3846501fd0fce0928edf07e53c7e02a805705cd3a2e2018e8a94eb05ac53a4f1d98d6043272bc463028a03fc72b81809d8b118c0a28ec501fd3c6e05280b69e33007c0e847158e5e1c541014f178cd2133a78ac0a51cc310ac7304f13829a12ac373cf0b03021c2c3734f11806601ea787c05d05cd3c2e2048f0a9e1b02a405b4f0b829a02523fbc0f30fed3c260238405028a044c6dac0951b6a022a6e5c1f91b953c1e3678f058dae38ba32dc65b0db51bee37886fa9e0708cc0464eeb8bf23baa780c14f0f753bfe2198ef8863b18e418e4efd82ca381277dca7b1c563812487c4fb121d3be620184fb079d3bde36b808c9deb0f4c12784f70b093bce3a787789de310cc1e84eef8c361a72776c4091be53b6e2048eda8a17069428584dc9dd70bfc3144ee98042073a76ec23303e23b7455946e587a61b9435a4ee792461e943314ee582b6028a771ce0304ca29ec0b181611c5608341d582988ebf0de43af4ec382323b0a770c0411c2b009c09980e71c2a022a76fc7a501153b763d289229db7053c04a4ecb806a3b2a76cc7cd00f101a60f880e700d13b5e26b85188f271e4c1644227844e202a76ac09d00aa0b9a769c6d90a92396a755c41d08790fde2058eaa861f0c3c1fb4e1d8c063872768c45f08ed36c60778db09d73117c75c4ecf95ba022a766c4890f021d423ecc3af0fb21982765c3e700a601ea764c0a9023a03fa06ac0d101aa008a763cdb301293b1618786e701293b0e05480fe9d83383c75fc6450b52159a75ec50d07b53aee06e86f69d73127c23b4eb780a6008a75ac0b300453ace32285a90ac53ac66fa83dc9ccb0e147324eaf8ee61de2756cde700f13aae01d8dce8a1306942844ea99c760f9400b83ca9d4f087c14c43d5885e0f52752c1a300453a8e1d885b905313a862b18e9f87ea11e2276c4ed09e6178a364c6c90b893a761f583ca9d3719a435f4e9981da1f3274bc4ef0aed3a5601a805307ce01f2009cdaf08c6004c07f4e938266023a748c6c50fa9040e6d784630206004e00987309d1f10ac23e4e8d88c602a40814e8b89f60f4a744c3d30aee3a1e27787529d0700cc7414e8580760192741c21300f139c61cc8e709d03009c0454e7f84ca027a73ec4330f9539ee23287ba9c4f00ec04a4e1f8476248a705c23b1b711426275850909b9380e13280a09be700ec6e44dd780b2028a6dfc6d71b7300b40464da9811a00046e44c6b8c760df418d4a7384a61ad23d4c14f0f5223b6005809490e7156412985788fbb14341ef47d180b238ea3e6c20b04360b9a3e5c04707a11f1e0138dbe8f8b01346eb46438112190a3e0c0851c4d1eee0168e028f730fe463647b787f2104a3d7c23912211ea60448e0a8f331154439478d8c1636a2282c60b0a09140630585008a07182c281461f8c0e187a330c6090cc11996304866487ab0eec1ea41038112040a1e7c3bb079d0f4e1dd83d281ff022407f4099810e026215ac29d05690256043809487a30eec1e8408b810a022a047c085011d024604280908ebf0a9c635474994e60fe447647378e921cda38cc7490e311cf63e0875e8d8b1f0436246ff8e7a1bfa37ac73d0de91bae39e86ea8ebb1f1c3ae441b8f8e106a3abc7c70ead1c3e3e3870e8f131f343e547878f9a1e32380c7d10e011e0e3c187dc8e771e0c39d475b8f5e1d6a3bfc7bb0f311dce3dd87728e9f1eec3a747318f8a1cc200ac7c500291dc63e287a88edf1f143bf45c58f7217123afc7b70b8913563c484d48ebb1e1c26a441b8ede106a3adc77108350fde3ae83f68eb31d6c1fb47578eb20fda399c75f07ed1cc63ab83f685931ccc16446c58e620b2200ac6c500291ad620280871b710c0e35a83029bd7108470f4627860e189a3a0c6130e81378e3078de29bc3183c6f04dab8c1e37aa43bc60f10ed08b6309822c863f0a9c18f46738c2219ca315c60f0c551896307862481670aac05942bd854a0af228dc6130a35145e30985168e43184c6d545198c26146228ec6130a39069e15481a6843b185410e443b8c2a10ea21ec6150879110630a84408bab175439045478a8e37ca3c0c7af0f01380e04281190152380c0484e7981de086c03c4e7788660fdc1e887590f8e1d3273ac25d0de51ec612e82e689df1e0c3d844e989d213bc2f14e73849e15da738c3ab1bcd025e023808707761b3c371874d00ca019c04a809707a203141b881d51b7d392e04386cf0dc6019404a80dd028606526f3c04f1bcd391e1cc8263053131b60428c6c9bcf01441734dd98ab215e26dfc66300ca0bd46df4d4389f614d2624c029189131b60138c6c991f039c3b680650da71cf43694c6d81161b7e36f873d0eda104a624c0e700c930661208c8e8107087c040c081002e))) (q (ReplayFast.packedGroup 6 0x164011507982620242391c723050941de25d8414a0eb04a46dd505d808241743db42bb85fa0aea833c4c120cd41ce0728180a0e30994570506f808e3a2a836c4c1081d41ae21584569cd739ac23c506984ca3eda833cf0508313e1e3b987668293010c0a4809485d73e1c0324017802e0baa832c01f12e20f7a6e5c02b1b95418e02983dea0c3135c28b505f87fe00ec209905d9dee019a82dc4131dee198a559c7b71dee2aca82ccddb011d05660578159020d415e02c87dca0ab08240d181caa0a7048407f505188f2413e6ea808ea09b3f0c7de44178942105a061c41301861062825c035079541260eb850589a214121aac3550cad062e132818aa08f016428883dea08b0ff42c98414a08716c420c47cb880a1f2a820c4c101d2406281fc3fd08253d2e3ea86609deb011c6d9874b1dea3722766ce7d008e3d2c3aa43d1808210cc76683d0a07b118c08b80fe9fb312fc2084f4988be1dbc6d984a51e16053401c8f488f971d2c6d980470f9602542178fd8a07701041e950398476023281bc15b081940d60678e2c9d9f11e4767877ca06702c4211503182ca10321cfc39f04220a6a817c40d091a20e2816c5b11bb93c3e013901880b7016c787502b805a022c31687b6a05305b408650278b5a1062812c03b07e51ea6158823111111cbe08f87a8807f00fc397502388060f42810c90908a623fa80fc6d10115407601d8c48a03701641ee501980760ffc7c6cf8d00c9405e00b8f18a02b0994051814309820602809c3fd0b3e104a808c03b1c2f009c70b500f87a63dbc209500d87f2402e2608410a01300840e85007895e1042802cf1900f1400e2179001880a1f2a7fec3ff0821252611e80908bfb17f432a460787be10fa17cc60705f20304362491d866e0cec197891c9117222c196888906462232196c88b064e0cb447348d784863ff2469c94911ae149c4694fff9a1a090c66f48eb87f6129c20848e5887a0f8a445c88b11ca0ccc4754d17846e0c4466a49399ffe345c49c4fff9ffe0c445a74fff92762db27f4cfe916c53ff611e8c9a8e8b1c743a240c9819a03240114ffb87fe37227f8c3ff1c3700ec70d8dc89bf307cc46d4d17847624ea3d4cdaf1b6610243d44ca9808e3eba64fc0d300452de60e885cb057924fe1218241193d24ee49d8d17047a329a49dc237046632a249ccff116f208c45a547d381a2008a3c4c64f0f121f4a437c36704fa07546fc486b90d624e4436844910dd24e6226844b127d21ae49c886b08aa24ea6f7c27d03aa37ba7fcc3ff01313fde1ff8bf29feb129c20bc3fb082d3fce1ff84129fe308ec11a8239167d0bbe2f582ee929314cc29489489fdf0ffc5ee4fed8c2618442c14feb8056256e01d806692ab047c047495180b60f7a4a2c03b1f5d21d66d986b48f3321d43cc89450896111c4aa494592a211444ad479988a61e64226894e9287379c03f48d191a225144a185311295251629785331289234646a88d70a5a23427f4c43316d13f9e2d887b69fcb1b540464fe388563f5a7f0c55907fa1cc27efc5ab08293b1e01d8ec70da91f6e33487da9fbb1d947b94f759eea10527edc23b0b2a158a7ecc14309293f5e0998fbd1baa11da7eac45f07f61d5a7e9c04707a53f463e389229f9f0dfc1364fcd896610427e5c1130476023a7e0c6d71b663f040454a85950a02427e4c15f09293f1e01a83e70f893b262318ec89f8b10ac75c46ff8dfe1df27e1c62d08291f1e013803b1be60254331806506e2030413c81d50f8d3f0600080949f7f1d9436b8fbd805a04cc0454fbb80820f426fcc2f11bf114660f1851883bf008c6fb81df05cd37e610183939bf20e4a7dcc26902c602826d6c3e900a61f724b7c54712de0f2a43bc6c10d7e17cc43b46a7805e13946d646378c6e1a9c32a4fb780b2027a7dac67f06d60e3a7d9c5c90b9a122c21e82dd0ce93ec62d587b69f5f0ffc2098f771b91319e22f8c669f5b00bc120808c9f570ff42cb84129ee30eec7b84fa98cd216227d3c0411f4b3a2c2cb8fa39ede1eda7b4c12d1ed23dca7d0c4b90b36103a771c5b71dc53e7e30f87b307193c1678287649f3b3e5c7cdc62d1ee53e6656e8e349f2f009c7cac12d01153e060138f809f2700a47c8c3f91f1f130453e8f8d9dee10427c5c54918913e260208c489f0f3b1c3664f858c1e153a7c1c02d023202a404586d50db21d2c37883d11e76112c05b4f81811a3dee36b8f7b1eff1d942084f7b80821b5436c874b0a923dea647c029191d3df607380b69ef7019422583d09ef30ec414d4f778dd61db27bac7310ec53dce25d84109ed7168c7b54f719d1615643ac4f6b8056372c3db8ef78da61db224cc66909311ee61fc8f6b0f710fce01383f28d9f0fe40138f671dee1b3a7b7c74f0ecd3da6316808a8d9f0104367874d1ed13db6735847c9ed7010404586d50db21d2c2a48f6987a614a45594dad8ac236b40464f67804e3d963db8f638c5a02327b0c4630ead3d7e0b28e029ebb380c1328e2b075608441494f5b882636fe6df87648e4736cc3914f5985fa03d27abcdb31e993a5e00e807e8e673a5c3994f55886612227a9c1e9052d3d463d8816f82de02727a7c1df034d3d36023840501291d663a787589e971bac7854f49891210bc1ee4f4784a602623e2c0530f89373e2058dce9e8b191425e847c85df) (q (ReplayFast.packedGroup 6 0x25442c18dff087a176433a51278c8a449a4c9cdd308f517ee2fd86549323264c4c882e6a30f168c7f945918ab216442af51858ab2163c2af51838262338a175c03b05d546063088588a2ff117c23a510da21a42b28bec3f508e945ee2d39174979b090c5e651278b22449a14bc297074a092a8b4c3a522d145e60298dbca2ef37dc6d8517587fe3d8a8b9c63f22cf197435f47dd8b7614343ee895122ce08328b8c5590b26158a8b7c5590b2615828b6c24f05291f762dd87dca2d736c47565169848a0a6a798cf3117f51f7628687dd0aaa254402e862305ce459e131866b0b11065e0a18196a2cb0b3c07b4183825a19140c146098c12182c2b951638b4e3822872c59321c9058e02690ed00663bf487f910502c545860898180a2bf01346db515d809a43b477d515b875204e40cb5159826619145425157987e39ec6b950f5880243d28aac5950b4a361a8a9c1a500454546124914f856e0b9a45ec5311179376e6ed9038a2870ff48a1514d846632c28a5c247103136de0198db6a29308cc64d4fcf80b20f7c7db81e31f9d451e073811d016d45160b280a2a28715642bb51418ec6105a89fc43f093544f67b78ef0a27739a42075139847219342b351378eca42c2040ca711b62020289ac4fb0a6d077e3b38ff482c73edc20681631c56077c0f18deb07c543b601980ef21d944ce7348566a26315642018730a25f15642018756a20f0e1c0729106a25b002479844dd834a1372895c5b5099d447e044911ea25312cc20c51278ab2158a892c5b51f513a860978ea0a177117c85d51238cba162a890c35703a1447e2318fe09e870b747a1511d854a0aa40e8511b897634b288cc003207942d62cb90b4a22f0b8416780f4a22b085c10482e69a73168c2c98d389b4b167c2d88da484db0de4136417182e209a46eb511384721c92393c16d0e4e043208bc463022d11de1278fb6822f045c23b511184d205c4051510f8112118c83b910d9fc21d8a885c65d092d4426057810ca20f049c0c3430f811211941878146a1eb022487a4fcf881a3f3c7db5105809a00cc6fb4c1b823204940998c1a9dd300647745103825604dc639416f80aa05ba1b1c3a506c5440602c840d02c21ec287fc6130c2a01641f150fd82b60422634c133026231a287dc26102c6026a87cc3a50762338a7b1cf630825322625084b919111f4e0998c7e8f8b184c1f140759f6e09842069071009a087c10d87c500ea0f7c1ee85d501ae23823e2c21b043e3edc130825d081a41c40268df70f8a42941f1861312e21f4a768c12d1da143de1fe8597081d43d62328730a1e7010474550e184224382878c46308be31027a8c04d1ea1042e15582a70215365e25784c51b2d43be0b6809ca1db085c03c50eb8eca105a874c61b08b90af62ff82bca1cf3f0c04550e5811a0ff436f50e382ca0282870c2b70399437e7828faa9dab38ac76a50dd80723c82852c61501ae0b9a7c2c6131f091f4e02687cd00ea1f4a766c403214937be1788dee9d8b045c7624e57822e395a081c0890205004e04480129b530ffc6d442bf82420afa1e8c40107a124762028ecc865b24741964f0188ca3c023dcc0270f711a9e12086a69f430ff47d048738b2a21ca71ec0851c7941fe2d8907e8cdb131c3364e7d880a39f24aac24312a9345e1908d16927f08ec49f431184760c4260cc243183113561df84d48ebb0efc3ae441b877a106a3adc3bd0eb541560199054a12b0dac84a4fd3880a3f4a824c5252091436e0af8e589d1b04747464deb8c2a37aa313c5f50c4d43661d2829aa1af1d9486ac4c11ff9434e2ca8576a1a3086404050cf88be1222866c143021937fe6ff858289af135c29f8720a19712e420a50c989e2388a863c5a3082543161fc903aa18704e4189815d02093a66861807b1d3201f2861c051009e36c43e68080a183057c09c8106a17f117c7eb50bd80161c2437780b6a17712ac2198401091136f60198dbc8c530c243144dc7806a0fac6e350b98eca42de1ff8fcca16b13ec42550b3898241ca7eec3ff1fb9392e01d8e4aa1630fec2508410a00f0fec80347c9885e116a327c6cb0f92193a0a3c111028d3d0671a86d30dea3d02786c1111e1942be3bb8e0f08ee0fd42b050ad87fa164c2094f8187f23e027a9c24f1ea5191e01386470f4a40e2855c3bb08be100439850a980823bc27c5cf8b0db13e6677b8e5a9e9312cc7de813308563e62204c4091e91429e1ff8f72a14b021c0238f709e63117c79850a38ab2163c2b050a18b461eda752c05d1d493bc62008ef0a13f046408e8b98a13b0bdc30f509b8c362e9a84cc241192517ce2f98624a12b19fc3178660a0a70de418f4ec7877217f243dc3ff1d8e3a02300c6510d7917e620a87650ec61b5c6d98da8857f118c829887b011d071617d8601038a0afa1c9c35704910bfe2fc82fe81ff425407f40458086011436241ff85e20e4c0ff42ff85fe18aa77ac4051de9425e362871b04b142561f78094a127167c20c50918bee21e2139c1e304e519b63368167092d423e6f1887d0101423618282e6a1171f2c3b14f5588be3d52844c12d011d421e01982b7042e072a842c28505e20a1a841c237026e023a840c4b308293c0e0178f02a0ff0ffc01d81fb20b541f604686d70eca404a01fc6d90a92397201ec03d007d03ee04280faa0f7) (ReplayFast.packedGroup 6 0x3d4741409b8136051e03a8e8301da058c02690ed21f6084c0198f2920e2371c0398e7504ba068c83085171c7e2de204dc19f1656026c0cf8b5c813701d4794819f07ce2d4c03a8f2907ce01346e381ad042600cc0d88147013606b40d884fb0b260ff48a184ef0415051e27d804d013e164c0a341b1809a371c0cf8b5a835b2d540cfc0751e520f9c0d6819f18a506b60d68c5d033f47440cf41ad8362067c2c98559009a371c0d683fd00ea3a0c06e804d18b2316c87784fb005a2b8460a824f015204642bb87ab0f5a13bc377874f0ed602dc1e7844321ed06b623f81ad18b506c68cb819f80ea3ca41f38ce518aa33dc0d891e109f601344258dc708060eec145858f0ab2021403a804d20e208bc1218cf31456289c66d90ef1ea24384843839f15c2308c26f819f0b7a093c33b85770e661eac3d6846308ce11a4707875d0efe157c8c685348517163c2ac84fb08060a2c570856b0db906c68f087b123c213ec2018eff0ea613bc507822f00ea084c019804d19ee15642c785770137093c0d8809a941f478477f874d0dae0a2e016919e80eb01d41459071148118b6309861514a629bc3168a6c851700d402680750ba6174417182e516920a2c50789c521de069c75a4a0fa1fe26c40268dc70e222722145c07521fe289403a8a0f1692313403a85970516090451e4c4d809a371c51c8074969328b403ac04d10962d2403a90711f8e33ba60bcfc71aa92d265a4807520e22d7a5a4cb4920e201d464e90711dfa01d4684807520e2305c1208d12982f41c44a48d02969301d48388c5f16522cc671786d70eca4032594d07119f125260998e93121746cc36d4075809a01d4425c0351bed210e01789488f631c4462a462d89f610cc421456b89de39ca146c1431cf501d60268075006a0a3404e451d879e15ac7fa428d809a43ec0b08ed901de1ec210dc04d238d06b662a871118b1051e117907104ba14740d6407580ea2d7410d8147051a437c7e38c52861f18b47d5428d9f8e33920a3c21b00ea051c2cb91a318b9051e8e081468437475c10d8fc719d5086e8eb840319ea402c62d4147828e0a348eb804d013e3f1c838825d0a3a2d6c5a985970435051e146814707fa475c18785971eb50c3e8058c50828f0a348eb81471f8e33ac2cb91dc828f475c1468147061d1c462cb853783be3bfa187cc5b005e0ff4147d1af01190a3603a8cf6843713ec0d6c84b051a20720a3c597051501d68eb804d0ab23f1c03a814704360ff42c9828f16822ca45a484fb098243dc3b584ef03590a3e2c98fc72386468c626421ba1322d0a0a3c22f1f8e01341208b5b0b1e13945aa814701362d4c1fe84fb165600d40d881e90a6e1b1c105c76b20d906c603c91bb0525051e2c78241049e082c5a940759f8e475c0268075028e06c410d8b3a83bf1d3c0ef428b87fa3d8c00087b71ede3a2a10dc3fd0b1e3d6a105c4fb231506c65a18c4f195600b409280910dba13bc2c78559080613ec0d6cf210aed051e5a48cb5005a439203ac55923ae013483891df03d2086c1058075045a3d44187858f09ca06b42b0879d0f421e9c6d7874b0e221dfc56e828b013629d40d89135163a2dfc0a38b30836300bc04881b1182e0034745428b85160a3c4858b531c5e314a0d6c1ad061f41c48eb91df00ea086c7a887490416156402691e10b26476c5c083bb061e29d48f1809aa3b7164c8ed51e385160a3c40f51e1a3ae33d28efc035009a01f41f391df013e13942c7824f035a45bc3ce8e250ee21dac8a190f709f6130462941ad89ca163c2ac8b55005e15843d38add035a02428efccf516b6164c8eec3fd23b700bc7b147c189ca1f0205ac031024e0ac405a51d9819e11028ebc04d1b8d475636b876520d9474e15881b2a3a30ff480551af8dae46ba805cf052015473e734916ea39b14dc8e5c77f0ecd0c3e5cf8b37061e2c928d9cdd31f8946464d289a305cd243e01981ca921b1314207490b8b2e243a466c90b119a14ac4864c35823230d26a4c1331a9145de8d98c9891cb056c8c845d58bc21754472407380e645da8e4c5972055471e0ad809ca38b0434083813906351f0612085590b1e1f028e1cced048232428e0d09919ed365e25d8d96897b12f46b94c17824a046460b51bf866a22628decfc30119235e60c88d6a377032c18080f491a7234c4a589470a5623528dcc2111dd143a625f90e891af235c67051b7896a43a281ec0a521810846108820705cd23b60a288ed207946d61a5810ca36708f466f41ad824a3152030c1ad0016018405a4d49826235227bdc3f91ef546c61fe8c0e832f0ffc7fe8197012946be3b2900a9ea70ffc7a951ad8c9211f2175c145207905f61f483dc82f305e40be82eaa3573fcc2c68f52832f12740cb4f5392b63d4c6f951a9861203d28d3c4432001468612f91a0a1af1b5c86b51a58c26183c2aa429b874e0a6a8d1c1252055072e15282a90395468613182e6a33f04940484ded9bda0a620bdc08d0dae1d9436a8db307fe3864713817b1ff946763a586d4a33716ec8ccc3a70529465e78290ac82ef0ffc3b287630ece1b5c6d985491d02389c0bb8e84a32b0ec42dd8ea6852f0a5c753519382b604328c8c1390325463e09f819c823f04dc08f8c3ea31b179c32750e1848a43828c5d14309de1dac8564e3f874a38fa8c4c50d1d7a)))) (q (q (ReplayFast.packedGroup 6 0x270c2c685a70b26277c51b8a3b048200bc04686d70eca3ff408284b31515041651d8241005e023436a8db307fe06a401289c7049e272c08283a504960fca082ca3b005e090404686d70eca3ff41ff86d51b66271c12780250352272c70c803b012a050c36c854912b607a406e8197052a092c082835b13a212cc54649d19ffa127435f8669096627fc7808a8093970094521919512fd271e35a8df3144636b44bf49c394760904017917513bd26f651d89bb8b4600bc12086a707e23d8a4cec05907bd26561ff8df285530ff452f422385520aac83d410b8052039c7f84105854e0aac0824061801a0182082c139020903c625090be804b0b5c16582d9004a09dc085899d1416197c4ca89bb1bee00dc50e822301e126ee4ce810b0cbe2654505886d00b21dfc52d499d804a21b411d8dbf004a030e2d580c290f7091c405410b85ae0b5416582d92322009443d89dd13da08ec4ce87650dae023c7e5810f0216276a4cec02510f627b42d58e5513b925de3db89e290f7009451d85ab07fe28148ea8025140a28ec11d808d1f96000443d89f280e31d943b186d71b6636a2036c07100da008a4a7c433129d1fce0268df681e303c43f9490f8b5641723f9c1f101d21fca3e4c0290e0f16c40fd905c835b0fd423d4025943e06b450289df07fe1c1c0128145022643543b28fc10ec500963838025008e1f24487817b10f625e2487c7c90e0e435c4bb808f021e042a43dc3ff054e0aac085810f011e1b546d990cd01291f26383822f0f9228ec117824112fe08a450647c987fe009c0bb83f3082205e474040258e0e00943e4879112f11f2601287070f92042a0bdc02702f51f26087897f054e0aac866887a804b1c1c48786d512ee042c087808b011e0094017822f0f9208a450a497794023eb44f88229048a08bc4fa812b011d243e6d983ff054e0aac4bb80950286243c029884a92ef00e4425490f821a27da476c03123a51c1e47683ff133a243c085810f0e0e36cc04a8e270072212c4bb47078e0e42ca476c3ff137a23b43b190a6933f435c04748ed9b6636bc476490f82860a9c155810d133921b616a82cb05b20b5c8c847f7a1ae38ba3f1cf570da91e460139040876b0aa415283b487e7009c1ff86d50db21b5c6d985490eca46aa114c213121d06b65028a1f00ea1f8c4bf82a905560fcc02c8023006e06b41148f49133d08a60d684bb00ea0b6416582a905560fcc02c802301e21784074822907ca406c817843c845308a47a489c6845300dc16b82cb0a3e08a443641ad85520aac1f98059004603a403a82d9059603c401b82d70f2208a43fb886d133e06b450e486d83f21fca3fbca870f232a041f983e52036130481743f38fee1e444d78e2f024a038c1f986db00721c2c436901514bd21b601e8a5a8f231fdc2b580410efe270c4e8879104ca1b342a4874b0ece272c86287b70b4e13dc2c68fa913a91dfe1fc877e8fef01d44bb8b3113051f8e3f190b10eca1ddc0948fc48fcb00b480f47e3943e01d44c584af08fe0b2c16c80e301e2132c3fc47c985520aac75b465f809a212a1cfc24314710026004800f1fc1051e26f8425079504460978146807b00f41cf856b232e2d4a01ec075007a0e7c8cb8a98807b0e7c8cb803d09821fdc0948111081a05b4590403d873e465c07180590b260ff42ac807504ee197c07984c1208a1dac3b187670eda13bc2a487730e1a18243fb812909962e5c5ca89bb0fca1f8c3168e5b03fa3f8401e84f70a561f241f147f7a08a1db438680e30fed197e1cf80e300ea0f9426080f3099621b21cfc39f0ad615a403a865f153e2b64573802d024a016471787c10db22ae43788773006e0394571842b096e02dc052802312e2399a32fc56b19ca2d5407181250cbe103403a80f302da294e09d87f08cbf038c03a80f309961fe425584b71ae50e7e1cf865f0ad633923fbcedf0301197e1f280e300ea1fda0c2cd7b094a360a01ec4af01c6164c1fe8559228615cc1b984850cbe00f40c081850e7e049c1c64a41805e3d9251ecdd508f928e601390e4946b0004048422d845a41844b881ce941f090487247b19faa43aa3d5c075158d15ae2b587ab16a91eb60b680a28f5715ac03a8ac50e6e15ac62a47338082039c70b45ff82da12522b5c56b0a6a1ccc2b580410f2215243b385fe8e6715ac03a8a95008218b459c456b8ad61cca3bfc0271f1d1d7624e8f7e8eb33e8473491268e9f2cac399cf4918ad1c46020862c83bf077c854462d98923bdc85645ffa15a100c7b98b988ad7100c805453580ea2a6228bc02f0806164c1208f6289ab0c34086444382da041a1cfc075158906860d084d48583010415dc4031ee10a2e1dd845f04bb1d64854420b8c8a16420d8c855057622220cfc13508f9058e09a81478c9a11f204dc5ff058101d6838809b1482026c03a8f2920e2058c0a383e71add051e0cf8163028e026c03a8f29009a41c46e383e71ad631c45c281ad8b46419a0cfc16301360134838884b182d058e0a3809b20e2058c5d6819f028e058c04d90711662322a0cfc14702c6026c8388d8a82c7026c8388b5f009a371c0b183f9013641c462f8d0f1e0a431a0b1cb290137026c87f8a25033e058c77e809b035a1c4451a41ad809a371c51c809a833f058c77e809b21fe01346e3862c82c7026c16982e500ea) (q (ReplayFast.packedGroup 6 0x177c2ed82d705aa16e41328f5f1f6e19d428d858a925f11dc6ee487b8fe60b2c13b82d70cbe08ac497803710f524be32f8a3b0fe6088c4bf8a371346191c511487b90f636a416b82d505960b644c881f312f51fce2c685b70fe616d4497495f81ce14c24a9c2a70556118c81489f8925f28ec4978a29134625fc49186d70eca31c41ff916313dd24be51d87d1125e26d45278733130d24be16b82d505960b648c8892f12a6260c4abc02d1ec9254e49186d70eca3ec48b18a60925f29147b38980915739a47ef47f39b5a163401a8a2910da1fcc6dc86d70eca3fcc4bb48a9897e335a43fc8ab10fe14cc454447398ca11cc63148c7823230ba236c8b3116e11b446347bf98361efa488c23b199d23062d485a71a4522ee5b8864516d922d62e9842c841300cc10448b1823a2c62319c633046a2cea32dc02d0cb5220e84f8c4a8a630ffc645446f88de14c2346c92f173208d45a2467d963618ca104c20912d5196e0998fbd0cb602fa298c8c1116211b445a45278a46149c45f45238a62220429188828a6314ac29888ba8a7333244888ce0894b1a3433e88ca88e712942508c6088e3129c29c446f88e611bc238895688e7254c239895e986b332409b81231631276e04e826a92d7068c0e748d991b225ac0998c3492d723644ed4115822a336a35cc60f0c221ae24b4c63d0bc52366098811b1bf9230e2e680b28a4f230c29288868a43149c290896b11b225a2794c5931b352266121864d11310cb6121864d06593c9e0138e1287af0f5c21f4f23805210ac8a34f2182661ee278cc7b71ede4002789c04d00f105de01381769e1719146334f059f9a3c060208c8e9d17323c8634e63829a3c4c85e8a8c94df3e0c53748e9808e3a2c2cb88e89be33e5c0968e629bd3013453d807b00fa0dfc065908c92cf3d3480084810821237e6f48256836b12ec7b68f72835f103404e8055088100160da8005035d23762e48df089b313640d3428b88020a2a46dc8770531236629488dc8a4f149c46c88db0a46237a46cc5310a56259a293c5330a4e14b446c43d99bd6008c1ec80d9088103e602f80f89d3709047094c5d8b0e160c0f1851a98171dac7e6491f8dae44da474cf6f1fe5239e85487b39de63f121cac0a908c600a474d4391a39e41121c6c12914010cfe0208c5c867b09a4051433b86d20bba199c333067a0cfc19d891e867b0ccc478833d11cd0cce19b8339066623a217dc60b05e2075c60542a5854a0bec17342c3872a0b0c1c842ef871a1ecc17746338c66323277fc8d716a13bee8038f771e1537360158dcc9dbf00d41f3805300fd36a60f881fb1931345e68b8da88cf7197433d4e7582ea15aa103c2071ce93b661dd90f49d6f16ac8aa4da58b56369269cc5ab1a71322625d8c889d6b43fc88049458b462512439c40b10e53ac632f8fc681a7034c7934a07804a281a04bc405012d38c602d8e309d571b642a486f11e46018a74fc0e508b93a6e2158e6f1e5a451a737c4b31cdd3a1e13789189d0b00d427882190796073470e8e449d071b5c3b290429ce700a425980e720311b363668c489ccf009c7bd8e809cab1d2c8d346e5808e19a42c38583049e13dc3724a3987fe28e2713c401008229b62538a6c9c3329ec7dc8ed49c2f164c8a144078ab2101c8694e11877644c26f9c1210816051400986d51f2a00040018ec49bcb1b5c3b291289bab1b5c85c4da986223382283c04d0a0e3bea6c1c3e700a608642788e451d62412a6b5c59f03e61edc27291cb226901a601580689a1f009c7bd4d0983e23faa65ac2531f5d322e2098ef71d091f761f287dc98e3009c7b1490f83e2243a62ec3f91f19280601484b301ce280262cc5dd09e931467088a72989f15647ed4c4d8bba172c2164c17808e3852543ca8721e525462058f46914325447554195832a22840cc4b7986e237925a4c6450c9a338a594c23b22992c6e11d914895cf17740594ad98266414254ac61b129525d68378e8712e7163c27d8559080615da49fd121039d24ee00c801d00f924c649f893a8037007c00d807c925f08cc11d8cbc925b25cc496897312e919ee33d892d12e624ba33dc6810d1219ec49849758d2625d24b9c6970d0a25ca497c6810cf224ba4b9c68f12e5178616c85e108791c8e3918dc8951b12ac83946e782521b9a485cfbd0266242a543c7550da63122540c45f094e3f8a537c1190fc929b689e841094b71d9c521c549203928e62538411143b3dbc73e4a1584ca3a8a505c58b0b0a19a42e14a05800204a40058e60940310ac7a049ff9b66373a4fac04d21dd135e02983df09ae01f24f8d0ef02da1c9c02b826d014127b62ac85952225278e0b6849693bb131c74d41838476422436e86db1c4a374c75983f50305228618080f6913f0484740489d87fa3f32445c0270121136e02680a28663078426d851a865b023c36e86db1c4a374c74f8564865717dc79f40cd91160cb4066889d064a227a066c33106562282065c0cb019a02724edcb75023a2c6a4eac2e122c90dfe04f837f01391f4e4ea87d3166d27560948125172d27460198f1900fd272e090808a938f0fe47ce44218842034c05949c3805e45d24decfa321890fce1f39178832f00b45424105820a277c0cb8a0d076b00dc10a83b4832f065c3b286d71f7a28ba0cbca3b230e28da082ca3b137a) (ReplayFast.packedGroup 6 0x31aa100c205058a08021c0c2e90add0df636b8fdc86f316ac36f437788c638421afc0271c350cce09586de85df12743e540ff85d20bba006c011001a36bc6d980fe862f08e466641c9837a072401142ab85a20eda0bec05302f90a4650e8ff483b72c7c08e8b88838b169c2cd8d3a838704143e641b181da037477e8035003a0ddc0c7818d0322131c03e81db03860f2c20f83b9189a17f421686030bee02cc084837d06260de424d851d038a1c842c389f71b7a0a440d888d70cfe2d6a0d8c8ef19c60ccc44691bf0361071610f82190a82093433e867b19c60ccc3fd41c3806a007403e81c50c4e0aac05984210b9a177424d86370ce20df41af88d90386087c10c824d0cfa1fea0e1c4df00fa13d42de8dbd03860334670853919920e042d2889485570b7c155810901620c5c1be831309da13a412586570ce619fc46b88ef19c604c444491bf111919fe5b0824b11de3bfc30d83331196232433f88a68ce7092c5ad865722ee23bc6ce91831b4e2264671438199c233245bb8be90f4e35321bbc01d006a19cc0b38d3f092e12541bb837d0702034c2108a0307be01f426b83cb189a1c844c58ea70432092449c88188ce7124c155801d01da03bc01a807d00a238c488a80d31f9202cc2e685dd083e13d41e541db8556007407680ef006a01f447081db0936418c06941db81da0aac0778035003a01f447084c70c22122c6d88e9900a244540ed8a0b11ea19cc46e83ca91eb125424d84c7077219ca224c8f711ea112447d4a0788c604747374a038272057c08449e794e63ddc80940ff828a03fa37fc6ff1d8511462d68cd6824f114409389e693ff25c476b81d093f3098c3ed45db8b2a08ec2ed82530002376a4fbcfb30b86161a4f9c3f908ae3e1c20848b187ca3af23c6ce0f0eee12e4322917d1d650b1e2018e8882031344080873d058e1e3222ac91311622d9a022c595008a45c2228cc6913ce04d459a444f889e114422a890093df318c2598c6093cf279c092812916e9279e6348b2e8a370fac1f3851a81930c14064806d01ed1b7e36f808e93bf3c7c05149b58c26078c17349a38662008a38ac36703aa0bc438a467d91e619f45ae48f38cfa18ca477c8ef11e522ae25c88ab1d7d25861ff91bc8d1f25844b1868f124d265e7e18f02932315ec35e492d8dae1d9425f9042922f16ac11d8f628e6336cc2ac8731001e373a1edc6150c260f6a48ac2331ec5244e08c8133184923be48988f10cf223ba489c6850cfe244a479c91711e61a3c48a467b8cf624b4479498f848200bc04686d90a9213940fc896d001a198a2afc3f50abd1b860f8802b0dc108ae16d82cd0455262e2a08720930f0ffc04a8f77214d260e0158f90930301040338529218925fe2db821f1c8e0142314c5590c511e9e11d8dc10f3a1e9c6d98add1b9e000481c497b894241324bccf4d1eee428228ad0a91de63ae202ec05d0a2a0f7a24cc42f0931254e0fd8f9890db0fe421984a709111b8601d895b0dc2373a23bc4771bbd03d606480f490d7037432d4813991e104a316c03b0c591fce1d386ba8ed3090449146298b1e1a9a303c4b9204d17be05791b88adf17bc19a82b48adb17dc31440d981b2327a28ec41d0c0d083e3269170810310cc1fa83f1094e02043c084870ada15bc7fa8f6f079d020621983f10ea21da428e4051841e01440278080841f01ec03e820f1b611d861ff83fd1625177e1d889dc8bab02a472b43b58ab2102c3b042cb842a0732012ca1f004a04165148075102500960828a37143e28ec4d183b5004a090450642c182b6380a0c5c4f71c2d009650f89a30baa28a41da82cb004a28ec16089f3011a1b74277818b144601647db83e51cfe0f7c1278a3f0fe613dc1fe85930aed062e1fc83bb147600944d180850daa062c7af87f30e62118c517418b8daa1d2c51d897f1466431476c84f703161fca153c2a7055640a22eaca1f102628a22c2c02705af272c36c82d58de208a60548f22820b287c11481048597009c017897a820b268c082898714ca279c15dc03b1c2908a628f8a1f0132177c16b822904ca3edc28d858485530fb44354229943e08a40128a79130228ea114c51f0baa268c0428a3b0452168c16a886d05820b2c09082a912a60aec6368982857715642d1808507761ee415d8f7500721284721898e92a7297c3dc899685530fe4154486d88c60b0416542d594ae262c7d38a8a859725e44fb8fa714050b0615382ab232508a6532822912a6117c5354229930e293c1608a788447168c41f41cb8b26077a04cc1cb143e21b404c823b1475072e0e58a0d013228ec12089a28397072c04c822f045225fa0e5ca29013208bc16b82d505960b6401b81cb03d246442c681051566088c5114981807a281a2eac2d900b240c42ea4813820a21b23e1c2870cfe21ca391c24710251c6638c87c32139176e129840b0e450db61ad819c8133176c5148a3f147642b43b286d7130101161fe85590f3a1dc430487a706da36cc12988731b9e0264143908506d6002424280450c6a3d2a4c0c2d705aa0b2c16c8db9232118be1fe85590c1236cc12988731b9e026414390850c5e0dac0048485008a3d2a4bbc4d10f1e1e1c273496b808e27fa43dc4b320891fce2ac8a3e8bb7176c4ef8a290fe628dc4368dbf07fe431c51d45db90f628a450f80250fe6))) (q (ReplayFast.packedGroup 6 0x5ec23c8ad708f2134c563448187f2384c50e900109022bb2269c4d308f242dc3b286d71e062ad2269c47902f62a9a23cc47902f615a42698d311dba32f2269c4d3216e271c0138047010e0fe41dd87650ec61d9c03386d71b6600542a48a131fa1134e02384d3216e0a063b287670dae152449182810cc5134e01383f915661edc7b1876304f221d223cc17b173215a410781751696021c269417b82f61b1423c8a1115a62adc549cdd51f5928460bd86c508f2043c4c1c3f906f308ec1bc4479841e2a8454d898308f22a4c09c8a9c8d8b043c73380870ad2083c0ba8a11055e2a8a0bdc17b07f22a643628ad3156e09040178e130942287456a46c5847616ac4e18ab482f70fe436281750c4e3e740bd8027122e09046524a11967a134c5b346c58e9e0fe40148acf122e284412086c51f5928466528a1314223ef436b8096959f2a8c1578e7316cd2a8e7398b448d8b384c36b86c49517117c2508e6b082d29ae27284bb21421d942d18235025229aa536c1e10a3529ae21590ae88f30fe42d584130eca383c23c4a5f8ad62b3a0fec52503f927de09a8a00930f12ec3a74479826a193488983f508f1260e1fc85ab0e6b1cd4209490f980a01d457748f787f229b23cfc64d22fa444a362c49d1c9518ce2598ac68c4f083c313801b16b513d612484f48c4f1d3c5ab83f91ee62a643b385490f3e1d3a2afc64d0abe29aa162c4c1058a2c322c8cf89152d0b1621980e513e50abe015890e841f1d3c1628b5d16ae083c15785910996260c25d891d15462e7c1f588388b2316442cd824f0fb6133c84590b68b371b1435a4591808e12ec1238633103642dc26584cf0b36261a157cc99123a42dc5a387631b661d2c3e586b51fa6133c12784f72249083e3a78b5d16ae083c59d41ab8c8a06ac2c8420f930612ec54c862704ee2d7c82287651c1e083c1574627848e18cc313881f0b7e0fac40c46278b56189a3f4c9f70935166e3b1866902861d2c801849a858b2d6c1628b008a3b16d441f42af87f23dcc3b6870d0ece1dcc3b28777097604a4072842b163242cc0c3845d1e8a0aba162ca5f058a01d45a742c594be01d41f5874f16ae12ec5ae859b11ee1d3c1f582c489b71d2c5a68b4708be2a2a162c4bb07f23f7c3b280750c66091c26d84cb16b21fa45af845f0589136e25d83f91fbe1dac27785ab009a01d40b684db049e3d0c5af83911c2e376426f84f70cba412c28e849a8b3712ec03a83eb0b3623de2d5863311ed166e1fc83bb16be166c58b4b75814a10b252fca5f0e9d23de12388f7225623e25b8cbd500ea334a596c64d097641dc3b287771c1e3a82018c031085923b600888ec963312ec21580e51c6a1bd405c420f847e083a545c0091de129ae3268e4c879f182c30683ce94c30d3414a433b80323a5a157c2af0675297e52f89831531297e7c98a9694af0ac405c4a4f9e72008a044c0891ec129161ff8f5a947f0ffc8264a3789664132519c0dd21d10a6e122829a945f3efc85b4a29848a4662511c4a71c2528761fc808d1c260bbc36a460f8b4e183a04dc80901361ff2507c0a902860afa4fbc669099e1f2a3a2c3eb043e00d427881cf209607441228e1c8c1f12e487342fd8c26183c2a9404f93ee434410c84f1009e3d6480b401b806a0fac278821913ee434400d901705fa03d212dc38f0e8a096a506c669099527de1f58db6932346d408349819912321224ac4cf092925162cf8cb48f2b093c2c68fae8eaf168c85084e522651cd63b28777140d1b166d98763216d11e63db87650ec61ddc23d8e5508f10cd627281f30669140e3bc86f10171134e4c58067805601041dd8763002a1d8c033874b0c1643120fac613230107667e68067810e00ac02083f907761d943b187671b661d2c2a486b51e9a43147dd806703b20dc406381f50d8a1cd438187950a06134c3ab8fd508c6054a38dc7630ece1d2c2a4898085f33c5c24d41fd928a25e41b889bd09fa01047d287b70ece15243b586c70c16223412c81fd0e3601ac17c853a85430a8462f498b87f23f3249ccc8f1f6123ee7a48b2c91eb00a4477c4b301ce0cfa470c041191e1eda46fcef721611b9609b8bb88ac7169c72745318c9a158c1a2913a83d700ec1ff802b20be14c42098faf03d607d43b18db3012a0304372453f828605b47648c14866b159c002833505110a8e86e8ee6854315ac629401585420a8c00a41dd83ba14fc3a048dda09a0fbc7eb40bf884a412a05cc0bf000602e20f2c047080a3b140018f0883c307840f2802291af13948e690a091a70fe480748cb91a21d0446948c98776117c73b489993221b0a44ac9a7111b168c4bc8f191952031c372488986e6237a3dec0591f6e093c0c583e28e330f9c80d46e586e2425a33fc5a31c5119ee08389128c3f43148ce89228bcf04ac121808e85e7179c179861f0f7a4252339ca710aad0b4e16982df076518de17b8d271d6e361217bcda51a7234da101c2f703ae14ac38c82028c4f164c5b745f7999a094c5e8400d822600320e2c5b30389177e2dc85de8a17014c1ee4395823a0e52275c4eb0a15081e02b8206812f009c04b4073880a1b92030c00100c101be03780728b37164c887456f805a456229cd02f203513d61f58e84885b04a4730441f8b2e44d21dbc02f141d00f60ba803c858b0eec8974205869a) (q (ReplayFast.packedGroup 6 0x1ec13b83f903d60bec0ec8fd90b4e019a0ecc3f913a6275c0ec8b9c85f706341078191035611ac02084c70f961b320d5c46b00f60634107802b16023d7c5af402b88d6064403d818d0056083a062c8ef161500ae01580c511de2e62062c02b00820fe41dd85930ab242b44de905d0eca1dac3b187671c1e13bc3a585491f760194062844b05f62d5c0d58b6085f7182c0ba82770cee16ec1d884c70fde249c00a82fb1bde0dac2bc406780ce2e620f5c087005601041dd89bd0f6e182c3b1801503d511ae0c8802b031a389c4778b94886b132442241ab8356449a14bc18d16750a3e03a8b00832306440c68b5c832301ec0c68535031a06445ad4201831a2d6a0c8c18d15320fac03d818d041e087c0ba8277010620342f68b0116ae12cc85b859b10721d943b1824f0322383c3a58293105a4004117886f0c1a10d489389cf0e290636598818c831f2ad403a8bbe831b0a3c14b818d004e3dec7de8c94831b11ac03d8c990e9e21d410f83eb0a3a24ec0418243040206340c7867b1005147651c85891b720fe436b875d0a3916267a48cba840309dc10f83eb101a20e410084bf0e2e43e43a182c3105914763e586d48903009c02380850776248c30f86d50dae182c00a8096852f01ec1478c99052e12040138f7b1d02043c5df8c97192a1ca444f8c1c8903147403a8874852f1d3c13b802511ee389c01c8dc712fa2aec5558ee301022afa147c28f052e28bc67f4297805e01ec67f8481052e2b2c68285890116272c0878bd50e52309a2c4c02f1ef5120614b8e2715950abe2c48a1d1b210a5e13b8b70851f00bc15782970c1200bc318828e852f3d24318874f005e0a5c7c0808d0daa36cc7a6874b09011b2e0c380dd128518c61208d008c13435c7ca42af805e01ec30486310d960abc7c0823d138e1d3c7bd84b313960cfc06e8ce1074a239461446cb855e3402318cf4917a518263048f490f5518267a4802f155a0fac6038241076e0a3c60485ed0e9d145e2db8516852f01ec10f802f07f202347b186d50b1a36cc35a824f052d17b62db8277004a087c01a91a512fd145e13281f51dc50abe1208f808203244c873407b80f62d3c03d8101055e3d2469944ff9f7e40fa157c07b121a01ec28b802f07f234c4259867d1c250a3e1fc828e80f701ec1578233005e13fc2cf8f648ba3013441b44ff80f60abc0808233005e0fe448b8e130966367a157c07b02023274157846b9e9232f2157c59f207e1d8c3a5876b09de1d94707808507f20eec11d8559122e44348b791710dbe182400086310bda11ac81183d3086213fc273878b14361b2a0d6c64d035a38f203dc2af041e04045ab83f9096610443b187671b6615246e6807b175a29cc0408ba116223bf454c40818102174203dc3f9096610443b385491b9a1d8c6d9807b17522a945398559161e174477e8b9e80f708d41fc84b308221d9c2a48dcd0ec636cc03d8a730ab22c042e88a99006a197c1f5804d1dfa271441bc37f00a117461fc84b308221d8c1dd912d11ed01ee2d584b307f20f34554803507d609442e88b13009a3bf45d1807b0866476441b45d197620a445d184c71071136e70787770c9a444c09a81ac855f083c0808b45169a167c1fc89e721022bfc3b18b4b169a136c77e8711152d040608082af0ba221c448683f912ae2dc4017806d0e9e1304709841104821d9469886d71f2928467a48d2e92af00bc1fc895715a612cc709824115ad255e7c0824119a924367a48ca491bf19f47c048718ba20abc08083f9178200bc4388e1309662f82438c24117c5174615785d110e208cc76e802f07f2237c2c48e13096613043a7806d1dfa364246fc3f9122e384c2598af090e332641fc887100da134a438c87110eb3d2455d4871804e3dec58d89228ba30abc08085d08ba700b448b45d18a3a00bc11983f9122e384c2598c068b230fe47e68aac8b130fe4511451d9e922f12157c101169e083c1578b0f19322e5c1fc84b308221d8c3b3876f0a9237345528efd1c0a2e7c0a18f54855f083c580806d0b221474157858880db00d41f5804d0436381432f850702c229ec03d807d0ba2174c05981a700d91476157851c8b23083c1fc8b45096610443b187670e961dbc2a48871168e3bf42c8487188be42a44368a97028638123eac5a712191b162d990ca8ccb048430745fd87f2009c48b4589954e2c445d081f10056059482e85b31cb22eba28ecb99154e237c6e644d3a0161d3a1eac5ab0476255a157c2af153104062698cff09a6040402383f90a3a34c46528241005e3eb436a8db30e9637247a6824f028628e48bd8d2d07aa335a28ec68d0a3a32f451c802f143a364a28ec68d0b56290464a43d58b6a19a42c484f707aa126a269cf49020111e6119802f0b6612e44b0417b848e23e2080c17b008e0fe41078101143e2dac5b389ab006a0fac51c8b69216e1d8c6d9874b1b923f4c12784f70b1619c4028433b8e963f4c27b9001085e0fac77a858b0cba19bc34e844d067617f4438410196ae04045ae425189723f7c3b288ab0f1a02fe26f80be82032d6c2d583f908261d8c3a58fd30c1640043b587830eca383c0238faf04a205ec2b484b31cfa10c459d8235084619143c688ab1d6610a4222855b02021a743ea8664884716ac1f5851d16c10cee1f5904b09d2151419d842282f7) (ReplayFast.packedGroup 6 0x2f82039cb310091012e09886de809301240ba86270096011c0398fa516bd01ce0258047009205d43138efb01022e645ca807321410206024804b008e3bec5ac804902ea012c1fc8f7300e707ac3b1404b809205d431383f900962c2c7b987650dde01cc0758b1280e7012c5858b1100920fe47b9876d0e1a1d9c3b987650eee130409480e5085642cc7a28457058a050c79e8b1480972d5c025804902ea189c02483f91ee61d9437780eb16bd012e02481750c4e0fe47b9876d0e1a1d9c3b987650eee12ec02584cb02520394215818f21663f148748187036a185c0a18ba5070a18fc71c80a0809701240ba862707f201247b987670ee61d943bb84bb0856045c58b80e502da43a44f98f3d16c10126024819f0096020412b87b7018a16342d38073216e2e72024c19f0156010402480810e9e0fe40fb42579e0202aa0fbcc8f082213847af8fcd1615067e51c8081009223dc01c8e7f160102ae5ab802b0e9e012402582571532084c055819f16b209dc85b84b30ed61d8c3c18db30e961ad47a69001049e050c063842f0c1a38fc24d86570cba31ac5b085a70c8a2044415869d0d3e0a7c30d8714833f0124040874f0b723a8c12786b51b661d8c03980c5a16e2e52055c04904ee009401580810e9e28e40fb8a98809702ac0258e731731012e05580490e9e00ac5538b99042628e425990b717421d943b1804b0eee36cc5d786b5049e38fc67086490856067a055c04904ee009401580810e9e2c444e68f5f04ca39fc7018a7b1f722e8402a814302b638ac1088b2707560a64232858d015501260248041018a23d449c8b66818b23d45cc4049805601242788081018a096c50f89ab16ce2a6c25990b704320fac8258a390ed61d8c5b487831b661d2c77a86b51fa616342da824f09ee335c45d85530ada0cea12dcb5d018a01245ab85ab07f2104c3b1874b1fa613dc3b58783008e3ebc01584f1010212cc54c821907d6108c2a9864504a2185c13d86a0818b01240158b0101c22a62024c0490082096c0628b6b191e428212dcba70f922db2024c25716ae02041e68b5d00922dac85089790b463c64259876b028610bc7f48783093619743348cd711763bba024c08107f216ac209876b0ec61e0c6d9874b1e9a40040a1842f16b612cc51c8b5909361974334804916c1095e015874f01022a64580910503ed07f6250917e83ef2c044d2915c818b1f245ad408196be02040fe802b018a2a6400fcdc707d6007c3a28082818b07f40fb80c51ce62d5a0fbc07503ee01d41fc8b991e0a2a9a0fec08103fa095c5a790ad0ec636cc5398b0084af2c440238b6d128a2c420fec02b01c22d740fbc711153107be09c8315021103861f5915e81031d3c04080471f4a2d6a040cb0101022a647d38b5a81033bf45ac808116ad031601480c480330064804402b800a038459d4005800a00ac1fc8dcb0a921d9c7b580e11f9a2e620d5c5ad1c11063e2158e9e81d728147d240ab894e21b47008418800b0014075404b898e1f2a002c0ab01c200ac2d190a109ca1dac3b186c70e9607bc0028277009607da024c6451ddd001601590a10ed61b1c2d184e503de02ac3b1874b01c201240c78f191fa6183427e889521421d8c3a58fd309f2168c78c84310c1a011c7d7897906e21dac36384e503de38dc3b2870f1c1e0fe40f9823514d622ac19a853b0eae0a2400286190c820e3c14e86c8831f00ac850876b0d8e168c27281ef015603840158049169e168c27290a10eca383c3b58e370e1e0fe40f9823514d622ac19a88d7050a0a2427e836704b5012e85087630e961dac27787651c1e168c1fc84fb20de15647d2818f230a082c4b98573009619041b986610fae095a024c0e1005635ac4d389a9009102ae07080ab173200ac0d5802b0b461394850876b0d8e07bc3b1874b04ee03840fbc1f71e323f4c30684fd134222320fbc0e11532038414741ef83ee187429d41aba1421dac36384ef0eca383c3b184e50b460fe427d85370ab23e94851918512e6350c2b98009047e186c30c863506e61e24330418fa1421d8c3a5876b09de168c1fc84fb0ab23e9477c857309060022055c0e101562d3a024c5a309ca42843b1874b0ed61b1c27783f909f641bc2ac8fa5083e25cc2b9804b009207dc44440ab805602ac075c0e116b902ae0f985b12142139411a875711ae1d943b5860b09f2383c3878e370d8e0cd42b080050a760fd42ad829d0bd6186c3278431084e02ac20d40e18056063c14b81ab0f7204844e38027008202141fc83bb1c4e12cc7e6833f0ec61c6c07580e11b66005455989bd19523d340f7860b16f106ae14b802b031e009c38381ab143632f42d18ab303fa26f214bc02b031e3c840c788df052e063c01581ab1f4e32fc3bf874f1ebe2efa14bc18f0356389c65d41eb8e9640042178db31e9a050c3f4418f8356326c0c7802b11d207ac023827707f2168c4bc8faf11a60dc427e82590e3e0ebc805802b031e168c78c80471f5e25e41b880c7052e0fe45378152852f28e40c7420f87f21b8c3a6876512cd063e0f581ab031d08062d18f5a83d706ac64681ab193600ac7f3876503b31b5c70541ab9e9200ac4dd8d00832321dc7bc418d8942384a08dc02f0b62245203dc383067900ae100802b052d019e054811b017900ae01581ab010e06440c6820f02ea))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc0908d3c897b059489f44b1803218148a98f2e836f013404e837f00660b4417280cb01aa06dc756425b96c6096c68d44af92262df408e8b1c84b334645b182591a35120e66c8e51199512068108860830b06142408483097a31d2252c053079e01746d8807e8617085c15b83a101de0c2a1b9c7b510fa07320c2c373030a31ea241c4b1094631ca240c4c5191212b463e41678902059c46286991149059e34d8166890322e445b8697114511ce0ad810688d711cc257911a88af21344288679109d10c641788450d12212219bc6950d0e214a197c0cd19b50c9e3618a0d0d750c961928327066e0cbc4144327902a0c9c40b43258ffe1fec192880087330e6421886970d12214a228c38919b510c6426868510a1109e7a48b6a80b7017402d44238842008a20fc15d00b5106e347841b12ca1a5c495441b8d261a44345892887ab2024252880487a705ac19e43cf8c2a1f121d7c4bf096636721ccc83110661a0441a41798b6220fa08fccdb023e05e45c4438f8cd2131c360408181020e3c29988bc871f231429788be80b7429402d83dc86e7365c4c043719f3210621b3ccd70c3634ba0fec1fd21610cfe265847110710cee36c854912b504060168100866b039c78742fb87f600bc17bc2331c250bd61ff8fcd1dee3422177c03b1ba10b265838e7316f90b160908c22855f0e148b3429f971a186c5c942579b5a095a14ec0e50cb50a5e0058db4852b08cc4b0428f81ca1752144c5b108a109fe11b917484f33b7c11282d1087909660788d1c84af0f9c7658e9500ba370a107c3fb07fe2fba103c2630cd60e6c46d41fd8eca1ddc0fe41f78bb202ca0eaccf1129233ca0bcc123163d059e34a88a682171c2c54640eb805a41e2062c1671a7d03060158c17158902ae4858d24812f1ecc73e4081910a2204296888680e70b6c3a08dfe8093168c794402b8092020410385fd03ee009c01581a907f203ac28f8073012e120474080c1045e090c20984110b1a169c0bc874f1222085487c80c480e700ac07584f10092020410385fd004a07dc085821500e61d3c055820f0b1a164c7c2813103aa3b8c8b48d4a83ab07dc5e9410b8092020410381f703aa244449140eb8102081c0fb80eb012e03048c38cfe81d707dc67f80eb0056012404081f7040e095c2fe80251f4e1b3c2d1822f137a13dc6818bd31462042a12bc5fd1a5e2444367420f91c20202103c1f71a0107560248d0f010102ae05580818102012410383f904ae104424e81d501021b5436b87cb041e42dc57642079f7a2b1a0eac1d501020fe412b8411215a096410384b315e509660408590840f075412b90a107f210441038277004a0204259898d121e3b8c806874e84af020456387650dae3ef4024420787f2081c36b876508221edc04082570b5612cc5694257840e1b5c3b2808113162bc2103c1d5009236e4040804904762b020eac0811599042e1038f5c818b0a54127810a812f01240138041010a00ac0d483f907761b5436c86d71b661d2c00a85490eca1ad41e7903b0cc6104c13f8529012d03060248923004e0104042802b03520fe41dd87630ece36cc3a580150a921ad47a683cf0cc6019413c81d501820dc43e382f505923e9c38e82588157399c0244081815600ac00f8080815703140248289015604c466f40ab84ae011c14480c5010200ac05580490b46428465488d30eca093c27b86d7024a1d3c6dc8277004a084c019822f04860a4c1d5839914423ab46f386f31b610a2601580810426091412b804705120314092804885131d3c86c879504f7084c71f425781020314024807502662f4a0f5cf9b0bcd031612b81eb018a01247ff808f0dae1d9401690b7055d07ae12b804704f600ac0f5808084f71d3c12b827b018a01247ff899e84f71d3c12b80c5005602041228213015601241fc8e2f0daa1b5c6d987650d6a1f5467f824f1a2241dc2c6919884af020413b80c516e107ae109824521b21e5471f40c5809202ac2d1902a8103012404080c50266333a040c04907f207ac040802d01161b5412b8a390fca0bbc6964257809200b46ea808a8103095c01581eb00920384040425783d602ac02482572142284212bc0491e0e1d920f5c0ab13060122062c0ab07aa0122055c02b03d6084c02480ab09e203146a48245002e371a062c25703d502ae0f5807501560124062828911d20a3a062c0c51a1907ae13d80ab009200ac14b80e10512011c4a281ea852f02ac02482971e9234c214bc0490b3e40aa13dc0ab0ad216fc015803300920fe41e6827b051e165c7d280011ec608bc11690b4851f04cc6cc42898266301a13dc5690092031417b902a84b704dc66440c5a3920122055c25b009202ac0998d9e81570124055825b024a1d3c0158d49042638fc127824521b216343db87631b661ad4062425b8156095e03a804907f22f5c01687e50116127436a86d70f96083c68341f79e9201220f5c1331a61067e27882191a8e13d2055c049015628bc68040ab815634ec5f1802b147629248ae80eb80e61d3a055cd1301560fac01584f12096109410c804907f200b4062808b20561b5436c858d0e961bc42a884f707a600e400587851c8902ae024802b0156031651d812502661d3c6038a8922b902ae51d804900560fe4016902b0b6236645488c111ed245743a740819e92) (q (ReplayFast.packedGroup 6 0xea44ee863f0d160b1461b84630242023c3bd86da8d173bf45e842c58476436c1628688823f339486d811f04763bf45e8868982c218de0a18e588b33166431b433984a6165411b86e30dd2383c71b8c4f06720a1a33dc67b19f11a1e36e84ef1c4a1b540428c4f0c7e1afc32e887317d60ddc5d946859f7a1b546d98daf1d92311c4a88bb28d0719ec047468198a227b233dc6d51b661b7471289ed17fa29cc6a94679805633ba335c3ff2361088e1298e868247128409190e682c31f8c047403f84460584694803f1a62128422f8fe316d9198e694802b1a4118d67398bca8c5f00ac650459b8b4624f2111c161169e088c2cd803f02c218ba318c6ff1f8918be1fd8a8115a6009c25389111c25189e0158cca844700fc2cd816104462d3a30fc02b16c5187612089488447182c1f384d71216088c69744d79d96014c1f380351b5a135c1ee460d93763282305c02b1a3610ac12c45d384521bec761459b82c233321f0c61307c1164609b845f1d62346424f86e50eea1df43a58add146a3bc22a9cdad16d514be22f84a1043912260158cc91a36096c3268a8a880338dc2778db30a6909ae019826b067f445425243138e5e1b544aa42fb8cfa258217bc02b160d0976200825c8507122421787bc831b14bc539411b970632c408d8d6881e30fac86484250056356c0788b8282c305842c8831302f300ac676416182c205e41898591007e2d746d68d8307f60a0c2cf8cc51b3e00bc119818c85070fec14185d319790a0e1fd84a1132e326a0bcc16107ce0c4c2c8803f050605e45d3428392163402140c253123105860b0860d07ca0cfc18941618c1a0f942c883130aa6167c0b08aa717322eb43e884c51622432417a8b4a82c316440b08ce10626182c01f83fb046e0a047938af0850333841fd86d12105058618985530b3e18342c8860b007e0fec0b08281154e2e645888bad098a3aa417a84f116950a061898591007e0fec1418af1180e00ec14084108507167c1418af9098a3aa427882fb15790a0e2cf83e507f6009c17b859b0752384c141882c8b370bec66342f787ca00dc27883cb098a166c609416187ca415c5d68af902c2009c17b8cc48aa7154c306c3130b2218342d88ba71e923662306c313007e0fec30585910c1918668268cbc8c1b2d748268d008c170c4c253803e8b2f171c45a4591807e0c4c2cb85910c1515de215879e89af135c2bb45d3894e265a2cbc5d3062600fc2cb860b8a1617e60158b52835f3cd40d745d3862600fc28583fb0b56104c3b38549153239745ad450b87f6174a157c63f055d107620e850a862717e467b4279856232ca10ec137062507861f38053006a0f745418deb03c2087420e815d2095087610e82788627413c372415d8b9a3162084c15d06260422304c4e51bf10cbe1ae832e8c0b117c24f864d08e917f61148f2d1f8905861f283db09e2388c2628161203517e65aa803f0476150e4a48cf087bf014c1f5854307bd17b64a48d788bd725245fc45e788562e220ecc23b16a906fe11a823b168500fe01f8cd0831700ec409403f9a0e2d640df818b007e2b220e0ced31c3d062e67981bf03162e7c57a8e1f0dae1d942d591291b2106fe679818b1a0e179c68285eb037e0ffc863876503b22d620dfc5ab006a00ac5868bef0476014c1f388f90bda37ac01181c1037e3b7c4689091209517b601583dd17dd17ae0158eb119d1179e68280350bb6014c1f38a830bc30f7479c83d88bb700ac5bf89bb195d16461f385908bab3a0c70f4589806a014c1f38ecb206a0f722bbcdf52095062e0c58cd0898b0f9428688a11161062e2628cf3031616246c98af7174200ac6b183e50aee30342cdc03b216e0a0441f457787ca1f4480d8da30b3e0ff454781610aed16262c48cf30b2f0f942c8c5ab107d05862f084f11c46107421e82d105ba05847a189de8b1333cc0c585ab00562dfc6ac8adb0af3379470f418b99e6062c5d08d930056358c6d68da30b3e0ff46c185778af233020c5ccf30aee3ac46c18dad07d216241ff85ab03162d1c65d8cc3047612cc12985f8831716ac2c882530b2e138478187a70bb61b7426f81e909de062c2a84597846a0ffc2d58295082a2704022c76b008a1d8a2c8cba31b2a12cc14a45898b56300c5868c0f178e0ff42bcc4b3132d02d647680b48aef156c679453784a6385a262ccd119e614dc6438ba10aee30346c983ff0056358c262859f1b4636b43c88af68aef321c0158d6317421f446d183fd0b3e13146c9447783e211da262c02b1ac612ec096899721ce33040138d8315ed01160228e3709de13122adc02b19d1154e1f2883e8a7f0f947e7453799e616ac2658471108914d611d85950ab2094c20587a70bb6373c4398a7312a242142bb81d72092010c1ba87928a6741941ec403f807e387a297c6eb05bd01c603890928a5b0fbc76745298842293a240c26f10490a560178294889f113c24041098272042219bc529066e213434188508a53212442386811089147601a8a6c831f12dc0c744fd8a3e232a1b9c1650a7d03866f0837280db038403644f987d617b2179c68505e513d6882915c841f0fe4107400583520012262c5950c5d0ed635c8d6485c7021c398427d84fa1c5216fc087076909ae17182df04d607d2091c4c5026e048c58e44ad897212b46ac44c596e6) (ReplayFast.packedGroup 6 0x12fc29d88448a9700ac67345359bc614d229dc6770992115c24583dc8a6b0e5c76f437b815219dc0bd837b0a763a5421085348a7702a433b803502f614dc29885070b5200ac426861b19d510861f380531d8e412c27981bb07ba19546f584210c72280a29bc3eb06890dee05485a90cee195c3d7837a8a0f02a4283864519e1141e05486770a6a14dc1f585f30a0d14de054867702f60d1484785078b52141c42645358b52213a298cde31dd621f46f090048a0f186c67a4345843213c486485571dd615b44e842738a620d141fa8e6b081d06ae01782410b4e00ac7d686d722f61d945ee8ff51dfa34720bdc0a9035605ec33b82731152141c5b38eb116060ffc59e85a7082a1d9470788f30c8a169c3ac856716de13942a94507835605ec0548677115209cc75885a70a0e329451f8bc08a0f3ac42d38241005e25845f08645005e09047d688ad1f8509ce0d5817b0c3e06ac0bd862f035605ec05486771152169c120802f12c202a433b88a900562f7477e843484a31b6c6e981331d1d06ae666817b84e605ec05485a903562d1432282511d620f9c57f83ff0d8a1dac27785071b5a2d3429b84f720c5141e33b8c990c36252c2f9894c84a300ac5a041ab84e605ec05485071d6208d42d481ab16160ffc25f84150eca1dac7078e3709de1b1c1288b971b5a2e6c12987c322e109462d481f30c36139429d41ab87ce0944176876107fe1d946d681ab161d141e11a827302f602a428383eb046a00ac5be8b810ac6139476087648a0f09cc0bd83a101510bb670782ed0f190e8601a802b16fa26bc4d887590742141c5c24273815205ec29a8c950a960f9c13980a88a9702a40bd85a90a6a00ac2118cac8a6b3c0c36b87650b523822271c3ff07f62c321d0c02b04a20ffc583427384760f7a0bdc0a904e605ec1f585a90cee32cc6ba861b0742152c426417b837e02a42d4817a853f38cc264893c84e706fc05485a904e602a432281bf0b5219dc1ef85e7129a3b1c49a427387d609cc14f43df8b520a0474984250dba412c71284df1d7d0a7e0df85a90cee2d0c5c6829f03e6139429d87971d7d0e860f986091bc2238a1cbc03507bd0bb605f8ebe855f00b48bd428182661914749856f0db60fd44c94273896a15bc1fa8fe2823f00ac5e740a984e6335413980a9007e335c2638a1f0056047c4d58b6300a60f9c54183dd0cda10e41f48b6b0b3612cc5b3411f943e335c77e862700a60f3c1f38a83023e0f74336843907d234e4140842317c10a063138a1f00a60f3c08f83e707ba10e4541866d07d234e401a802d22ea0abc098831084e702a401f8efd072e28ec015827317062c444e68baf05da0f9c541811f175a19b41d0427380a234541f3805307ba10e454183cf1dfa047c336827307d22f5c6d284230502367a028c02b006a35c452e84e30b6235a41f5866d00a1138e015846d8846356a13fc27f19c10e5e054803f072e17e45b08a831dfa19b4236827309c62c2c5418efd04e60f9c2d5828116bd138e1f3866d098e014c1ee8439079e2a0c77e84e313320fa4259859b161d138e2d5846d07ce19b4263805307ba10e41e78a830966246c2cd884b04a60fa45d44397815200fc77e839717b600fc0548397089611b4016823b1dfa41f45ec446d80a60f3c425811e889700ac2d58efd17da108e21584b311b90fa62878a711b623b7a15aca5905690e861398280872f08ec2d58a4486f3057c8ad42bf87420e5c173429787fe0de2001c121057e000c14b43b5847216ac09b8e3d07e21b7a176c59f0b622eb46d68ba6856b14d46ae42af87ba4194211411d823a31120aac42b1f063f5a054c0a9199904c61d484c702a9047e26383e7023e01740628db0815302a45aa411f9b5a19a402984c707ce3b7c1ee805d10ee10e41ce40a999f633dc08f803f1dfa1a1c0548bf9007e047c34384c702620abc48983e90dba382a157c3a9015208ec263808f0dba389427786931af104c666d81310d0e02a411d84c7011e1b747128e3709de35e42ca8253189e21cc157828681533bf43398bff076a04cc054415582be037e09c81988153336c1d485951dfa27944f4823b098e11fc0ba808f0dba1b5436c86db1c4a36bc3788c4f1b8218fc32586410d8611b45d98463005a10ac0548ec91d1a3f8c05e80b706de0bb422580df02aa1d6c381872d0e7a138c15a446d82723f24195846c8ce704cc1da8cdb075208ec263808f0dba389427783e90ce61a4e627917310e519ce11d808f0db6374c36c86f1076a336c1d484c7188e118c016842b015211ec05b863f01ba1b0c01a83e71dbe0f7e1ef896e87d313bc0af84970cba21cc67c43b5847604dc326808f0dba1b6c7128dd313da0ed4623846317ed0ed611d8137011e1b7471289ed14f21b6c6e9864d00a60f3c263815f1f9219b424b8439085606b423d8eb707ea0fa42b2906309be143c33986a307691a1e3438cf08d231b546d986dd09de38dc34846878d1e04cc2638efd0d0e1a4c2ca8cf88d0f08ec04783a90d0e33e2349c13904de33e42fb889a8d2335545268a510a691a3e77e867b99b604dc11d867b011d1a2e09b808f0db6374c36a874b1c7a06b41fa8f3b0439047e678803f0cd2131c08f8dad0d160ea41c789dd10ee194c43c8ede8d17336c11b803f023e09241f38818823f33dc86d823b023e))) (q (ReplayFast.packedGroup 6 0x348c0a183f10005055605485bf02aa047405485c3013206b40388ce4835b07640ea41aba18612920aac11d04ae339208ecb55199a02a42df811d1dfa086c0ec8e05028605546b98c4121e21eea0aac11d1dfa086c702814303b225248ab411d808a02a42e181ab037633cc08e8bfd17f22ecc11d84630c6e1eea08ec047080a047411d8d77188a118c0aa411d823a06b20ddc13119e506b686d8bf912261a2208ed0db0d120b1408e41ab83b2150a0cfc22303a902b603e85450796165c2e8404b80562df2022c0a9008a3bf4758858d015a3324331804b1dfa348c5b28d25062e1642056c0450492086c14488d9027e1fea022c19f008a025e6d68096808b02a42df80a90b86067c0228cc901321634541857b035602b403881bb035a2d3a0ddc0cd1d2906b666481ad17c234c461683131a5906b668b8c35011e1b5c3b2841719a106ae0cf83e7008a332401a80a90b1a348c6948b650c9a0c4409b802d01d62a1436e86db07ea38946e98567028e11ea0cfc045199a0fe4054858d00562d8c12d84830dbd05f666b802b16c606ac65040ed96060a445b4404b8056122468e4045808a012c04bc3e7006a02a404c85bf0b82025c76f80ed1506184c29e83e9079605f43368df48097012c02280a9013216346d685c3150615ec0cf8b51084633720cfc0ad051201c412483e71d2a033446c813f111d033610b83e700a60f746f583cf00ba00d420f81bb079610741dc843d05ba4712056ca8300a60f3c1f383dd00ba36b401a81e1049a131c86d8439092e04fc336839d094a0a941cb80cd063a2262025c0450152012c2df8e95012f1504541404b99b601141f38053006a02a404c858d1b5a01741ee85c3079e0e240258b8f1aee242c6bf843921b619b4038813f094a0a9412687a9196d012e0258b5480e30f9c02983dd087219b419f404b84720e241f38035011e1b7436d8e251ba6100467840458152012c2e0819f008a1634056809703e62c2c5898b11096627b47348410808b19dc2c680ad0056394c03881ad1a8a292c69e8045210101c60158d6f1706356c12984b300e106b601581ad170a26b45be804510f506b601583b5056a357414f8001011e0ce46e7419f833e2fe40cf8bfd19b6012c5ff89ed0f3a2fac1dd8559161202143478f30833f012c0cf8d531a9e19ec5bd419f8096336c0cf8b9117121a045c7419f99b60dec0cf8d771b1604dc341419f86f6336c33d8a6714c635e4539826b0672023a025c0a90b1a012c05685b5033e06b404b858d07d607cc5858b15162212cc11c840f05da1d920f9c02b17e60ed45f641ad833e012c054858d015a16d401581ad19c612fc69e904d16e506b605485b50b1a00ac0d68ced07d608e41d041ad80560dec236802b076a0abc6af419f8152012c2da83eb19b6067c5fe8c0104722fe41ef8b08833f012c0d680a90b6a2e240cf8230835b336c1c480a9009616d41f5837b035a355c6a983df1a9d06b61bd808f0db6374c2c680ad008e33c466d858d0d1608cc25a842b03e5012e054804b0b7d025e0158be4809702a42c6804b012e0bdc0158b7d16e62e0c85b84b30eca1ddc7078576812f012c5c78cdb071233945e880a90b1a336c2e18cf1012e10ac26d86e30e9a3d3467990010286131c24c404b81521634056837b035a00ac0258be5005a09fa025c58d009506b66788cdb06f602a42e1858d026e023c36a86db0e96374c210842b035910865fe8d530d1239f46bf4401826e44e40a381ac874300ac5c383a1170508c666d82310cae2e3c126864d10410fe61fc8fee87330fec335437b846e1ce213fc3ff122e09fa19fc053079e00cc19f41d983b233da1b3c02b170106fe0df8223171d0d1601182fb8bba069a171c02b1abe32b42568996859b0ffc20b845f05c61d8a15fc58d08450ad66ad9039053f1b546d986dd09de38dc52a82b51ab5023611d826b01190a561298b5e85131ebc68b8b5c846308c411c8cb684d71b7420086d4846716d46c64223837e08cc65b41f399b611448d6417b805a3c0c0458133196502a6111817b03e634a40548677051214dc1354289815205ec0f98d291a6212e41118eb117c62db4653802f04d636b40e282fa84d70f9c33b8d3704d60a2454a422382f6198c0f9c0a906ce16cc1bd817b1d620f9c33b81f3068a09ac14a8223152a2e9a14aca951821088e054817b06f60f9c1b385b3147619dc0f9834504d60a7c1118294853f2a546cc426b87ce14d2111c5b3097e0ffc20a87650dae0f9c0f98eb12106338413582231a2509ae33b83e7068a014c1ee8439079e3ac402e826b057e0b3433887cf07310a56054836706f619dc1f385b3053d07ce2d98eb1097e07cc6d68b5d052a10845e441f38b660f9c21a8b4b174e07cc54a839711a910d67588435179230444968f02886b12fc2d982948843265c1fe8c12852b0ffc14a861886f70dec05483670b6605ec01a86770a6e14c4426802b0c3635a21bdc0a906ce16cc0bd867706f63bf425f843486f700ac5c18bf3196211e46ad436799ee05ee0bd8035015219dc1bd85370a0e169c29884210c8a0d9c4264421815219dc0bd85070b4e213c32b853b08423a5229dc0a90cee00d40bd85370a620dec28385a70056213430d8d1e8a0f33341bdc17b006a02a433b85a90a0e14dc1bd863f0c8a14c42a5805307ce) (q (ReplayFast.packedGroup 6 0x16c1fe80b103962d6487182610246420458b80890ec902c60c4811d1cea15ac0be85930ab2016c1fe80b1072a2c5a058c3a50642024c01280fd02b604e447287290332476405884c90cee16ec3f687eb0fce0b0c1b480c70e7e1c040a840b187761ec41d284e1138a10647ba876308c61d2c59190c502b604e447281ef09ee0664239815901ee0c1418484c9016216ec274854e8313016c5a9407196b62d64250807082fb016c5ae412382ca027400e816f0e4e471463585d9097904861ca8b26823b05e4015862d179d016e02d8fbc82030c3c7de40bb9f2e1b5c3b2867f0db61c2c36c87730a92009c096811d15ba12ec0748e6d14fe02ec71a845b03020bc41b484291f3d02ee121810080ab02ec02a838d0e9d015602a8f4916bd025e1fd84a1219d0156012805502423d7c834809716b2168c0ef8b52812f009402a85171c06056c0a18f5f20d22e045928097173d0486701815b02863d7c8348b83164e025c5d040558a2e380c0ad8e7f00aa00e47af8fb920d209940be8189024216e450a81f5042104860158027031a168c0918d67024230e2091c02b004e0fec82d812303d238fa0c6c02b1ac230ec6b683fb0cc9062601591c312461b5c3b2818911d635820c4d0b10bb505f60158e0302b63d7c8348d63187a247c44f40bb9ce602ea0bdc4eb09e208541f282fd21920914165801707720f7430186fc82ab2a4c64c414f82aa0f941ed814e82ab16dc1f288b10a1a0f6c21c84370b0637fc337820d09d2154208bcb5b022e2d4a08dc15f21821e6c066c1ef016213b412281090bde430205dc0cd01763d2458840bb823600947a480ba829f16dc1f287dd23110486090811c81e3168c21140bb80562c1c4cd84b301762c3c07885b707ca22c428687dd0b4e24f42c1848b231102ee2d191290eca1ddc37787670a921dcc0148a071402312472d80e708562bec0878135001607e405d90e9160a2bfc1568b15048a0d8c86d863f03fa2c3208ec4b90c8a14b4307411b9e922c4a066ce730199045e2db83e50a1a13c410a8550820308741f78e1281e3266c58787dd162903b61218b00819b2804099812915f9031608b8f2d1e1902b60948503022102ae138864b0c821712054c23f1659025e23184a107a101c68798f6f21ed016e36b8765113901462d18272808b15642c98e3c8007011400180970bf22d54022c0510006011404b862680a33334022c003012e02a402282bf0a950116001809719ca016c77e8003008a02a42c68cf103b201442da84c7026233e420185f71d261b7434284ef19ee050c8858dd880a3000c02881d919e20fac86484250152163467d828119ed0146001808500b63bf41f58045015206fc028817b0daa36cc5398cf902f61b7471281bf19e202a400185b519ee000c1f580350152163403884df079610941408cfa80e33afc67d405197fa2fe402885b502623a4c5ff8bb300db0ddc36a405b8006025c03685f900da016c00183eb2192109404b80c500da00ac001809719d201b402d8003012e142c078406d96aa06b4666405b8006025c03680ab0c3e02ac001806d012e016c05480710b1a00ac06640ab8006025c054858d00b61d24036860b005602ac25384231ab101b6001809700b602a4038806d16ca2e3c5bd8b8917162c245c883bb08be0632036c0a90006016c0388097010a01b468c8d291946348c6958d250ab200bc12090ab1fc901c61f5803501320134056406d800606fc02d809700da03b40bd86d512d601c2076c5eb17f501c62f68d8080db354c6558beb0d223c0a02dc003012e02a42c6806d0202016c03880ed16c501c602d81010152000c2da809707d601c202dc00300da025c080820f015216d402d817d0cc5016e2c6805a82032d540cf8d291946348c30e8d24819b2dfc5be8b0717060b345c2407180562e0c5a082350741016e17180ab005612e42508d6680a32ff45fc83df1801000e054858d008a000c02880cd1dfa170c0988101013216fc038805a820300ac5be8b07163a0ffc39a40cd80a2000c02280a90132163408080531d620f9c0f085bf019a0f742178b5709c6046c39a8b228237128420b87630ede433c08d873515f5046e0a78b16820301442fc800280a302a402885be818b00ac12c4051800602a42c680510846333a028c003018a02a42e18045013216340288071019a046c68383fb094e040208dc4230a1633f2066c3e700a60f746f58035019a06aa028c003005603140288a2509e90146001802b0152170c33b80990236436c02884af052e112a08dc0a9000600ac2c6820f0236356c4bd8d628237000c015850b19d1031602280a90b86016c06280030056347c3068d2080b7014c1e7805a818b000c0158b29015200d42c680c5009a086c123809f1c0a12bc3fd824f03122b7c82c40c5800600ac59480a90b1a031408d811d08960ffc51b411d995a270c5f6411b9fee046a062c02b041e046c06284a70155031601585db1ac102ae01589971921000e0018b5480b72a0c288857b07ce014c1ee83a9006a02640f084c7086e125c32880c500b6226418384a4800704740018eb11dfa354468c821b03b238141468c36800702a42df81550152170c08e8d191a46026400180710155000e08e81551a322a0c054857b1a52349c5ef85c30b1a328c0f08241098e436c24b86a71856) (ReplayFast.packedGroup 6 0x6740a1815f021e03ec2598bb482b313042598bba82a3015402480bb0b5601a411d892e80d32d5c024806900ab05640a880bb0092387c36b8765004e08ec02a85ab22ea10642598c0482b3054402480bb0b56387c36b87650832009c11d8f6307f643940ac8055075e05dc0be8e071b2105f605d80490b5615e40a84177a252366a0acc055017601242d58c5b20ce054602a8b5a818701540158cea80d307ec034409990d20bcc4324069817616ac0ac4055818605dc01582c90176012402a80c302ee138c0cf818b1fbe1d9c2a487651c1e1d8c2d5827707ca143471d88b1098a432401c842f1d52137c04c806902a205f41fa868d0ac101a60348afe81332c345a382f5172901560c68049005602ec2d58199033e06a41f283db107e026402a419f8092063413b817707ca030c1378823052a2c020ccc04904ee063405d83e511e6452a0bbc177031b00ac0618b528317012413b84a91c6605ee2da803e8187012405d8e1f0dae1d940614177809209dc3e8853e823b25dc28240bb805633b45668049017604745eb81770092343483f8b5c82ef0f941ed90c917ae06a41e68a3b02ee0154262417780762514689411d809209dc33e824702f60f9440c40bb80b205dc71d8049023a343405d89532085047681880b1023906263df8a5282f709dc33e82471b52089a0bbc0491f6e016413b837f1f9e397c1f285bf1b4a203c0fd8d0c82b312cc1b840bb896602ea091cf25030101562b4851f07ca22c428684f10a1210dc41e883b09a214043c7878709ce17942f485f10bc62104413866f1c923baa024c0550092333a08dca5f1585012602a8049158d03ae12180ea8093012408d805520d2152a08dc055009205642a58025029e05dc013811b180e4104640411b8246168c5e9811b18ad048e0918c0482ef00940a78177180e05ec05d833482f736640c4858d0b5a368486d817b0dc61b5c4418e8082f706644ca417799fe168c013895f17a5056602a804902b241a42fc4159804a012c585803b07fe053c5cb8e8b1731012602a80490a9501c60158b828093012402a8070823300f45af40719a02340c01e8c5700e2056481b859307fa009c67e84a7184a04648734159807a40c462b4071973600f459a9031206e2e545908465081a050c5ca859307fa01c47fa876b0ec613bc3b78282818f290c36c404980aa031c0244123804e410463f411b82ee3fca063cd0116ae009409180c717b20ff408d900b176d046e85687650dae3a040ac811b1225031e0638bd8824718b46814049809200ac5e7855b094e17e41cc81230732296c20a404980aa01246804159804e2f3487241238b1a009c47584a702450126012815907322d5c013818b0092164c0bd8d95197e129c74d418b97a62d5c0c4c02712bd05661cc8b5702b206242c9818a8313009c6a58d950486288a0accbe7073e3022093c61507c1048e709822f024504067c5810082471d9c2a487631b66009c7a9410192263a0205dc4a71b2501c625384e080ab01540388ac0812f4304091407180aa01c40158f4916c501c602a818900e204043e880591f6e10340a1809721de047204bc18d0996049c3b1876f012e10bc1f1857d0b02056401f4097812e31945b480bb1a6901c608087d1033e109c0388cd721b60712038c6070ece1dcc038419f824e1d9436b8fbd169d056633b83371b5610c2093d1292162056469a41018202049c1f281ab031a14e2093c10107ca406c217899d09ee01640cf81bf07fa049c8a2824f035a3f32093c1bb049e049c0d6c455035906ee6eb8143024e1d8c3b78a01012e231c5b441ad8eca1dac36b84ef1d022dbc70b8b6c833f0f944ce850f203601640ad8ee513ee332409c819f04da280a093c1272251040608081ad023b04ec3df80f3023906b602c90ef020206ae23584cb01e61fe407488fa8203071408085bf1a7201640ad8ee50356109c4fb8cc9140607bc0dd826d059e27540f181ad19ae18ec3e785210bf6115a0d5c15b00b23b942df8d39007e19dc25c86450392195c09c81ab0a32172c2eb41c98cee13244b141c588aa28020dfc395186106ee1158e5e82032db469d81011a6d06b62638378835701641f1819f9bd6041a0ccc24f1905063625d89ee8313015431a417d87fe11fc250845f02a245040acc58d0b4e00fa0a8cdb30ede3724243824f2245049e2c681c5007d04861be908880b71b5c37c91191f29015602a805a816305b4206409b82da2dd408340898c7e16e4193405b9e922a6202ac0550112016c012809b00b60224058838d081a22743b286f906e5047607387f08163009402d80890162132c23880f301ce1fe2058d0311d6a0b442b490371f6e016408e843d0bba37ac12783fd016204844ce84f71c2e13bc605411d80b2406c1f183e50a3225c42ee80b3078a008a058d031081a050c1fe842f023a04cc0588fcc82430b3c1e283c3004643840d3411da06e0482058c7650ec61b5c3b78e81012e2e8204dc09b024e280204dd03700b243ec18c8eb50756236409f80b110021ffc168832506460ca43fe809b10120ae40e481f70cb102267a4808881ef164c27f40c7876e2efa044ce73160101c621580e721d1016e044811d02fa164c2ac805b007a1d3c5a9804100e2438c12782c709f62d6a058c395184102260c4811d0ad60eec0be85930ab2)))) (q (q (ReplayFast.packedGroup 6 0xffc8058004803700ac28f800900920414003801b006a084c13d804304c6097c298830b144a45aa00dc0050056470c1ff8200801300140248075000e00241f380531b5a01741ee8a830a22006c0348fff001e02245f48bbd00e212ec02a408980d200140248007001236b41f3805d00a60f745418511001e006c1ff8cdf00e301240038dad03d6316a034c5a30036108c002401b8092001c0048dad19fe014466e80490012014c1f3800707ba01745418511001e001412183ff0b460ccc62b400f80a60f9c01a8dbd1d96069c0a84009800a012403a8007001e00ac004801b17ca2fc45e684f90e9e261c0f5805587de087200dc00900560124003805500d2350427c801a80d3012400283ff001200ac007800703d61d3c27c8cea80ab0014004802b001e001c60c824b00aa169c66c800507fe001c02481eb0a5e1d3c27c8d6d01ee3582004c02b009201d40048bce80ab3064125881f0b72195c5a48820801f00ac0248075179e001400787f70e9d01460288048801f0124007805180ea2f4a025c5b91ef1003e024800709f200ac67580098b460014015800e800b01240828007001200140a78070800b001c024800500122e6403a8b11020a17e41f3805307ba2a0c2888153167243543b1876708121dcc5d08437031e273430b909b175e16e41d38651064d00c607b83a50bbe131c1b640098092001c0048105009500260248005020a001c00480550062084c5ab805113920d9c1f3805307ba3b7c54180cf0a2202242c6806914520e9c1318581136a0c243f986c10ca210dc26540898092084c03a800506ce3b7c06e805307ce0f742178b0f07fe2cdc1908277082a1d943b3876d0eee1bbc3b9870d0fa610ac859818708b23d1405c814b01fd014602480751602168c1ff8049001201540188051082a014c1f383dd04263b7c06e842f01522d5a028c3ff16ae002402a80070e9e429c01587650ece1db43bb87730e1a04a421580e5031e061c7a281b50c2e0e140448b868063012400480350bf2014c5418b571e72008c0528b5b0092015403a8b0107fe168c20787650dde2cec0188b2a801301240028105000e00d40048213048a09ec02180e104c6097c185916b0b8e173c4df85971392276432a842b0c8a186c4ac4009809200140828007006a00241f3805300ba0f747658127150636c4084852880130024024807516022d6c2d18b5905222d4a004cb5716b6012403a8b010b4600141d283ff0966103c3b3877308561cd458b81390262057c0048b60800b0124002821302a601d402a805117322c4403883e700a60f7476f842f01ba02a485b4051809200140a9801b02a601240028055042601d45ab85f907ce014c1ee8edf085e03740288b05165e4354054c7670ee641aa028c04900ea054c5ab80551656193409780a9161e03b402840a98092054c0028b57165617e41f383cd00aa0ffc097864d000e012485381b50eca10943bb8e0f2096137c2af85a3022d00165ae800700920414002804b829e17e2002cb510092054c02a8b57000e001402983e707ba00d45418f3907b20364082864d165604bc05483e700a6049c2dc87db13f246843e68edf0612050443f804a8153195c26789408097326459b842b056203940564005809201d43a7804b000a00ac5838b8116820ffc2d180a8800b2cfc0028b7282a7012401a85f907ce014c1f98ecb07ba2a0c79c8151804606c41ec40fb842613e42dc90db0762131c7518493040e097c6d8918e81ef16e41d88669098e0642034c5a30b4e2eaa021c5b90535003e66c82431489001e015806919ce00ac0348cef005601a40038049001e01d402183fd0006261c826404589e22492021c59f0b263482007c06916a5001e03480070a9500265198192800f01a40158cef005601a4676802b00d2001c07b8b06800f12cc03481510e9e01240018035208a1d943b5876309de05dc0be822f000e03ec004802b19b201145a940098092084c6d980870b2615641fe827b21b2093c2de8dd91ff63fe433b800f008600241ba87b102a611843ec4007a08a1d8c6d987650dae164c0158463223e002400387e10fbe3b6c4e585bd098e2dfa0bed0450eca383c015874f00921d641c891710c9a03ec66c84df042606a413b83a5048a09ec1168209102e202c13a881d0a4a075c1b281fe81f71b5c01580fb192105de82287631b661d94707859307fa01240828dc707d6087c01c8dc9049e46540bb8759041608bc26f829305fa39c20bbc02b209a2e1a0a8c15100d219e20a8c1510b2601a40bc4159870a0e6c1d686ca82a301a41fe84bb209a17e207dcced1f5a2d4a034c06900920f9c0298127006a000c6e381051d323a5416d8a831dae1c84626904a80d301a407d804900a60f9c01a8a830a660f7207dc4d70091030e78a802281772a0c79c8053006a008c05283e7043e3aec722406b8cee00fa02ac4b300a901a602483e700a60f7421c80351c5901562608b348093012402a86328093012403480bb047636e402480bb0b5631ba034ca9900ab0124015806b018601a402a907f179d030e03580490176030c0fd806904760a8c816406b809201540fd80bb0382015402480bb0b5601ac0a884e312a6104a035c04902a201540fd80bb0b5601a411d8e1f0e0a31c483f85d50db20e141f7849d0a9201ac06e81590336) (q (ReplayFast.packedGroup 6 0x22425b811704ae0fac2788e23084a084c0a38045002e006a0a3c22f048a4224151822d0db5045e12b8089042600cc034823d0ad215640cc858f1c7a0a8c12280e51f7a10ac36a865b0e960ab4837905513fe2a0c0ce402f84ba02a40cc825700d208f42058559059602240968df321121b7436a86d90db638943898db30de21c2c8938117005e077c0c885bb03c212dc10f8277004a0fac01a8159096e03942168147030202940058143020e04346e4834d22d9051e15182f1028e08fa12ec069047a049417a811684ab218443384cf0d5e218a11ec01300e108b66e98110838b08a40e541b78f46374c00341ab885608a4796847c826b04d406e417d8452077a009c1750126004a058d11d0961025e0588096824f0eec12e40dd80523df2066c0330a61030616c81b6812b24cc2958936802701a40098094815b08ec12b409588160b34041406d81ce090c808401f805a01b2009c01f00d2004c04a82f9011102561f9819c803f01a400980950112007c060409580d2004c0668199079a0fb401b840b010e41bc3a887550f021bac0938095015a09ac1268eed08660a2c22f849f0ae2121a056c0470816021c2ac88c901b9025604a80ad04d5025683787550dd61d4c27784fb008e102c2ac858f1d9a15cc10784850129049e1e683ed006e11fc09380dd057609aa06ed06f0ea613bc3a68e0f09f60f3413b840b0ad215644ba858f1d9a037412a857308c20a8c12283a5045a24844a385bd0cee198470682c2824f41bc3aa86d3008e040e6248150819b0664837874d0dae033412b40dd8ab2163c1218724819b25d4127827b01d60a8a055c42b096a191405540bd819a4302055c46304523cb423a408d909a17cc427406d8262049c162808d04d5004e03880690026000c0368fbd0daa36cc04183f7033d020e00180a880db041411586e102a1004e13b802500d200b41798117011201b40338321085604cc0be8257035602a412080e70ed2004c4a486d903be066c3788f1b2181019e215813305460bdc11e82b10dba1b644a4873b0de20bc403380bd01ce0714052826b040219340af84d5068501b60438083043e0fac01a8e951276078412b819d1d3209048618e9300da077a041c42b05ee1b6437882f101ba0fac04140138ab210ac205822908c61bb437886f505be040c0098779077e0ef41b780ab08f50be615d80a8823f041415d811e85e70bcc03442f785c6210c15142f3822e0bcc0cc813305eb1f0412b42f3843a18a410a42f185c6295c15142cd81ce0b341af42ed8486024211fc23f00950016002832e84f3001413c42e3800a1142167c00521e10b3600285f683b700140ed4115800a0452165c00521310b260029102858f00144fd42c5800a261215fc0051b150ae60028d86856b00144fe42af800a29da152c00514d10a8e0028cda853f00144d9429d800a2e4214dc005136d0a5e0028b8e852b00145334293800a298a148c005142d0a360028a188513001454f4283800a2cca13fc005163d09d60028b9284e700145044271800a3612135c00515d1096e0028cb684b300146a94257800a33da126c0051afd08d60028c78846700146944231800a34aa115c0051a45089e0028a46844700145c4421d800a35da10dc00514c908560028d74842300146bd420f800a35ca105c0051715081e0028c748403001457241ff800a36020fec00515d507e60028d7883ef00146c741f3800a34920f7c00518c107ae0028c4283d3001463d41e3800a31ca0f0c0051459077e0028c2283b3001462241d7800a311a0eac005183d072e0028c408393001461f41c5800a2ac20e0c005186d06fe0028c2a8377001469341b5800a35f20d8c00518ed06b60028d8883570014513419f800a33320cec00519c9066e0028cf28333001467a4191800a33ea0c6c00517a1062e0028cf882fb00145154179800a35520bbc0051aa1058e0028b7a82ab00146a74153800a355a0a8c00515c504c60028ad0824f00144c44121800a328a08fc0051571045e0028c92820b001465940ff800a2d0a078c005197103b60028b64819f00145c640b5800a26e2056c041150d02a60028ac4811300146784071800a3152034c00516a90156136810c80a30374021404b81ca02d2003c42b02c500160038f49000a152a024ca83006a014c1f385e0805722642e1400982da0be42ff40078bf20016024800500061622002c0051e9200240248075180e00141ff84d30092001c007800902f1006e156886b1e210026004801b009201d4003802b1b5a2f52018c5b9074a177c1c780310ca621e2015c04900ea047c004c04900a20fcc0048051048a012c002802b0036001c0248ceb09f20fac86480450e9e1094156829c80a3012c002801b0092001c01a805100a636b40078c99150600bc7d68f390db21bc401180a5085a316a028c04b00a21d3c002802b23860482028c005000e012c00d804909f20552025c01b0092001c2a58dad19fd003e1f3805300ba0f745418511001d006e025801b00a1012e0788004808705148b0401b800a168c211801b0092001c541805307ce1444002805d07ba003c3fb8c568037006c2d18009000a012408280070086012c833874e80970914109851f00ea00d413d804b04c6097c298830b13c245aa021c01b000a012403a802b13762f0a00dc01b0e9e) (ReplayFast.packedGroup 6 0x3edc1278ddd050a0a1c84281ed023a15d4203836b0cc238347da400f804e003a005c00b024208cc120842b0266252474981f30db21bc411480dd207a06fa005c02700160afc0788e1f03e2039c21581331d55002e005815b04ae007c1278dd70089007e11d8e1f0dba38946e086d90de213bc71b8559004e165472086450c82192c7708ddd050e421414281ed03e20474148828d0aea101c215813301ba0dac33080a71d21002e77080530b0a07640ea859508ed001e0238089031600dc00180ed04ae0a2415189ed0f46374c5fa87a10de215243ce87710b2a08e4326817502fa056c14d829f05c6039c2158029000e007c09a847b093a12d410580a50016029c1f789e3021a19741868dd900760d0201bc2a3000601840fe8231057e387c01b86d90de210ac4858ee1045204d40ff817900aa075a030c2a300c202fc119842b01d60c4432686d91292005c37881f3093a08a409a8165037e029478e89e280c30a8c09b800306f6018413585590c9a16540cb406192461b7436c8e250de227b401b842b12923b841148135049a09640ec8055814a05947db8ea500a9011e0238223053a03b400182a3052e03fc14489ed01ce10ac3d086f105e1011e1518003126200b41718061008e019c0784061805a08ac0a8810504f202440f880e70dba1b6438985490de20184031404785c600b449882a30006024436e8e25008e27b40338120808f00b4033825a808b3b840ce404387d6432201dcdef00c500060008044803f10ac30240118cee05ea007c2d703b1000612b800100d2030c01d8e15012608aa000c00f0172000413b84f90022010c034801f008d014e2c281c0803f009c000815f21b61e6c00f82a305c6090c17686d90a9201b43268c17002e12d40a9401f8002009c02990c1003e029436c85490de201b407381330ded01b601d8102808702dc00040318c8a12d400bc133085628f4749400f8172003c00b8069006206642e1808d0456010c66b40318002436c0234017801e00ec03481010062005c10a81ad1f7a191425a8250802f02e4000815f0f36003c02f8017023e014c03682a280a7057c13b8025017900c6007803b0172000486d8100801f0004041800f00d202a40cc80b9006a0004018806f00a6031c1514053800203840298215035a07ac32284b508c62b62070c277004a08bc16580e103c2084c13d830b04be098c8b5406f800202e4018806f05460664063c24300a70224029819080df057c3cd803504ee00941d290c10272042400e8021015e034c0c98e991cf2070c24d806f2342079c2bd8298806309dc01280f7006203ec125400f8002020c000800f0151014e21580528187020c00040bf800604c205dc003159102e60cd8089121601a205bc4f90151024e01380c7207102360138e1f03f60cea029c5a10501011e01d810080030004038400d825a004a000c04504ae011c000800d0b12014a043c7f500b708ec034405381120674034823b00b5014626587f9009712ac25b820e8003066c000810b0445011e054902500d1010e32285a10c36023200ac42b0252039400a400d801a01a200ad1b71d5e3d12009c747011d0046012814e801b095c044800d035204b425b80e51c5e10ac32d86db0e16374c0c38181000e3d1423e82e90702052c395400d833e045c016802500a600440098015005a049408281c9042a0a4c14a8a83011609040a284e501ca13dc36e86d50db21b6c56e86431c4a1c4c00686f10e160fd42338469009606cc021856503420acc261864e8027009408b80530022017c00980b7012607940ea812b0482016a009c02d1f2a1b546d78035022100460168013002202ec00ac1551e120722008c21f0a3e00b402f8087096e04b47ca813b0daa1b6436d8db30de21c2c6e980511b5a16dc04983bb080a011c0f286b5002a052416381d501ca10ac2168241030e11f4008827d12da15744424093896e0a3c0e04051802601440eb40538112045c049805f00a602dc165819d00b6051a05bc02d1f2a1b6c6e986d90ee61bc436a874b025a12dc00982b901e205e4072842b016e02e412084e51e8a117400882b31fa6080c4b64053805a3e5436c86f1025a00d41f38053150602fc02e8511034e2dd401140bfa0ca030a049c093011102ee0a781f88127087c1f5802d1f2a1b5436d8db31ba602fc15180bb012616dc0ce8f4d0d6a050c1278147029a034c3ed8494829b041c086899114c1051e0168f950daa1dbc0a6819a81273e5436d8dd30e161b6437886d51b6604b4009817901ca10ac2168f4d0d6a3d140528143049e07dc0838093233502ee0168f950db21bc409680ba80b704b484481610daa050c3a587cb20023cf42674051828a004c25b81e500b605e438480511dbd04ae0e0891d039504460298a831e72008c05282eb03bd02fe09584b7065a02fc0884117a04a02a2049c42d014a013e25b814103020d3486640458026062a00fc2cb1245005e3b487a505dd0006215812901ca1b9c00080e51cc5004e00b81170ad2024c1298159002e011408b801f04a6024c009856907d6013c0a3414d829a42ea0acc5bf090215a42cc414784de19f4391401f803e0a2208bc017033d00be1c5802e82170494717814d02161b6a00bc017008b01a4812823c805f03a425b8df08037130c25b8210802f00bc0548069047a))) (q (q (ReplayFast.packedGroup 6 0xcc4291818e8053022403080750006095c02a805b0052012401d806303c2018403a80430b8601ac02e80050cbe00d4001804d07a6445403984cb08820f0c03b86a90af61a9433388cd08de0e4c058407787864454021807700323ba417f824906b20d4435e4077a066445402180350046454c28e81a305ce01dc17f86ad0c42178c31e83c3062a074a03bd1530786233412483a30c0101ce4fa806080c701ac02e8061007601240218005006a01d4001804d00c619dc01f866918ba160c2ee915307ae0024059406f81da016c14b406380d6018403a8003099e01bc01f818500c60f0c4ae406f80c201d4001806b099e00ec24980490cbe00140269111222a00d41e1806f034a137428981d122a2073a037c0610cbe012401d806b078601d400184cf092600140269111222a01740218c5d0cde01bc2e6843f0012230c28e80cd0a4101be02180350c4a1954290846f0a3a0cc449f82491dd101ae01a83cb00ba018401d80490086001432f80750006013403585c300de078403980a31416162c220807b0cce05cc81984ec80e7012401d806100ea000c002804300ba00d41e5806b03c201bc026808d0cbe09a488a842b012a233a037c06100ea00d41e58003009a07746fd911700fd01ae026808d0cbe00d47f68073222a01fc88b84fc80bb3ac4030405580aa018201dc0010075012600080610cbe00d4026803b00ee0f2c0248de900d601f2024c001006a01dc0308075007619f412383cb010e01bc32f804d011a0244041858b0b0e012438c904702e201742e1848d214a3ccc22783011131020e0008061006a00ec03b8091009a0f2c046815d00ea19f41238005000610fc22480930106132a048c04d00ea099c6e2408d806a25bc2fa887900fd01de037800500c20f9c03b816d011901de000806100ea000c002803b0cfa091c1f38035009a29ec03b80908127024c42f890508a623f2049c09310ba11344804093888e111443240918f7e04ec4498891088e111442a91a9112d021e000806f000a00ec04383eb07ce023424784910cd2018403a8003048e19f40488047003612d40f14091920623fc223844510c2378c484408d80c201d400184cb0882091c33e819d00e2066c0258f36810f000403080350076184432f8de88107018403a80031416445c3a0407781a60d1421f406f9c0a0182035c5451fd90016030816f00c2001406582e105a200d403a80030092132c035879900de151c74e822480df018401a80cb1e2501ae17080d905f610ea002c001007600140b78060800b0184065806b00c201d4001804305c20b4401a804d05fe18ac3e785cd0b92172c2798677079600fc1f3851b06061aa421d858b00de036c0b4813b20a60304002406f809a034404e406b80c201d400184cb00de00d403b83cb07ce032c3cc82dd00c2013403a80d70876028c2ec857f00d619d203bc0610cbe0b9401a808c80df018403a8003008601bc0b480af2212041c0a081c706961af40c285c3083600fa037c06100ea000c02182dd05a201bc1d98249022a0c6409e8005010e170c15e86bc80df018403a800300860b9416e865f006a01bc3df813b01060c7c31c83d5007e170c35e834700ee02361e18de880ef018401a83cb039a0f9c03b81af0f31020e17082dd00c200d403a804d0106027c4ed80cb01aa06e403c408386ba020c1b0408782ce00fa041c06100ea000c15586b100d501be060806080db09a4570406780c609c42d481ba80c716bc2d0823280c300040c6405380a607e202ac075033d004e7cb86db0e16004a029c0010ad200ea028c21d0476088a027c5590315011e00d81e880770634003c0070111002e2328126800f001c005804f008e0a8401d80271f2e1b642a48a7d02f200f412c404f8506046414b404780b2001c02384b7025a0144072804e808f011c003405180ea09ac01e81fc809f3e5c36d870b0245011e0058070807701d408d40378856039401684b70189004e25b8dba801701d40058037206e04e439480690266004a01bc075006e40c403480a9031602140ef8257033a118c1148e110dd900de03a8037051209fc0ed85fd041500de03a80a9026602141678037007609340bb81c50dda38440ff403b88563f1428a877905aa070201bc2cf081a050c2e981de80170b8c005803721c6390c130801d012d00de81b803680170b8c151813f00d201d4005816502de0654054849d098e077c0c886490355002e005803780ea004e054819b11ce0672005d031081a050c167819b0c62077a003c089033e062c0038069001601c4014825701ca04a402d8595096e01340168e0b1216004c36c86db02861bc4385842d014a041c086804f033600dc3d6911704d900a603881df096e118c7f180688017002c079807101ca00a412b403790c2218c12a84cf099616fc35b86ab0d6611fc28f809910b500a60c480510e52021c00fc34d0e4e04ea005c00b01da002c1518283096e0a5c14e81b713d9002e0a0800b03de00b425b8e2f12163f8c36c81f308c61bc404d81be80170a8c11b82c9011e1b6c3858071096e441a003c08900d2001c00180a9033e002c15f8e1f085604cc48586d903fe1bc411480dd207a075a005c00b0352009c190817504ae15642ca823b1c82192c3208645008a08ec70f86dd1c4a37042778e370ab2009c2ca8e41079a) (ReplayFast.packedGroup 6 0x1c11789230db6374c63380310499006e00f80630c8a002e485824c800f0004012822f0cee001c264800f003e00a2003c025045e009c003801f006e003401d8039007a0084033801b003a00d40198df70016010201bc001040e01ac4a481e2800f0004012822f000e003c014c037004201ac0f18a0f1829001e01486771c6619dc01a8007005a017402f801a800f019c0008677116e006400383550692258c031803f00dd001e0008019000e01ac037c13303c5019e01a80251bee009c02c85a9055e013c00d803300950196024873304b1007e007801e80c7088c3228296801702d4157800b0569017e02f805680ab004c03840338066019402a4047808e019a02ac06300a901b6012802080d700041414067860203e202bc0570151015602a80a880cb03bc0544063842e02a2030c2210151017e10c80a880bb0fac0544035806a02a2019c0330151009601280a8803f007c0a0405180a2396a02dc647004d01662ce802680af009403e4055804a01e2006c00f001901460fd8026809f000411a40238cee00b4719804d120d001e0118060800b001c002401f803e0182008c0070021013600380668097386403040498fa20182023c0070555010e00388c080833b54030403fa1fa018201ecfb900c100e653d8060806f1ca4030402d800e170a015c0070b8100a60038248804f001c0cf4025809a0182010c09d00c100760ad80608037001c123400b80c208ec73d81431c0a027405080a90072093c01040078016001c009c00f0335001e038800700c2095c01e818a800f001c0ce806100ea02a4074806904ae0994013801d0226022c36d870b0fa2375c0a18013030205fc24e83850096006c01285b9155e19a4014887713d628a4082400780c201a403a80a9000e00aa005c02d033a018401b801d00d2095c04280750152013c005403780c2380c0a1802d003a119403a80a9033a0f4424f8088805b0184834803a805301840348075131e02a200ec1df000f01a4030803b058201840038075015201c439b819c800f018401d8265000e01d405480591bae1eb40a1802900c2001c266807501e600740384029830a009c087808b0db61c2c6e98029043a41d411a4029830a36ec0f482071e16078a00ec00703220394261801c804b085406780290361001e0308277004a00ec2dc826503ea00fc003802d099601d473f90691c0629ec0208f3502d6010c01b4045881a0182021c20d1c420c1c154400780c2056c70180068083018402b8dec807f018416882dd02d2277a01bc06114ea277a004c00f0276000c01689f100c1000e030800f001200b40b680a104d20014001803702de1c9c2068729087e0fb42ec8819069a0c6a01bc05f000201c2001c061005a003c0b680a1000a00243cd82a70fa2034c221810d006e00fc26789e3040a0cac00180a9002e206c25a8046807f0184311816f1e5500de030800f02da028400487d101a6110c086803f006e278c26785b50d7626440a0403f869e1d7a01bc061001e002401687d101a6110c0b6810d01420014133848b040a15fc2c080370a9a15541e383c909e21364064844e806f0fac1e080f3089d00b6030800702da380a015c041020100a609680128047056c06f401d824a2162007c0610076390c02c801d1ebe3bf470380a9001e3ee404b400f800a005c007804504fe02ac13a4017802e088a010c02712461b7436c8e370a920a1c7328064801f003c14b40199226076a00bc73302a90016002806e801b02ec0068200802b017c079400d80ea0182000c0a900d2022402a8125002a1b6c6e9870b0db21bc40168003189a006407e8061006a109402682571da208ec07284b7085a196c0068187002e0294053814306d2000401180a10e063d3c39681a90701006602a81750f7e01840018425009a039401680150db21bc478681d9039208ec25b8f25001900560478fbd00a10016056819e800300040ab40038092010c0cc80350052137c1e583e700760124021800500c2197c03a8003009a00841118283016a03b414b81630b4a12dc01b802b222a04a421580e5002a09d401f805b0032268c02e813b069a04340b684cb0882253c105405d9166149c35988ae80b706f415b835701ea215a01fd1150412453c0e6403780c201d400182a3049204bc0368036804300d401484df07960f9c01d804900860014030865f00ea000c04480210546092468b813700da00dc2e385cf055e09cc11382d30cb219341c388f0806f44540e681cf05fe0cc40a085268043018403a800300e201840028049008600ec01484df006a0f2c01581e1004100ae1f38035009a0b6c19e83d304d20e0c2c589a315ce146a010c089006a00a426f83cb07ce00ec0248043000a018432f807504ae00dc010805b033d00860308075033e00d402480610cbe001488a812d07960f9c01d804300ea000c0268183011e1b643b9802b127e00840d281a305ce0adc0e6835306b60d34086816d007e132c22085c320660174354862112d1017605886670d7900ae88a806100ea000c026805d004607440e780d305fe0d641a880090a4e0204265802a806f018403a8003027600dc02d8062806f00dc0df4063a22a04b404786d90db61dcc385805d025a0184026807503a2073c17f835906a20adc29380811e5615ec2e180a30d7a050c24e907280bb)) (q (ReplayFast.packedGroup 3 0x3c49186d90a92242c02881b4800f001c01386770016086c152821d044608ec009800f002e132401a80530046012c02e806100ad005e005821d004e088c11d8043000e19dc40f80170055004e005821d004e088c11d80070cee078c000838b01c6205c02387f48017009c00982970016013c01782348017004c14b800f0015004e0098071004e060c03440138c8a001400984a308be2b6403440078112001c0138069005e19dc0038069003e006c0108807005a00ac117888b0db6374c04480651e160152010c00700d208bc0138059009a16a4032401f80d204cc0444017805a012400b401b811201a400d801f021e) (ReplayFast.packedGroup 2 0x5000205d401d80e9002a02e4004800300321fc2002c069000e01c40078005001600ec008890b1a15002e003800f0422004401d400580e20014005821d042a0034022815500b601b2006c00f041e050c00e8e7b0391002e038800b12160032005c071000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23805 : (runProg 6 (evenMask 217) (s23805,get4 s23805 0) p23805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h72 h74 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4757 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1012,(R Z6282 u118 118),Z1012,Z1012⟩,⟨(R u37 Z1969 37),(R Z7151 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z192 u72 72),Z5082,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1214,(R Z6654 u110 110),Z1214,Z1214⟩,⟨Z2389,(R (R Z7476 u110 110) u118 118),Z2389,Z2389⟩,Z3269⟩,⟨⟨Z642,Z5478,Z642,Z642⟩,⟨(R u91 Z1426 91),(R (R (R Z6888 u21 21) u70 70) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2615,(R (R (R (R Z7620 u21 21) u85 85) u110 110) u118 118),Z2615,Z2615⟩,Z3460⟩,⟨⟨(R Z799 u8 8),Z5982,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R Z7005 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2850,(R Z7810 u104 104),Z2850,Z2850⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4811 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R (R Z6408 u21 21) u85 85),Z1035,Z1035⟩,⟨(R u121 Z2106 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3091⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5127,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6725 u70 70) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2437,Z7503,Z2437,Z2437⟩,Z3290⟩,⟨⟨Z680,(R Z5712 u36 36),Z680,Z680⟩,⟨Z1500,(R (R Z6926 u70 70) u110 110),Z1500,Z1500⟩,⟨Z2648,(R Z7657 u118 118),Z2648,Z2648⟩,Z3543⟩,⟨⟨(R u1 Z840 1),(R (R (R Z6049 u21 21) u70 70) u85 85),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1644,(R (R Z7028 u70 70) u118 118),Z1644,Z1644⟩,⟨Z2870,(R (R Z7841 u110 110) u118 118),Z2870,Z2870⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z6444 u21 21) u85 85),Z1114,Z1114⟩,⟨(R Z2221 u108 108),(R Z7372 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3166⟩,⟨⟨(R u27 Z518 27),Z5181,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1358 u74 74),(R (R Z6806 u21 21) u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2453 44),(R Z7558 u118 118),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3315⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R Z5772 u36 36),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨Z1524,(R Z6950 u70 70),Z1524,Z1524⟩,⟨Z2680,Z7701,Z2680,Z2680⟩,Z3615⟩,⟨⟨Z921,(R Z6081 u70 70),Z921,Z921⟩,⟨(R u102 (R u98 Z1749 98) 102),Z7083,(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,(R (R Z2909 u104 104) u118 118),Z3861⟩⟩,⟨⟨⟨Z149,Z4959,Z149,Z149⟩,⟨Z1182,Z6598,Z1182,Z1182⟩,⟨(R u37 Z2284 37),(R Z7426 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3234⟩,⟨⟨(R u44 Z574 44),Z5409,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1390 91),Z6855,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2542,(R (R (R Z7585 u21 21) u85 85) u118 118),Z2542,Z2542⟩,Z3382⟩,⟨⟨Z755,Z5847,Z755,Z755⟩,⟨Z1551,(R (R (R Z6970 u21 21) u70 70) u85 85),Z1551,Z1551⟩,⟨(R Z2776 u38 38),Z7787,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3670⟩,⟨⟨(R u91 Z977 91),(R (R Z6120 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1815 u97 97),(R Z7112 u110 110),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2944 121),(R (R Z4035 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4766 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R Z6320 u104 104),Z1018,Z1018⟩,⟨(R u37 Z1973 37),(R Z7161 u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5089,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1227 u8 8),(R (R Z6664 u110 110) u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2404,Z7482,Z2404,Z2404⟩,Z3273⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5491,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z6893 u70 70) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2621,(R (R Z7625 u21 21) u85 85),Z2621,Z2621⟩,Z3470⟩,⟨⟨Z804,(R Z5999 u104 104),Z804,Z804⟩,⟨Z1621,(R (R (R Z7010 u70 70) u104 104) u110 110),Z1621,Z1621⟩,⟨(R Z2857 u103 103),(R Z7814 u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3774⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4838 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1039,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1039,Z1039⟩,⟨(R u44 Z2129 44),(R (R (R Z7329 u21 21) u85 85) u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5153 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6729 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2441 44),(R Z7519 u118 118),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3295⟩,⟨⟨(R u10 Z684 10),Z5735,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1504,(R Z6932 u70 70),Z1504,Z1504⟩,⟨Z2654,(R (R Z7664 u104 104) u118 118),Z2654,Z2654⟩,Z3551⟩,⟨⟨Z883,(R Z6055 u70 70),Z883,Z883⟩,⟨Z1648,(R Z7032 u70 70),Z1648,Z1648⟩,Z2874,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4888 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6484 u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2229 44),(R Z7376 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3174⟩,⟨⟨(R u91 Z541 91),Z5190,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R Z7567 u21 21) u85 85),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3339⟩,⟨⟨Z729,(R Z5780 u36 36),Z729,Z729⟩,⟨Z1528,(R Z6955 u70 70),Z1528,Z1528⟩,⟨Z2690,(R (R Z7720 u110 110) u118 118),Z2690,Z2690⟩,Z3620⟩,⟨⟨Z926,(R Z6088 u70 70),Z926,Z926⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z7092 u118 118),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,(R u121 Z2931 121),Z3873⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4965,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1194,(R (R Z6608 u104 104) u110 110),Z1194,Z1194⟩,⟨(R u37 Z2296 37),(R Z7438 u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3245⟩,⟨⟨(R u44 Z583 44),Z5441,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1395 27),(R (R Z6860 u104 104) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z2570 98),(R (R Z7600 u21 21) u85 85),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3388⟩,⟨⟨Z761,Z5854,Z761,Z761⟩,⟨(R u27 Z1559 27),(R Z6977 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2806,(R Z7791 u118 118),Z2806,Z2806⟩,Z3692⟩,⟨⟨Z989,(R Z6139 u104 104),Z989,Z989⟩,⟨Z1854,Z7124,Z1854,Z1854⟩,(R u57 Z2948 57),Z4341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4797 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z6353,Z1026,Z1026⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7167 u118 118),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z272 u38 38),Z5093,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1240,(R Z6692 u118 118),Z1240,Z1240⟩,⟨Z2427,(R (R Z7492 u21 21) u85 85),Z2427,Z2427⟩,Z3278⟩,⟨⟨(R u10 Z672 10),Z5504,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1469 u21 21),(R (R Z6898 u70 70) u118 118),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2632,(R (R Z7629 u21 21) u85 85),Z2632,Z2632⟩,Z3491⟩,⟨⟨Z822,Z6014,Z822,Z822⟩,⟨Z1630,(R (R Z7014 u70 70) u104 104),Z1630,Z1630⟩,⟨Z2861,(R Z7833 u110 110),Z2861,Z2861⟩,Z3787⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4855 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1106,(R (R (R Z6428 u21 21) u85 85) u110 110),Z1106,Z1106⟩,⟨(R u44 Z2172 44),Z7341,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z450 65),Z5159,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u10 Z1324 10),(R Z6771 u104 104),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2445,(R Z7536 u118 118),Z2445,Z2445⟩,Z3305⟩,⟨⟨(R u10 Z688 10),Z5750,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1511,(R Z6937 u70 70),Z1511,Z1511⟩,⟨Z2662,(R (R Z7675 u110 110) u118 118),Z2662,Z2662⟩,Z3575⟩,⟨⟨Z906,(R Z6068 u70 70),Z906,Z906⟩,⟨Z1652,(R Z7036 u70 70),Z1652,Z1652⟩,Z2878,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4900 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,(R Z6571 u104 104),Z1156,Z1156⟩,⟨(R u44 Z2236 44),Z7407,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3188⟩,⟨⟨(R u91 Z550 91),(R Z5376 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R Z6821 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),(R (R Z7573 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩,⟨⟨Z745,Z5793,Z745,Z745⟩,⟨Z1537,(R (R (R Z6960 u21 21) u70 70) u85 85),Z1537,Z1537⟩,⟨Z2696,(R Z7771 u104 104),Z2696,Z2696⟩,Z3647⟩,⟨⟨Z933,(R Z6094 u70 70),Z933,Z933⟩,⟨(R Z1787 u36 36),(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2936 121),Z3881⟩⟩,⟨⟨⟨Z181,(R Z5019 u36 36),Z181,Z181⟩,⟨(R Z1198 u85 85),(R (R Z6617 u104 104) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2345,Z7459,Z2345,Z2345⟩,Z3257⟩,⟨⟨(R Z612 u74 74),Z5462,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1399 27),(R (R Z6871 u110 110) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u98 Z2583 98),(R (R (R (R Z7606 u21 21) u85 85) u104 104) u110 110),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3415⟩,⟨⟨Z770,Z5870,Z770,Z770⟩,⟨(R u27 Z1570 27),(R Z6981 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2821,(R Z7795 u118 118),Z2821,Z2821⟩,Z3703⟩,⟨⟨Z1001,Z6238,Z1001,Z1001⟩,⟨(R u37 Z1880 37),Z7141,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2955 57),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R Z6371 u104 104),Z1031,Z1031⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7299 u104 104),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z324 u8 8),Z5100,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1252 u72 72),(R (R (R Z6718 u21 21) u70 70) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2433 u103 103),(R (R Z7497 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3283⟩,⟨⟨(R u10 Z676 10),(R Z5547 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1494 u85 85),(R Z6920 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2642,(R Z7652 u104 104),Z2642,Z2642⟩,Z3515⟩,⟨⟨(R Z827 u72 72),(R Z6030 u70 70),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1640,(R (R (R Z7024 u70 70) u110 110) u118 118),Z1640,Z1640⟩,⟨Z2866,(R (R Z7837 u110 110) u118 118),Z2866,Z2866⟩,Z3795⟩⟩,⟨⟨⟨Z88,(R (R (R Z4861 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨Z1110,(R (R Z6436 u21 21) u85 85),Z1110,Z1110⟩,⟨Z2214,Z7365,Z2214,Z2214⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z482 10),Z5175,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1348,(R Z6798 u104 104),Z1348,Z1348⟩,⟨Z2449,(R Z7544 u104 104),Z2449,Z2449⟩,Z3311⟩,⟨⟨Z700,(R Z5761 u36 36),Z700,Z700⟩,⟨Z1516,(R (R Z6943 u70 70) u118 118),Z1516,Z1516⟩,⟨(R Z2672 u36 36),Z7683,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3602⟩,⟨⟨Z911,(R (R Z6072 u70 70) u104 104),Z911,Z911⟩,⟨Z1658,Z7073,Z1658,Z1658⟩,Z2894,Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4914,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1170 u21 21),(R Z6579 u110 110),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2246 44),(R (R Z7418 u21 21) u85 85),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u91 Z558 91),Z5403,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),(R Z6848 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2523 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3375⟩,⟨⟨Z751,Z5814,Z751,Z751⟩,⟨Z1544,(R (R (R Z6966 u21 21) u70 70) u85 85),Z1544,Z1544⟩,⟨(R u37 Z2703 37),(R Z7782 u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3663⟩,⟨⟨(R u27 Z954 27),(R Z6100 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R (R Z7105 u21 21) u85 85),Z1811,Z1811⟩,(R u121 Z2940 121),Z3885⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5029,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1202,(R Z6622 u104 104),Z1202,Z1202⟩,⟨(R Z2353 u38 38),(R (R Z7465 u104 104) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3265⟩,⟨⟨(R Z616 u108 108),(R Z5469 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1404 27),(R Z6881 u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2597,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2597,Z2597⟩,Z3443⟩,⟨⟨Z781,Z5966,Z781,Z781⟩,⟨(R u91 Z1590 91),(R (R Z6989 u70 70) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2830,(R (R Z7806 u104 104) u110 110),Z2830,Z2830⟩,Z3745⟩,⟨⟨Z1005,(R Z6262 u104 104),Z1005,Z1005⟩,⟨(R u37 Z1959 37),(R (R Z7146 u104 104) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2976 121),(R (R Z4744 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1014,Z6286,Z1014,Z1014⟩,⟨(R u37 Z1970 37),(R Z7158 u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z193 u72 72),Z5083,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1216,(R Z6655 u110 110),Z1216,Z1216⟩,⟨Z2394,(R Z7477 u110 110),Z2394,Z2394⟩,Z3270⟩,⟨⟨Z643,Z5481,Z643,Z643⟩,⟨(R u91 Z1427 91),(R Z6889 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2616,(R (R (R Z7621 u21 21) u85 85) u110 110),Z2616,Z2616⟩,Z3463⟩,⟨⟨(R Z801 u8 8),Z5994,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),(R (R Z7006 u70 70) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7811 u104 104),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1036,(R (R Z6414 u21 21) u85 85),Z1036,Z1036⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3096⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5141,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6726 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2438,(R Z7504 u104 104),Z2438,Z2438⟩,Z3291⟩,⟨⟨Z681,(R Z5713 u36 36),Z681,Z681⟩,⟨Z1501,(R Z6927 u70 70),Z1501,Z1501⟩,⟨Z2649,(R (R Z7661 u104 104) u110 110),Z2649,Z2649⟩,Z3545⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1645,(R Z7029 u70 70),Z1645,Z1645⟩,⟨Z2871,(R Z7846 u118 118),Z2871,Z2871⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4878 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,(R (R Z6446 u21 21) u85 85),Z1115,Z1115⟩,⟨(R u44 Z2224 44),(R Z7373 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3167⟩,⟨⟨(R u27 Z520 27),Z5184,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1363 27),(R (R Z6809 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2454 44),Z7559,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3316⟩,⟨⟨Z724,(R Z5775 u36 36),Z724,Z724⟩,⟨Z1525,(R (R Z6951 u70 70) u104 104),Z1525,Z1525⟩,⟨Z2682,(R Z7702 u118 118),Z2682,Z2682⟩,Z3616⟩,⟨⟨Z922,(R Z6082 u70 70),Z922,Z922⟩,⟨(R u102 (R u98 Z1750 98) 102),Z7086,(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,(R (R Z2911 u104 104) u118 118),Z3864⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4962,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,(R (R Z6605 u104 104) u110 110),Z1183,Z1183⟩,⟨(R u37 Z2285 37),(R Z7428 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3235⟩,⟨⟨(R u10 Z576 10),Z5412,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1391 91),(R (R Z6857 u104 104) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2548,(R (R Z7587 u21 21) u85 85),Z2548,Z2548⟩,Z3384⟩,⟨⟨Z758,Z5848,Z758,Z758⟩,⟨Z1552,(R Z6973 u70 70),Z1552,Z1552⟩,⟨(R Z2777 u38 38),(R Z7788 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3689⟩,⟨⟨(R u91 Z980 91),Z6134,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7115 u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2945 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4784 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,(R Z6338 u118 118),Z1021,Z1021⟩,⟨(R u37 Z1974 37),(R Z7162 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5090,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1228,(R Z6666 u110 110),Z1228,Z1228⟩,⟨Z2414,(R Z7486 u118 118),Z2414,Z2414⟩,Z3275⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5494,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1446,(R (R Z6895 u70 70) u110 110),Z1446,Z1446⟩,⟨Z2623,(R (R Z7626 u21 21) u85 85),Z2623,Z2623⟩,Z3472⟩,⟨⟨Z806,(R Z6006 u110 110),Z806,Z806⟩,⟨Z1626,(R (R Z7011 u70 70) u104 104),Z1626,Z1626⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7815 u104 104) u118 118),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4847 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1040,Z1040⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z7335 u104 104),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z5154 u36 36),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6734,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2442 44),(R Z7531 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3298⟩,⟨⟨Z685,Z5736,Z685,Z685⟩,⟨Z1505,(R (R (R Z6933 u21 21) u70 70) u85 85),Z1505,Z1505⟩,⟨Z2656,(R Z7665 u104 104),Z2656,Z2656⟩,Z3564⟩,⟨⟨Z896,(R Z6056 u70 70),Z896,Z896⟩,⟨Z1649,(R Z7033 u70 70),Z1649,Z1649⟩,Z2875,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4894 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z6497,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2230 44),(R (R Z7385 u110 110) u118 118),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3175⟩,⟨⟨(R u91 Z544 91),Z5191,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),(R (R Z6814 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R Z7569 u21 21) u85 85),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3341⟩,⟨⟨Z732,(R Z5783 u36 36),Z732,Z732⟩,⟨Z1529,(R (R Z6956 u70 70) u118 118),Z1529,Z1529⟩,⟨Z2693,(R Z7721 u110 110),Z2693,Z2693⟩,Z3642⟩,⟨⟨Z930,(R (R Z6090 u70 70) u118 118),Z930,Z930⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7095 u21 21) u85 85),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2932 121),Z3874⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5013 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1195 u85 85),(R Z6610 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2339,(R Z7455 u110 110),Z2339,Z2339⟩,Z3246⟩,⟨⟨(R u44 Z585 44),Z5443,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1396 27),(R Z6861 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2571,(R (R Z7601 u21 21) u85 85),Z2571,Z2571⟩,Z3390⟩,⟨⟨Z764,Z5857,Z764,Z764⟩,⟨(R u27 Z1560 27),(R Z6978 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2807,Z7792,Z2807,Z2807⟩,Z3694⟩,⟨⟨Z992,(R Z6146 u110 110),Z992,Z992⟩,⟨(R u98 Z1860 98),(R Z7137 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u57 Z2950 57),Z4537⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4799 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z6355,Z1027,Z1027⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z7170 u118 118),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z300,Z5094,Z300,Z300⟩,⟨(R Z1248 u72 72),(R Z6715 u70 70),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R (R Z7493 u21 21) u85 85) u104 104),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3279⟩,⟨⟨Z673,Z5506,Z673,Z673⟩,⟨Z1476,(R Z6899 u70 70),Z1476,Z1476⟩,⟨Z2633,(R (R (R Z7630 u21 21) u85 85) u118 118),Z2633,Z2633⟩,Z3495⟩,⟨⟨(R Z824 u72 72),Z6016,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1631,(R (R Z7015 u70 70) u104 104),Z1631,Z1631⟩,⟨Z2862,(R (R Z7834 u110 110) u118 118),Z2862,Z2862⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4856 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z6430 u21 21) u85 85),Z1107,Z1107⟩,⟨(R u44 Z2175 44),Z7344,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z455 u74 74),Z5161,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u10 Z1327 10),(R Z6787 u110 110),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2446 44),(R (R Z7540 u104 104) u110 110),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3307⟩,⟨⟨(R u10 Z689 10),(R Z5756 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1512,(R (R Z6938 u70 70) u104 104),Z1512,Z1512⟩,⟨Z2665,(R Z7676 u110 110),Z2665,Z2665⟩,Z3577⟩,⟨⟨Z908,(R (R Z6069 u70 70) u104 104),Z908,Z908⟩,⟨Z1653,(R Z7060 u104 104),Z1653,Z1653⟩,Z2879,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4902 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R Z6572 u104 104),Z1158,Z1158⟩,⟨(R u44 Z2239 44),(R (R Z7414 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3197⟩,⟨⟨(R u91 Z554 91),(R Z5377 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),(R Z6823 u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2499 57),(R (R Z7574 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3359⟩,⟨⟨Z747,Z5796,Z747,Z747⟩,⟨Z1540,(R (R (R Z6962 u21 21) u70 70) u85 85),Z1540,Z1540⟩,⟨Z2697,(R (R Z7773 u104 104) u118 118),Z2697,Z2697⟩,Z3649⟩,⟨⟨Z935,(R Z6097 u70 70),Z935,Z935⟩,⟨(R Z1788 u36 36),(R (R (R Z7101 u21 21) u85 85) u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2937 121),Z3882⟩⟩,⟨⟨⟨Z182,Z5021,Z182,Z182⟩,⟨Z1199,(R (R Z6618 u104 104) u118 118),Z1199,Z1199⟩,⟨Z2348,(R (R Z7462 u104 104) u110 110),Z2348,Z2348⟩,Z3259⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5463,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),(R Z6872 u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u98 Z2587 98),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3417⟩,⟨⟨Z773,Z5871,Z773,Z773⟩,⟨(R u27 Z1571 27),(R Z6983 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2827,(R (R Z7803 u104 104) u110 110),Z2827,Z2827⟩,Z3727⟩,⟨⟨Z1002,(R (R Z6242 u21 21) u85 85),Z1002,Z1002⟩,⟨(R u37 Z1881 37),(R Z7142 u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2973 121),(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4806 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z6377 u110 110),Z1032,Z1032⟩,⟨Z2086,(R Z7301 u110 110),Z2086,Z2086⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5111,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1253 u72 72),(R Z6719 u70 70),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R (R Z7498 u21 21) u85 85) u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3284⟩,⟨⟨(R u10 Z677 10),Z5568,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1495 u85 85),(R Z6921 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2644,(R Z7654 u110 110),Z2644,Z2644⟩,Z3539⟩,⟨⟨(R Z828 u72 72),(R Z6032 u70 70),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R (R Z7025 u70 70) u110 110),Z1641,Z1641⟩,⟨Z2867,(R Z7838 u110 110),Z2867,Z2867⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R (R (R Z6438 u21 21) u85 85) u118 118),Z1111,Z1111⟩,⟨(R Z2217 u108 108),Z7366,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z483 10),Z5178,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1354 u74 74),(R Z6800 u110 110),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2450,(R Z7552 u110 110),Z2450,Z2450⟩,Z3312⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z5765 u36 36),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨Z1517,(R (R (R Z6946 u21 21) u70 70) u85 85),Z1517,Z1517⟩,⟨(R Z2673 u36 36),(R Z7685 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3603⟩,⟨⟨Z913,(R (R Z6077 u70 70) u110 110),Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7076 u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2903,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4955,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1174 u21 21),(R Z6590 u118 118),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7419 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z560,Z5404,Z560,Z560⟩,⟨(R u91 Z1387 91),Z6851,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3376⟩,⟨⟨Z752,Z5820,Z752,Z752⟩,⟨Z1546,(R (R (R Z6967 u21 21) u70 70) u85 85),Z1546,Z1546⟩,⟨(R u37 Z2708 37),(R (R Z7784 u110 110) u118 118),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3665⟩,⟨⟨(R u91 Z967 91),Z6106,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7106 u21 21) u85 85),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2941 121),Z3886⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5033,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1203,(R Z6625 u104 104),Z1203,Z1203⟩,⟨(R Z2354 u38 38),(R Z7467 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3266⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5470 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1422 91),(R Z6885 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2600,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2600,Z2600⟩,Z3445⟩,⟨⟨Z784,Z5974,Z784,Z784⟩,⟨(R u91 Z1591 91),(R (R Z7001 u70 70) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2837,(R (R Z7807 u104 104) u110 110),Z2837,Z2837⟩,Z3746⟩,⟨⟨Z1008,(R Z6263 u104 104),Z1008,Z1008⟩,⟨(R u37 Z1960 37),(R Z7147 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2977 121),(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4761 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1015,(R (R Z6298 u21 21) u85 85),Z1015,Z1015⟩,⟨(R u37 Z1971 37),(R Z7159 u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2998⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5084,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1224 u8 8),(R Z6656 u110 110),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2398,(R Z7478 u110 110),Z2398,Z2398⟩,Z3271⟩,⟨⟨(R Z665 u69 69),Z5485,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),(R Z6890 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2618,(R (R Z7623 u21 21) u85 85),Z2618,Z2618⟩,Z3465⟩,⟨⟨(R Z802 u8 8),(R Z5997 u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R Z7007 u70 70),Z1606,Z1606⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7812 u104 104) u118 118),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4822 u8 8) u72 72),Z35,Z35⟩,⟨Z1037,(R (R Z6416 u21 21) u85 85),Z1037,Z1037⟩,⟨Z2117,(R (R (R Z7326 u21 21) u85 85) u110 110),Z2117,Z2117⟩,(R Z3099 u108 108)⟩,⟨⟨Z406,Z5144,Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6727 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2439,(R Z7506 u110 110),Z2439,Z2439⟩,Z3292⟩,⟨⟨(R u10 Z682 10),(R Z5716 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1502,(R Z6928 u70 70),Z1502,Z1502⟩,⟨Z2651,(R Z7662 u104 104),Z2651,Z2651⟩,Z3546⟩,⟨⟨(R u65 Z866 65),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1646,(R Z7030 u70 70),Z1646,Z1646⟩,⟨Z2872,(R Z7849 u118 118),Z2872,Z2872⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4885 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,Z6458,Z1132,Z1132⟩,⟨(R u44 Z2226 44),(R (R Z7374 u104 104) u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3172⟩,⟨⟨(R u27 Z522 27),Z5187,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2455,(R Z7564 u118 118),Z2455,Z2455⟩,Z3317⟩,⟨⟨Z726,(R Z5776 u36 36),Z726,Z726⟩,⟨Z1526,(R (R Z6953 u70 70) u110 110),Z1526,Z1526⟩,⟨Z2686,Z7703,Z2686,Z2686⟩,Z3617⟩,⟨⟨Z924,(R Z6084 u70 70),Z924,Z924⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z7089 u110 110),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,(R u57 Z2929 57),Z3866⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4963,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1184,(R (R Z6606 u104 104) u110 110),Z1184,Z1184⟩,⟨(R u37 Z2291 37),Z7429,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3237⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5431,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1392 91),(R Z6858 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2554,(R (R (R Z7597 u21 21) u85 85) u104 104),Z2554,Z2554⟩,Z3385⟩,⟨⟨Z759,Z5850,Z759,Z759⟩,⟨Z1553,(R (R Z6974 u70 70) u104 104),Z1553,Z1553⟩,⟨(R Z2778 u38 38),Z7789,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3690⟩,⟨⟨(R u91 Z982 91),(R Z6137 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1847 98),Z7119,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2946,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,(R (R Z6350 u21 21) u85 85),Z1022,Z1022⟩,⟨Z2019,(R Z7164 u118 118),Z2019,Z2019⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5091,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1231,(R Z6670 u110 110),Z1231,Z1231⟩,⟨Z2415,(R (R Z7489 u21 21) u85 85),Z2415,Z2415⟩,Z3276⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5496,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1447,(R Z6896 u70 70),Z1447,Z1447⟩,⟨Z2626,(R (R (R Z7627 u21 21) u85 85) u118 118),Z2626,Z2626⟩,Z3475⟩,⟨⟨Z810,(R Z6008 u110 110),Z810,Z810⟩,⟨Z1628,(R (R Z7012 u70 70) u104 104),Z1628,Z1628⟩,⟨Z2859,(R (R Z7816 u104 104) u118 118),Z2859,Z2859⟩,Z3776⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1041,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1041,Z1041⟩,⟨(R (R (R Z2166 u74 74) u108 108) u110 110),(R Z7337 u110 110),(R (R (R Z2166 u74 74) u108 108) u110 110),(R (R (R Z2166 u74 74) u108 108) u110 110)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u1 Z417 1),(R Z5156 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1307,(R Z6742 u110 110),Z1307,Z1307⟩,⟨Z2443,(R Z7533 u110 110),Z2443,Z2443⟩,Z3301⟩,⟨⟨Z686,Z5747,Z686,Z686⟩,⟨Z1506,(R Z6934 u70 70),Z1506,Z1506⟩,⟨Z2658,(R Z7673 u110 110),Z2658,Z2658⟩,Z3566⟩,⟨⟨Z904,(R Z6065 u70 70),Z904,Z904⟩,⟨Z1650,(R (R Z7034 u70 70) u118 118),Z1650,Z1650⟩,Z2876,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4898 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z6569 u104 104),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u44 Z2233 44),(R (R Z7398 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3178⟩,⟨⟨(R u91 Z546 91),Z5321,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),(R (R (R Z6815 u21 21) u85 85) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R (R Z7570 u21 21) u85 85) u104 104),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3351⟩,⟨⟨Z733,(R Z5784 u36 36),Z733,Z733⟩,⟨Z1534,(R Z6957 u70 70),Z1534,Z1534⟩,⟨Z2694,Z7728,Z2694,Z2694⟩,Z3644⟩,⟨⟨Z931,(R (R Z6092 u70 70) u118 118),Z931,Z931⟩,⟨Z1765,(R (R Z7096 u21 21) u85 85),Z1765,Z1765⟩,(R u121 Z2933 121),Z3875⟩⟩,⟨⟨⟨Z175,(R Z5014 u36 36),Z175,Z175⟩,⟨(R Z1196 u85 85),(R Z6612 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2341,Z7456,Z2341,Z2341⟩,Z3247⟩,⟨⟨Z596,Z5460,Z596,Z596⟩,⟨(R u27 Z1397 27),(R Z6869 u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u98 Z2577 98),(R (R (R Z7602 u21 21) u85 85) u118 118),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3412⟩,⟨⟨Z765,Z5863,Z765,Z765⟩,⟨(R u27 Z1564 27),(R (R Z6979 u70 70) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2808,Z7793,Z2808,Z2808⟩,Z3696⟩,⟨⟨Z995,(R Z6158 u118 118),Z995,Z995⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7139 u110 110),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u57 Z2951 57),Z4633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4801 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,Z6366,Z1028,Z1028⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7294 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z322 u8 8),Z5098,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1249,(R Z6716 u70 70),Z1249,Z1249⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R (R Z7495 u21 21) u85 85) u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3281⟩,⟨⟨Z674,Z5507,Z674,Z674⟩,⟨Z1483,(R Z6900 u70 70),Z1483,Z1483⟩,⟨Z2639,(R (R (R Z7631 u21 21) u85 85) u118 118),Z2639,Z2639⟩,Z3508⟩,⟨⟨(R Z825 u72 72),(R Z6018 u118 118),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1632,(R (R Z7022 u70 70) u110 110),Z1632,Z1632⟩,⟨Z2863,(R Z7835 u110 110),Z2863,Z2863⟩,Z3792⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4858 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1108,(R (R Z6432 u21 21) u85 85),Z1108,Z1108⟩,⟨(R u44 Z2179 44),(R Z7347 u110 110),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z480 10),Z5172,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1329,(R (R Z6793 u21 21) u85 85),Z1329,Z1329⟩,⟨(R u44 Z2447 44),(R Z7542 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3308⟩,⟨⟨(R u10 Z690 10),(R Z5757 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,(R (R Z6940 u70 70) u110 110),Z1513,Z1513⟩,⟨(R Z2668 u36 36),(R Z7679 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3579⟩,⟨⟨Z909,(R (R Z6070 u70 70) u104 104),Z909,Z909⟩,⟨Z1656,(R Z7062 u110 110),Z1656,Z1656⟩,Z2890,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4906,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,(R Z6577 u110 110),Z1168,Z1168⟩,⟨(R u44 Z2242 44),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u91 Z555 91),(R Z5378 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z6824,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2511,(R (R (R Z7575 u21 21) u85 85) u118 118),Z2511,Z2511⟩,Z3372⟩,⟨⟨Z749,Z5799,Z749,Z749⟩,⟨Z1541,(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),Z1541,Z1541⟩,⟨Z2698,(R Z7774 u104 104),Z2698,Z2698⟩,Z3651⟩,⟨⟨(R u27 Z941 27),(R Z6098 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R (R Z7103 u21 21) u85 85),Z1791,Z1791⟩,(R u121 Z2938 121),Z3883⟩⟩,⟨⟨⟨Z183,Z5022,Z183,Z183⟩,⟨(R Z1200 u85 85),(R (R Z6619 u104 104) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2350 u38 38),(R Z7463 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3260⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5465 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z6874,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2589 u118 118),(R (R (R Z7608 u21 21) u85 85) u104 104),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3420⟩,⟨⟨Z777,Z5872,Z777,Z777⟩,⟨(R u27 Z1572 27),(R (R Z6986 u70 70) u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2828,(R (R Z7804 u104 104) u110 110),Z2828,Z2828⟩,Z3742⟩,⟨⟨Z1003,Z6250,Z1003,Z1003⟩,⟨(R u37 Z1885 37),Z7143,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2974 121),(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4808 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,(R Z6390 u118 118),Z1033,Z1033⟩,⟨(R u121 Z2093 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u44 Z3072 44)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5115,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6720 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2435,(R (R Z7499 u21 21) u85 85),Z2435,Z2435⟩,Z3285⟩,⟨⟨(R u10 Z678 10),Z5587,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1496,(R Z6923 u70 70),Z1496,Z1496⟩,⟨Z2645,Z7655,Z2645,Z2645⟩,Z3540⟩,⟨⟨(R Z829 u72 72),(R Z6038 u70 70),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,(R (R Z7026 u70 70) u110 110),Z1642,Z1642⟩,⟨Z2868,(R Z7839 u110 110),Z2868,Z2868⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,(R (R (R Z6440 u21 21) u85 85) u118 118),Z1112,Z1112⟩,⟨(R Z2219 u108 108),(R Z7367 u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u10 Z484 10),Z5179,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1356 u74 74),(R Z6803 u118 118),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2451,(R (R Z7554 u110 110) u118 118),Z2451,Z2451⟩,Z3313⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5770 u36 36),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1519,(R Z6947 u70 70),Z1519,Z1519⟩,⟨Z2674,(R Z7699 u110 110),Z2674,Z2674⟩,Z3613⟩,⟨⟨Z914,(R (R Z6078 u70 70) u110 110),Z914,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7078,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2906 u104 104) u118 118),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4957,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R Z6592 u118 118),Z1180,Z1180⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z7420 u21 21) u85 85) u118 118),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3211⟩,⟨⟨Z565,Z5405,Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z6853 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R (R Z7582 u21 21) u85 85) u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3378⟩,⟨⟨Z753,Z5839,Z753,Z753⟩,⟨Z1547,(R (R (R (R Z6968 u21 21) u70 70) u85 85) u118 118),Z1547,Z1547⟩,⟨Z2764,(R Z7785 u110 110),Z2764,Z2764⟩,Z3666⟩,⟨⟨(R u91 Z971 91),Z6110,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7109,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2942 121),Z3891⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5039,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1206,(R Z6627 u104 104),Z1206,Z1206⟩,⟨(R Z2355 u38 38),(R Z7474 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3267⟩,⟨⟨Z618,Z5473,Z618,Z618⟩,⟨(R u91 Z1423 91),(R Z6886 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2604,(R (R (R Z7618 u21 21) u85 85) u110 110),Z2604,Z2604⟩,Z3446⟩,⟨⟨Z790,Z5976,Z790,Z790⟩,⟨(R u91 Z1592 91),(R (R Z7003 u70 70) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2839,(R Z7808 u104 104),Z2839,Z2839⟩,Z3749⟩,⟨⟨Z1009,(R Z6264 u104 104),Z1009,Z1009⟩,⟨(R u37 Z1961 37),(R (R Z7149 u104 104) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2978 121),(R (R Z4755 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4764 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,(R Z6318 u104 104),Z1016,Z1016⟩,⟨(R u37 Z1972 37),(R (R Z7160 u110 110) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5085,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1225 u8 8),(R Z6658 u110 110),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2403,(R Z7480 u118 118),Z2403,Z2403⟩,Z3272⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5490,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),(R Z6892 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2620,(R (R (R Z7624 u21 21) u85 85) u118 118),Z2620,Z2620⟩,Z3469⟩,⟨⟨(R Z803 u8 8),(R Z5998 u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R Z7008 u70 70),Z1620,Z1620⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7813 u104 104),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1038,Z1038⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R Z7328 u21 21) u85 85),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,Z3100⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5145,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6728 u70 70) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2440 44),(R Z7509 u118 118),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3293⟩,⟨⟨(R u10 Z683 10),Z5734,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1503,(R (R Z6929 u70 70) u118 118),Z1503,Z1503⟩,⟨Z2652,(R Z7663 u104 104),Z2652,Z2652⟩,Z3550⟩,⟨⟨(R Z878 u85 85),(R Z6053 u70 70),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1647,(R (R Z7031 u70 70) u118 118),Z1647,Z1647⟩,⟨Z2873,(R Z7850 u118 118),Z2873,Z2873⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4886 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6464 u104 104),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2227 44),(R Z7375 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3173⟩,⟨⟨(R u27 Z531 27),Z5188,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1368 27),(R (R (R Z6812 u21 21) u85 85) u110 110),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2471,(R Z7565 u118 118),Z2471,Z2471⟩,Z3326⟩,⟨⟨Z728,(R Z5779 u36 36),Z728,Z728⟩,⟨Z1527,(R Z6954 u70 70),Z1527,Z1527⟩,⟨Z2688,Z7704,Z2688,Z2688⟩,Z3619⟩,⟨⟨Z925,(R Z6086 u70 70),Z925,Z925⟩,⟨(R u102 (R u98 Z1755 98) 102),Z7090,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,(R u121 Z2930 121),Z3868⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4964,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1193,(R (R Z6607 u104 104) u110 110),Z1193,Z1193⟩,⟨(R u37 Z2294 37),Z7435,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3239⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5432,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1393 91),(R Z6859 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2565 u34 34),(R (R (R Z7599 u21 21) u85 85) u110 110),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3386⟩,⟨⟨Z760,Z5853,Z760,Z760⟩,⟨(R u27 Z1558 27),(R (R Z6976 u70 70) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2779 u38 38),Z7790,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3691⟩,⟨⟨Z985,(R Z6138 u104 104),Z985,Z985⟩,⟨(R u98 Z1848 98),(R Z7122 u110 110),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u57 Z2947 57),Z4237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4795 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R Z6352 u21 21) u85 85),Z1025,Z1025⟩,⟨(R (R Z2032 u36 36) u38 38),Z7165,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5092 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1234,(R Z6680 u118 118),Z1234,Z1234⟩,⟨Z2418,(R (R Z7490 u21 21) u85 85),Z2418,Z2418⟩,Z3277⟩,⟨⟨Z671,Z5499,Z671,Z671⟩,⟨Z1450,(R Z6897 u70 70),Z1450,Z1450⟩,⟨Z2630,(R (R Z7628 u21 21) u85 85),Z2630,Z2630⟩,Z3489⟩,⟨⟨Z816,Z6010,Z816,Z816⟩,⟨Z1629,(R (R (R Z7013 u70 70) u104 104) u118 118),Z1629,Z1629⟩,⟨Z2860,(R Z7817 u104 104),Z2860,Z2860⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4852 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R (R Z6426 u21 21) u85 85) u110 110),Z1095,Z1095⟩,⟨Z2170,Z7338,Z2170,Z2170⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z443 65),Z5158,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1321 10),Z6770,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2444,Z7534,Z2444,Z2444⟩,Z3304⟩,⟨⟨Z687,Z5748,Z687,Z687⟩,⟨Z1508,(R Z6935 u70 70),Z1508,Z1508⟩,⟨Z2660,(R Z7674 u110 110),Z2660,Z2660⟩,Z3572⟩,⟨⟨Z905,(R Z6066 u70 70),Z905,Z905⟩,⟨Z1651,(R (R Z7035 u70 70) u118 118),Z1651,Z1651⟩,Z2877,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4899 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z6570 u104 104),Z1148,Z1148⟩,⟨(R u44 Z2235 44),(R Z7403 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3181⟩,⟨⟨(R u91 Z548 91),(R Z5373 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z7572 u21 21) u85 85) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3352⟩,⟨⟨Z739,Z5789,Z739,Z739⟩,⟨Z1536,(R (R (R Z6959 u21 21) u70 70) u85 85),Z1536,Z1536⟩,⟨Z2695,(R (R Z7770 u104 104) u110 110),Z2695,Z2695⟩,Z3645⟩,⟨⟨Z932,(R Z6093 u70 70),Z932,Z932⟩,⟨(R Z1786 u36 36),(R (R Z7098 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2935 121),Z3880⟩⟩,⟨⟨⟨Z176,(R Z5018 u36 36),Z176,Z176⟩,⟨(R Z1197 u85 85),(R Z6616 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2342,(R Z7458 u118 118),Z2342,Z2342⟩,Z3251⟩,⟨⟨Z608,Z5461,Z608,Z608⟩,⟨(R u27 Z1398 27),(R Z6870 u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u98 Z2581 98),(R (R Z7603 u21 21) u85 85),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3413⟩,⟨⟨Z768,Z5869,Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z6980 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2817,(R Z7794 u118 118),Z2817,Z2817⟩,Z3699⟩,⟨⟨Z999,Z6166,Z999,Z999⟩,⟨(R u37 Z1879 37),Z7140,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2953 57),Z4657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4802 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R Z6369 u104 104),Z1029,Z1029⟩,⟨(R (R Z2036 u8 8) u36 36),Z7298,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z3052⟩,⟨⟨(R Z323 u8 8),Z5099,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1250 u72 72),(R Z6717 u70 70),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7496 u21 21) u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3282⟩,⟨⟨Z675,Z5508,Z675,Z675⟩,⟨Z1489,(R (R (R Z6919 u21 21) u70 70) u85 85),Z1489,Z1489⟩,⟨Z2641,(R Z7640 u118 118),Z2641,Z2641⟩,Z3510⟩,⟨⟨Z826,Z6022,Z826,Z826⟩,⟨Z1635,(R (R Z7023 u70 70) u110 110),Z1635,Z1635⟩,⟨Z2865,(R Z7836 u110 110),Z2865,Z2865⟩,Z3794⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1109,(R (R Z6434 u21 21) u85 85),Z1109,Z1109⟩,⟨Z2207,(R Z7362 u104 104),Z2207,Z2207⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z481 10),Z5174,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1344,Z6794,Z1344,Z1344⟩,⟨(R u44 Z2448 44),(R (R Z7543 u104 104) u118 118),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3310⟩,⟨⟨Z691,(R Z5758 u36 36),Z691,Z691⟩,⟨Z1514,(R Z6942 u70 70),Z1514,Z1514⟩,⟨(R Z2670 u36 36),(R Z7682 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3596⟩,⟨⟨Z910,(R (R Z6071 u70 70) u104 104),Z910,Z910⟩,⟨Z1657,(R (R Z7069 u21 21) u85 85),Z1657,Z1657⟩,Z2892,Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4912,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u21 21),(R Z6578 u110 110),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z7417 u21 21) u85 85) u110 110),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R u91 Z557 91),(R Z5379 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),(R Z6826 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2516 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3373⟩,⟨⟨Z750,Z5805,Z750,Z750⟩,⟨Z1543,(R (R (R (R Z6965 u21 21) u70 70) u85 85) u110 110),Z1543,Z1543⟩,⟨Z2699,(R Z7775 u104 104),Z2699,Z2699⟩,Z3661⟩,⟨⟨(R u27 Z945 27),(R Z6099 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R (R (R Z7104 u21 21) u85 85) u118 118),Z1799,Z1799⟩,(R u121 Z2939 121),Z3884⟩⟩,⟨⟨⟨Z187,Z5026,Z187,Z187⟩,⟨Z1201,(R (R Z6620 u104 104) u118 118),Z1201,Z1201⟩,⟨(R Z2351 u38 38),(R Z7464 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3264⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5466 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),(R Z6875 u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2594,(R (R (R (R Z7609 u21 21) u85 85) u104 104) u118 118),Z2594,Z2594⟩,Z3441⟩,⟨⟨Z778,(R Z5954 u70 70),Z778,Z778⟩,⟨(R u91 Z1586 91),(R Z6988 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2829,(R (R (R Z7805 u104 104) u110 110) u118 118),Z2829,Z2829⟩,Z3743⟩,⟨⟨Z1004,Z6258,Z1004,Z1004⟩,⟨(R (R u37 Z1888 37) u38 38),Z7144,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2975 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4809 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,(R (R Z6402 u21 21) u85 85),Z1034,Z1034⟩,⟨(R u121 Z2100 121),(R Z7312 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3074⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5116,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6723 u70 70) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2436 44),Z7501,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3288⟩,⟨⟨Z679,Z5606,Z679,Z679⟩,⟨(R Z1499 u85 85),(R (R Z6924 u70 70) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2647,Z7656,Z2647,Z2647⟩,Z3542⟩,⟨⟨Z830,(R Z6046 u70 70),Z830,Z830⟩,⟨Z1643,(R Z7027 u70 70),Z1643,Z1643⟩,⟨Z2869,(R (R Z7840 u110 110) u118 118),Z2869,Z2869⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,(R (R Z6442 u21 21) u85 85),Z1113,Z1113⟩,⟨(R Z2220 u108 108),(R (R Z7371 u104 104) u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3158⟩,⟨⟨(R u10 Z485 10),Z5180,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1357 u74 74),Z6804,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2452 44),(R Z7555 u110 110),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3314⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R Z5771 u36 36),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨Z1520,(R Z6948 u70 70),Z1520,Z1520⟩,⟨Z2677,Z7700,Z2677,Z2677⟩,Z3614⟩,⟨⟨Z916,(R (R Z6080 u70 70) u110 110),Z916,Z916⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7082 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R Z2908 u104 104) u118 118),Z3860⟩⟩,⟨⟨⟨Z141,Z4958,Z141,Z141⟩,⟨Z1181,Z6594,Z1181,Z1181⟩,⟨(R u37 Z2278 37),(R (R Z7421 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3219⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z5408,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1389 91),Z6854,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2541,(R (R Z7584 u21 21) u85 85),Z2541,Z2541⟩,Z3380⟩,⟨⟨Z754,Z5841,Z754,Z754⟩,⟨Z1549,(R (R (R Z6969 u21 21) u70 70) u85 85),Z1549,Z1549⟩,⟨(R Z2774 u38 38),(R Z7786 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3668⟩,⟨⟨(R u91 Z973 91),(R (R Z6118 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7110 u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2943 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R Z5078 u36 36),Z191,Z191⟩,⟨Z1208,(R Z6653 u110 110),Z1208,Z1208⟩,⟨Z2382,(R Z7475 u110 110),Z2382,Z2382⟩,Z3268⟩,⟨⟨Z640,Z5474,Z640,Z640⟩,⟨(R u91 Z1424 91),(R Z6887 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2606,(R (R (R Z7619 u21 21) u85 85) u110 110),Z2606,Z2606⟩,Z3449⟩,⟨⟨(R Z798 u8 8),(R (R Z5978 u21 21) u85 85),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R Z7004 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2841,(R (R Z7809 u104 104) u118 118),Z2841,Z2841⟩,Z3750⟩,⟨⟨Z1011,(R Z6270 u110 110),Z1011,Z1011⟩,⟨(R u37 Z1962 37),(R Z7150 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121),(R (R Z4756 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23805 ok23805)
