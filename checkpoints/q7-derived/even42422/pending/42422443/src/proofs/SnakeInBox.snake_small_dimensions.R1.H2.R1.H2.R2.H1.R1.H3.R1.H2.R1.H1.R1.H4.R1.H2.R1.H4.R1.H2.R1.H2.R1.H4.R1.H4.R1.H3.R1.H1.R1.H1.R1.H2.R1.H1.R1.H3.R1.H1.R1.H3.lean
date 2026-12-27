import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153061709118554334) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 107212987269150) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 837761893560320040) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025195679) (lf 108861181181966) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 4094009357) (lf 1116999922052169780) (lf 4094009357) (lf 4094009357)) (node (lf 1679555) (lf 1144019866924613676) (lf 1679555) (lf 1679555)) (node (lf 1892455) (lf 130851816718356) (lf 1892455) (lf 1892455))) (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996881045) (lf 1144050654123114616) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9371900858127027437632) (lf 14295916691) (lf 14295916691)) (node (lf 16040960177) (lf 140752253354076) (lf 16040960177) (lf 16040960177))) (node (node (lf 8043492070650799079562) (lf 3473779) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 7084360458003596869660) (lf 68723570860061) (lf 68723570860061)) (node (lf 16711950489) (lf 9445732839631948070920) (lf 16711950489) (lf 16711950489)) (node (lf 8523833435) (lf 8707854103567829532742) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1138823) (lf 141304359002361) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1144001176099864606) (lf 1368103) (lf 1368103)) (node (lf 55530236715013) (lf 7822257249148155150376) (lf 55530236715013) (lf 55530236715013)) (node (lf 70925010329681) (lf 107761669537806) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 7379454317793297612932) (lf 3375401) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449485359) (lf 1008913531800387648) (lf 7449485359) (lf 7449485359)) (node (lf 15906513101) (lf 1135030259721961516) (lf 15906513101) (lf 15906513101)) (node (lf 7449976939) (lf 96768029491236) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 3293521) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515687) (lf 9371846792941266337816) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 9298185943824139583560) (lf 14295916741) (lf 14295916741)) (node (lf 958547) (lf 8707709969688055742500) (lf 958547) (lf 958547))) (node (node (lf 10478164998020038606860) (lf 3441021) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399665309) (lf 7896107269240841109532) (lf 103916399665309) (lf 103916399665309)) (node (lf 14967087323) (lf 107761535320076) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492573) (lf 140752253354076) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1409392645) (lf 17248821441) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 107214061027372) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 9371900844932887904296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 8117261028144852451348) (lf 1859683) (lf 1859683))) (node (node (lf 9961593105864873598982) (lf 3375413) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071953480082833550) (lf 1144024264971190339) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 8412724199592309817390) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517228) (lf 130853695766576) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10671546515) (lf 3211615) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 756690502258327580) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 9372063007504822370404) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8117459201921619902512) (lf 8389566565) (lf 8389566565))) (node (node (lf 8117414155484147122316) (lf 900827138058944536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 9371954881531346681884) (lf 4362592287) (lf 4362592287)) (node (lf 53332555767837) (lf 8117360102938608271372) (lf 53332555767837) (lf 53332555767837)) (lf 139105067049149))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 900827139535339566) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512069) (lf 1135002771930857516) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426180) (lf 7231862348601457147924) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 114358739894408) (lf 3522875) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953460911) (lf 1035951072684589152) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076936) (lf 9298167918430513791028) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503516619794991923246) (lf 140750642741316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268876937) (lf 3539303) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 954848888547016732) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868629) (lf 130851011411976) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040562678857908) (lf 114361826410556) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581552459926) (lf 878297595318222876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 1116979577059901470) (lf 17114325167) (lf 17114325167)) (node (lf 9298154428528259072156) (lf 122055186694156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872510601273245884)))) (node (node (node (node (lf 155655) (lf 1148555359906676926) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 878304192522305566) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620096901296) (lf 1008898681950535720) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 122610245099679) (lf 1163278) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9740205143286557491204) (lf 3162395) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 900827140340645946) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695939) (lf 1144024264971190316) (lf 1695939) (lf 1695939)) (node (lf 1612349146651181094) (lf 120956614574106) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 46732801155093) (lf 3457353) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163456660) (lf 756688303235072024) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8043744303020015894674) (lf 9371954901322555981888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248919761) (lf 140752387571806) (lf 17248919761) (lf 17248919761))) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 8264979100320919928860) (lf 35738221912093) (lf 35738221912093)) (node (lf 1117015867253227672) (lf 78074720927756) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599003) (lf 129755660517446) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204363) (lf 17249067257) (lf 1204363) (lf 1204363)) (node (lf 11342766243) (lf 878300894658461736) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 7379562412976084877352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585337444088922192) (lf 8117504219226196017166) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1155085) (lf 3522857) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1116999922857476160) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 1144039658134208556) (lf 13758931085) (lf 13758931085)) (node (lf 8255299691) (lf 120957285662756) (lf 8255299691) (lf 8255299691))) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1368215) (lf 9298275989428408090648) (lf 1368215) (lf 1368215)) (node (lf 117112149942421) (lf 9372081006510169096264) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 8117504231320823922724) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230805) (lf 3408255) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472885) (lf 9298059818845317169180) (lf 139101174472885) (lf 139101174472885)) (node (lf 14967070931) (lf 122055186694156) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 8781713150650979549278) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 10920688686960707141640) (lf 109964249595948) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8486466157489772093634) (lf 9298167911833444024360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772459235) (lf 103364025614356) (lf 15772459235) (lf 15772459235))) (node (node (lf 7600842271574514024582) (lf 3506485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 1026937276360065108) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 9298185929530488422446) (lf 14966989007) (lf 14966989007)) (node (lf 16980484331) (lf 122058407919676) (lf 16980484331) (lf 16980484331))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 1540278906820018198) (lf 81372987424776) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 7852564533) (lf 114361021104176) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882915343) (lf 1026927927625547800) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 9298275991627431346204) (lf 8523341883) (lf 8523341883)) (node (lf 12839366271999406669852) (lf 103363488743436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653533))) (node (node (node (lf 2617368583) (lf 3326221) (lf 2617368583) (lf 2617368583)) (node (lf 1342104577880981538) (lf 1026927929101942830) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490512009) (lf 1116991671687872556) (lf 13490512009) (lf 13490512009)) (node (lf 130307497681061) (lf 7305757411287486660628) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 114361021595784) (lf 3350935) (lf 114361021595784) (lf 114361021595784)) (node (lf 1450153) (lf 1135030264486920288) (lf 1450153) (lf 1450153)) (node (lf 1712335) (lf 9372080995515052818484) (lf 1712335) (lf 1712335)) (node (lf 17114718443) (lf 129755660517446) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269787) (lf 3260781) (lf 1269787) (lf 1269787)) (node (lf 137451571470490) (lf 1134992876326191132) (lf 137451571470490) (lf 137451571470490)) (node (lf 15101255833) (lf 7231916385199915925512) (lf 15101255833) (lf 15101255833)) (node (lf 206716307144760) (lf 140750105870396) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 303139) (lf 878307490923020316) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 8264925058224903012382) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825498701911) (lf 5682263785514463297550) (lf 69825498701911) (lf 69825498701911)) (lf 14093889002893577404478)))) (node (node (node (node (lf 548883) (lf 70927023841345) (lf 548883) (lf 548883)) (node (lf 125905424130181) (lf 963877533244899358) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 1134999473395957800) (lf 680003) (lf 680003)) (node (lf 8265145767599913156766) (lf 8117306060842591354894) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10268778631) (lf 3490077) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 1026927929907249210) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794243) (lf 1117009263874179116) (lf 1794243) (lf 1794243)) (node (lf 127008828350631) (lf 7674584209669826576410) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980840616371454885892) (lf 3244363) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098981675319459988) (lf 8264925054926368129048) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 51132995510293) (lf 8265096218100487585864) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753462198480) (lf 130857722298476) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 33537051025421) (lf 3473785) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 9371783744745506291740) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 8117234002149041668108) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 122059750096976) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597587) (lf 17249050873) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 954870334661230632) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 9371810772940340330536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490653) (lf 8781650056275731136526) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206988891270258692) (lf 3309867) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61027123585039) (lf 1144021520621748288) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 7379535394676855488558) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 140748495257636) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 6420178592157042720796) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 9298185950421209350228) (lf 16443416773) (lf 16443416773)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403))) (node (node (lf 103914386137229) (lf 878287699444989976) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730676) (lf 9150539909450900865052) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16846119067) (lf 140746884644876) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672121417788))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 125357412614188) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 9298194933431208296488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 120956211920916) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879440521) (lf 3424567) (lf 11879440521) (lf 11879440521)) (node (lf 35737416605737) (lf 1144030866671910996) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714439) (lf 7084387492795500675124) (lf 16040714439) (lf 16040714439)) (node (lf 16980484301) (lf 140750105870396) (lf 16980484301) (lf 16980484301))) (node (node (lf 1261038683667218452) (lf 3375461) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416524441) (lf 9150341751067296202780) (lf 12416524441) (lf 12416524441)) (node (lf 14430134423) (lf 96766150443016) (lf 14430134423) (lf 14430134423)) (node (lf 16712114389) (lf 122057602613296) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421577519247) (lf 1144021517937393688) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 6862945487022662680606) (lf 12953575611) (lf 12953575611)) (node (lf 139103322218709) (lf 108861046964236) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3260687) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965370914) (lf 1144021519413788718) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399305) (lf 1008908577555300396) (lf 14027399305) (lf 14027399305)) (node (lf 130307497435301) (lf 108861583835156) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10109185061857406386195) (lf 3506497) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 33538661720085) (lf 1117018065000661092) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712329) (lf 9371846811632964010042) (lf 1712329) (lf 1712329)) (node (lf 17114718383) (lf 122059750096976) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404368998033204142098) (lf 3211631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 7822203199355556839452) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101239497) (lf 8781496930589865377800) (lf 15101239497) (lf 15101239497)) (node (lf 17249018041) (lf 8707854102468317904964) (lf 17249018041) (lf 17249018041))) (node (node (lf 15235080355) (lf 963877533110681628) (lf 15235080355) (lf 15235080355)) (node (lf 11806492703664705601592) (lf 9150422816960100646942) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 52232909938719) (lf 8117234003248553295886) (lf 52232909938719) (lf 52232909938719)) (lf 141304358985967)))) (node (node (node (node (lf 1138821) (lf 70926889590881) (lf 1138821) (lf 1138821)) (node (lf 1026913085091496068) (lf 1035935127282958366) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728707) (lf 7084360464600666636328) (lf 1728707) (lf 1728707)) (node (lf 9371950412022486253726) (lf 8117414147233648443406) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 110511187370117) (lf 3195173) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723149) (lf 900827140743299136) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 1117010363385823276) (lf 1925259) (lf 1925259)) (node (lf 127008761233574) (lf 8117504225823265783834) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 516119) (lf 9150395792063801491480) (lf 516119) (lf 516119)) (node (lf 12544308438262509879316) (lf 9371909869724328706120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753461969072) (lf 8117360116132747804708) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899919622172) (lf 9150449837458353291292) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6241869851) (lf 8117261023746805940236) (lf 6241869851) (lf 6241869851)) (node (lf 2072701) (lf 140751448047696) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 141304224555201) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1035935127954047016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9371846801737359360040) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821469) (lf 140747018862606) (lf 17248821469) (lf 17248821469))) (node (node (lf 1215997190170861574) (lf 3211569) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403384938639) (lf 1026930679290298440) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 9298059828740921819182) (lf 5436465167) (lf 5436465167)) (node (lf 1941613) (lf 120958090969136) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3195229) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 8264852999531353325596) (lf 4362543129) (lf 4362543129)) (node (lf 121510330671253) (lf 9298185957018279116896) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389599349) (lf 8781496952580097933360) (lf 8389599349) (lf 8389599349))) (node (node (lf 846763051944411276) (lf 878297595049787416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1135012671898681500) (lf 9371909845535072895004) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 68725987057755) (lf 7305649320498383061004) (lf 68725987057755) (lf 68725987057755)) (lf 141304224768221))) (node (node (node (lf 13221601413) (lf 3211529) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 139651063988268) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 900815587817930796) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930162520101) (lf 130851816718356) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 14026907785) (lf 3359035) (lf 14026907785) (lf 14026907785)) (node (lf 106114751783081) (lf 1117010368419266646) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714383) (lf 9298023803242437673012) (lf 16040714383) (lf 16040714383)) (node (lf 69826438324327) (lf 122058944790596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84122774184073) (lf 3359079) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 810733698323677212) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 114358336749576) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 140749300564016) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218043535) (lf 85771235459100) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 963857187447603230) (lf 12819325103) (lf 12819325103)) (node (lf 9298167940976811344076) (lf 8191345237617185357836) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131196))) (node (node (node (lf 13355835527) (lf 3227925) (lf 13355835527) (lf 13355835527)) (node (lf 7315267629) (lf 954870335466537012) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 1144016568389681196) (lf 876623) (lf 876623)) (node (lf 1062975421309026468) (lf 120956211920916) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161207443) (lf 3195205) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1135033563021803622) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 9298059838636526469184) (lf 6107619411) (lf 6107619411)) (node (lf 140203773255855) (lf 122060555403356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 9150368772665060474908) (lf 33539064504349) (lf 33539064504349)) (node (lf 14295834777) (lf 8191345235418162102280) (lf 14295834777) (lf 14295834777)) (node (lf 8389615723) (lf 8191291226307494019142) (lf 8389615723) (lf 8389615723))) (node (node (lf 55528894275619) (lf 1116999920441557020) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421873) (lf 9150539910550412492830) (lf 106115691421873) (lf 106115691421873)) (node (lf 105785658228184424664186958) (lf 90169483231246) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358756543))))) (node (node (node (node (node (lf 155653) (lf 1153061709118554302) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 783713205909569566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151800) (lf 900812289283031080) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862871) (lf 114358739402766) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 40134925950981) (lf 3473689) (lf 40134925950981) (lf 40134925950981)) (node (lf 7315365933) (lf 1135014320561684532) (lf 7315365933) (lf 7315365933)) (node (lf 1794253) (lf 1026930672914726956) (lf 1794253) (lf 1794253)) (node (lf 61029808365639) (lf 96767358402586) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46730922074131) (lf 3162439) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460773) (lf 1144050657881211000) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 8412724209487914467392) (lf 14698602707) (lf 14698602707)) (node (lf 17248936145) (lf 1818718) (lf 17248936145) (lf 17248936145))) (node (node (lf 8043618172539944263818) (lf 3506547) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977645) (lf 9297969746852769595420) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711753881) (lf 129751499767816) (lf 16711753881) (lf 16711753881)) (node (lf 8523833403) (lf 8781641079862801956934) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1204359) (lf 17249067261) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 1144021518340046878) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910847266882) (lf 8264979106917989695528) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 70925010313297) (lf 8117459183229922230286) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1155211) (lf 3424553) (lf 1155211) (lf 1155211)) (node (lf 26941189316623) (lf 1026927930309902400) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432077) (lf 1144037459110920236) (lf 14027432077) (lf 14027432077)) (node (lf 8255283307) (lf 103365099356196) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516071190661) (lf 3342673) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515671) (lf 9150593950447406153752) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 9371972920119112007752) (lf 14295916693) (lf 14295916693)) (node (lf 1007715) (lf 8117450188125295378468) (lf 1007715) (lf 1007715))) (node (node (lf 10478164998020038557708) (lf 3539325) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 139100906021045) (lf 8265042150715703230492) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853203) (lf 108861046964236) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 129757271130206) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483134469) (lf 9482770506747171569856) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 107214463729708) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 8412724196293774934056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 84672327663636) (lf 6913040483) (lf 6913040483))) (node (node (lf 10671480967) (lf 3391797) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731410574) (lf 1144024269602144328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989263) (lf 9150593962542034059310) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 107764756545596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 3277151) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 6420223628153316507676) (lf 12953526453) (lf 12953526453)) (node (lf 52232641470535) (lf 9372081032898448162936) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 108863462883376) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282651824268) (lf 954870333587488792) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523358271) (lf 9150611967044938924060) (lf 8523358271) (lf 8523358271)) (node (lf 68725987057693) (lf 96766418878476) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719085))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802173576) (lf 954870335063883822) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 110514274869385) (lf 837768490630152236) (lf 110514274869385) (lf 110514274869385)) (node (lf 13134604257418382426148) (lf 7305649324896429572116) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 936845489046913160) (lf 3178813) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1450159) (lf 1117015862219309152) (lf 1450159) (lf 1450159)) (node (lf 184723389923400) (lf 9371954894725486215220) (lf 184723389923400) (lf 184723389923400)) (node (lf 13503584176538449985582) (lf 120959567364166) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416393365) (lf 3178861) (lf 12416393365) (lf 12416393365)) (node (lf 104466222637210) (lf 1008892084880769052) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430150809) (lf 140746616209416) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 120958896275516) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459918) (lf 878300893853155356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1134993975837818910) (lf 17114325151) (lf 17114325151)) (node (lf 9298167940976408625308) (lf 129751768203276) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2089087)))) (node (node (node (node (lf 286727) (lf 2105473) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 878307491057238046) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 1026913080728453160) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 129751902421006) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9740205152082650513412) (lf 3195163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 954870335869190202) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 963886874261880876) (lf 1794255) (lf 1794255)) (node (lf 1612345298024710182) (lf 1261594) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 46732801187861) (lf 3490121) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925860) (lf 1008889885857513496) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 17248919729) (lf 1933420) (lf 17248919729) (lf 17248919729))) (node (node (lf 15944730714125) (lf 3408249) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 8412553052910864777244) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117010369560772760) (lf 5682263784414951669772) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980598971) (lf 130855172161606) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 17249067233) (lf 1335435) (lf 1335435)) (node (lf 11745435815) (lf 878304193193394216) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585337444088905808) (lf 114358739402766) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 147336437276676) (lf 3162411) (lf 147336437276676) (lf 147336437276676)) (node (lf 4228243471) (lf 1135012668542779456) (lf 4228243471) (lf 4228243471)) (node (lf 15906611405) (lf 1135043453861691436) (lf 15906611405) (lf 15906611405)) (node (lf 909419) (lf 122056797306916) (lf 909419) (lf 909419))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465954029718) (lf 9372062965723380514840) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832804037) (lf 8412724220483030745172) (lf 14832804037) (lf 14832804037)) (node (lf 2007267) (lf 114360215797796) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186381) (lf 3441023) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 9371846795140289593372) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846151899) (lf 1146892) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 9445795937305731367006) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 116561319460908) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7896134315035445444742) (lf 9371954888128416448552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 107762072190996) (lf 15369789603) (lf 15369789603))) (node (node (lf 9597722761) (lf 3522869) (lf 9597722761) (lf 9597722761)) (node (lf 26941189365801) (lf 1035944475614822484) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 9371972905825460846638) (lf 16040730831) (lf 16040730831)) (node (lf 139104127639781) (lf 1540156) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 7822176177757792567324) (lf 12953526441) (lf 12953526441)) (node (lf 1540282755446259734) (lf 81372987424776) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 7852433461) (lf 8191345257408394657840) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882882575) (lf 1035935126880305176) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 9372062967922403770396) (lf 4228243487) (lf 4228243487)) (node (lf 12839492374438441861148) (lf 8781496932788888633356) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653501))) (node (node (node (lf 4764852231) (lf 3162383) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966160048162) (lf 1035935128356700206) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399365) (lf 1135006070465789996) (lf 14027399365) (lf 14027399365)) (node (lf 125909316706469) (lf 8117414150532183326740) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1204243) (lf 3375425) (lf 1204243) (lf 1204243)) (node (lf 1581233) (lf 1144037459983581280) (lf 1581233) (lf 1581233)) (node (lf 14027432137) (lf 9150449853951027707962) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 130855172161606) (lf 17114718439) (lf 17114718439))) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688218) (lf 1144000075715149852) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711868617) (lf 96766150443016) (lf 16711868617) (lf 16711868617)) (node (lf 206716776947768) (lf 8781713131959281877052) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 319523) (lf 900805696709787676) (lf 319523) (lf 319523)) (node (lf 70922862567473) (lf 8412499010814847860766) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332690001951) (lf 81373390077966) (lf 53332690001951) (lf 53332690001951)) (lf 14093889002893577273406)))) (node (node (node (node (lf 548899) (lf 70927023808609) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 1008893187278503966) (lf 125906229436549) (lf 125906229436549)) (node (lf 811075) (lf 1144006672784916520) (lf 811075) (lf 811075)) (node (lf 9371954918371161194654) (lf 90169483231246) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 92919001325703) (lf 3440927) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 1116999922454822970) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 1135023662652096556) (lf 1925315) (lf 1925315)) (node (lf 131407143297191) (lf 8117360110635189665818) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237060) (lf 3260747) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516153) (lf 9150368770466037219352) (lf 516153) (lf 516153)) (node (lf 64327135043605) (lf 8412670170690432434248) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753462198448) (lf 140753327095916) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 51129237069837) (lf 3506553) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 7379562406379015110684) (lf 68723570810909) (lf 68723570810909)) (node (lf 6376104027) (lf 81373255860236) (lf 6376104027) (lf 6376104027)) (node (lf 16846250171) (lf 8781650092559614853200) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597603) (lf 141304224751809) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 963877533915988008) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 8265042157312772997160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321425) (lf 9445732842930482954254) (lf 15101321425) (lf 15101321425))) (node (node (lf 13758603405) (lf 3326251) (lf 13758603405) (lf 13758603405)) (node (lf 91277957943850287122137102) (lf 954873085252239432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 8264979110216524578862) (lf 5436465223) (lf 5436465223)) (node (lf 16040943843) (lf 107763951239216) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957885309060) (lf 3539287) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 7379409283991684235292) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 9372062998708729348180) (lf 14295802005) (lf 14295802005)) (node (lf 1859795) (lf 140748495257636) (lf 1859795) (lf 1859795))) (node (node (lf 121506572181645) (lf 878288798956634136) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697948) (lf 9298113862040845713436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9224371956933029675162) (lf 6493992581253686394892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852565098911132447113276))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 126456924258348) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 122055723565076) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026924169) (lf 3473719) (lf 14026924169) (lf 14026924169)) (node (lf 1369121227842879528) (lf 1008923977362178134) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 13893165199) (lf 9297996781644673400884) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590605) (lf 108864805060676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330428896601853558792) (lf 3391845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 9297915703657241051164) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 103363220307976) (lf 14967038151) (lf 14967038151)) (node (lf 16712114357) (lf 8707863098672456384560) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014032031887) (lf 711654512359882780) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 9150341752166807830558) (lf 12953575599) (lf 12953575599)) (node (lf 123709890928797) (lf 8707754992490189996044) (lf 123709890928797) (lf 123709890928797)) (lf 139104664395965))) (node (node (node (lf 13355786375) (lf 3293455) (lf 13355786375) (lf 13355786375)) (node (lf 3288703013) (lf 878304193998700596) (lf 3288703013) (lf 3288703013)) (node (lf 936859236700815496) (lf 1026922976333217836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 134705543946405) (lf 8117504222524730900500) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136868) (lf 1135032463510175844) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1843409) (lf 8486511182484352008250) (lf 1843409) (lf 1843409)) (node (lf 140203773485287) (lf 1704016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10404369013426501156891) (lf 3285391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 7895990175650529263644) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711950549) (lf 107761266884616) (lf 16711950549) (lf 16711950549)) (node (lf 140754200461496) (lf 129755526299716) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 124255955353763) (lf 1008892087766876188) (lf 124255955353763) (lf 124255955353763)) (node (lf 11806492703664705601584) (lf 9298023791147809767454) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 69825364451359) (lf 81373390077966) (lf 69825364451359) (lf 69825364451359)) (lf 141304358985951)))) (node (node (node (node (lf 1204357) (lf 70926889590849) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1116999920575774750) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 8264952085320225423400) (lf 1859779) (lf 1859779)) (node (lf 1843297) (lf 103363622961166) (lf 1843297) (lf 1843297))) (node (node (lf 11342651529) (lf 3227941) (lf 11342651529) (lf 11342651529)) (node (lf 1433647) (lf 954870336271843392) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226382986) (lf 1144031961552699436) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 130857387475110) (lf 120956614574106) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (node (lf 319511) (lf 8265006119719660945432) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 9150593976835685220424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753327751344) (lf 8707655926492527198244) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 51131384569877) (lf 3375485) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187765) (lf 9298023790048298139676) (lf 106115557187765) (lf 106115557187765)) (node (lf 6376087579) (lf 90169349013516) (lf 6376087579) (lf 6376087579)) (node (lf 70926889607277) (lf 122060555403356) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1409359877) (lf 17249018081) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1116999921246863400) (lf 1384489) (lf 1384489)) (node (lf 56629748359175) (lf 8265096200508301541416) (lf 56629748359175) (lf 56629748359175)) (node (lf 141302345474257) (lf 84672327663636) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1216014782356905990) (lf 3244337) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131404458745999) (lf 1035937878545055816) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 9371846805035894243374) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478821) (lf 122057602613296) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838725143) (lf 3277149) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 8412426952121298173980) (lf 8120705081) (lf 8120705081)) (node (lf 134705007206549) (lf 9298276029010826690656) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 8117450194722365145136) (lf 8121131109) (lf 8121131109))) (node (node (lf 990878240020267148) (lf 878300893584719896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 8412724189696705167388) (lf 1564735) (lf 1564735)) (node (lf 68725718605909) (lf 8117306059743079727116) (lf 68725718605909) (lf 68725718605909)) (lf 141304224768189))) (node (node (node (lf 11074183301) (lf 3227913) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 878300895061114926) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 1008901980485435436) (lf 44535120437257) (lf 44535120437257)) (node (lf 64328745918533) (lf 140747421515796) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 14027202701) (lf 3391803) (lf 14027202701) (lf 14027202701)) (node (lf 11879702697) (lf 1135024766928781398) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 9371810779537410097204) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 1605700) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268893333) (lf 3408231) (lf 10268893333) (lf 10268893333)) (node (lf 4094124059) (lf 837755296490553372) (lf 4094124059) (lf 4094124059)) (node (lf 999917328870719638) (lf 120955406614536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547861) (lf 8781713125362212110384) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592719) (lf 85766403620892) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1008893184392396830) (lf 12819325087) (lf 12819325087)) (node (lf 8265136760400524181660) (lf 120955675049996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345000124))) (node (node (node (lf 13355901063) (lf 3277077) (lf 13355901063) (lf 13355901063)) (node (lf 4094009381) (lf 1008913530995081268) (lf 4094009381) (lf 4094009381)) (node (lf 876635) (lf 1008911876090232876) (lf 876635) (lf 876635)) (node (lf 1099004218327990436) (lf 9445723839029763080212) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161240211) (lf 3227973) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1144040762276560998) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 9371846814931498893376) (lf 6107586579) (lf 6107586579)) (node (lf 9372022478413690945710) (lf 1802332) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 9297942725255005323292) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711852185) (lf 120955406614536) (lf 16711852185) (lf 16711852185)) (node (lf 8389615707) (lf 114362497499206) (lf 8389615707) (lf 8389615707))) (node (node (lf 29140078370853) (lf 1135014318951071772) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 9150611968144450551838) (lf 141300197744829) (lf 141300197744829)) (node (lf 105784551419033653416149022) (lf 96766553096206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140204578824415))))) (node (node (node (node (node (lf 286725) (lf 1153061709118423230) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 878297595452440606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151792) (lf 954855485616783400) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140202833862815) (lf 120955809267726) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234829) (lf 1144021519816441908) (lf 7315234829) (lf 7315234829)) (node (lf 1925325) (lf 1117002666804314156) (lf 1925325) (lf 1925325)) (node (lf 61029808136231) (lf 103364428267546) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 1144052856904466556) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 17248936113) (lf 129757271130206) (lf 17248936113) (lf 17248936113))) (node (node (lf 8043618171440365453450) (lf 3539315) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867253227720) (lf 130851011411976) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 122059079008326) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335431) (lf 141304359002337) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 107213658357800) (lf 6912548903) (lf 6912548903)) (node (lf 11953868501719538221060) (lf 8412553059507934543912) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12987084341976450695248) (lf 108861181181966) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1171595) (lf 3457321) (lf 1171595) (lf 1171595)) (node (lf 61026184060943) (lf 1035935129564659776) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 1117018059967332396) (lf 14832738501) (lf 14832738501)) (node (lf 893035) (lf 107763145932836) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 9298167903037351002136) (lf 1564839) (lf 1564839)) (node (lf 121510330785989) (lf 9298276015816687157320) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007699) (lf 8707745998485074772004) (lf 1007699) (lf 1007699))) (node (node (lf 86322065875085) (lf 3359103) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 8412616103305648078876) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846135515) (lf 114358605185036) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 130856782774366) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 107214866432044) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 8486511172588747358248) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181475939) (lf 90169885884436) (lf 7181475939) (lf 7181475939))) (node (node (lf 11745353871) (lf 3424565) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 963886881576763476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 9298167915131978907694) (lf 7449731087) (lf 7449731087)) (node (lf 1639378441399468076) (lf 108864268189756) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14429708439) (lf 3318163) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 6862945485923151052828) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 76974940848136) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 8117504237917893689392) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 963877532842246168) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9298185919634883772444) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556701) (lf 8707655913298387664908) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719069))) (node (node (node (lf 4764803079) (lf 3260685) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802157192) (lf 963877534318641198) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399367) (lf 864790088797028396) (lf 14027399367) (lf 14027399367)) (node (lf 13134604257418382180388) (lf 90169885884436) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 114361021612172) (lf 3277117) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953460905) (lf 1117015865977405536) (lf 12953460905) (lf 12953460905)) (node (lf 184724396580942) (lf 9150611980239078457396) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 122059079008326) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12416393353) (lf 3195245) (lf 12416393353) (lf 12416393353)) (node (lf 137451705696443) (lf 1026906483658686492) (lf 137451705696443) (lf 137451705696443)) (node (lf 15101255881) (lf 6936714436824497684488) (lf 15101255881) (lf 15101255881)) (node (lf 206716776947828) (lf 122058407919676) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 999903581552427150) (lf 837755301926486044) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371810785588751483038) (lf 1144001175226777630) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (lf 70927023726687)))) (node (node (node (node (lf 548871) (lf 70927023841401) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 900827138461597726) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 1035920280117411880) (lf 565315) (lf 565315)) (node (lf 140202699579551) (lf 130851414065166) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9740205152083657170950) (lf 3277083) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 963877535123947578) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 1008922871206674476) (lf 1925327) (lf 1925327)) (node (lf 1612349146650951718) (lf 129752707727386) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675520925844) (lf 1116976278525018136) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995625029) (lf 9372062987713613070400) (lf 51132995625029) (lf 51132995625029)) (node (lf 15906513073) (lf 1949806) (lf 15906513073) (lf 15906513073))) (node (node (lf 33537051025429) (lf 3424633) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117015867253129368) (lf 81373255860236) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816747) (lf 120960238452816) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597579) (lf 17249067201) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 878307491728326696) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 9150449844055423057960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321437) (lf 120955809267726) (lf 15101321437) (lf 15101321437))) (node (node (lf 147337511018500) (lf 3195179) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449468943) (lf 1135014321366990912) (lf 7449468943) (lf 7449468943)) (node (lf 14832738445) (lf 1144050653250650156) (lf 14832738445) (lf 14832738445)) (node (lf 16040960235) (lf 1343524) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309074) (lf 3408215) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 9298167936022699835476) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 8191345250811324891172) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230797) (lf 3506559) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 8265096193911231774748) (lf 139100905971869) (lf 139100905971869)) (node (lf 14967070875) (lf 129751768203276) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 130857722298476) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 117660831105068) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486430125394151096454) (lf 9298185926231953539112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 108861583835156) (lf 15772475619) (lf 15772475619))) (node (node (lf 11879440525) (lf 3359031) (lf 11879440525) (lf 11879440525)) (node (lf 35737416622125) (lf 1117009268907638868) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448463) (lf 9298276001523035996206) (lf 14027448463) (lf 14027448463)) (node (lf 16980484325) (lf 129754989428796) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 8264898035527627112476) (lf 12953526425) (lf 12953526425)) (node (lf 14967038163) (lf 84671522357256) (lf 14967038163) (lf 14967038163)) (node (lf 16980582645) (lf 120958090969136) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030431759) (lf 1116999920173121560) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 9372080982320913285148) (lf 8523341871) (lf 8523341871)) (node (lf 12839492372788973043740) (lf 107761535320076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224522429))) (node (node (node (lf 9597689991) (lf 3211535) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966965370924) (lf 1116999921649516590) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912455598217) (lf 864793387331960876) (lf 114912455598217) (lf 114912455598217)) (node (lf 134706081079493) (lf 103364025614356) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1812111379) (lf 3408193) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1144037463741677664) (lf 1482805) (lf 1482805)) (node (lf 1712333) (lf 9298023806540972556346) (lf 1712333) (lf 1712333)) (node (lf 16040911023) (lf 140750776959046) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 6862972507520915324956) (lf 1548349) (lf 1548349)) (node (lf 14430052505) (lf 7305757404690416893960) (lf 14430052505) (lf 14430052505)) (node (lf 17249018101) (lf 108864805060676) (lf 17249018101) (lf 17249018101))) (node (node (lf 11208532131) (lf 900827138327379996) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779568176) (lf 9297942726354516951070) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69825498701855) (lf 6051198666989325418510) (lf 69825498701855) (lf 69825498701855)) (lf 14093889002892771967038)))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023808577) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810740302977712260) (lf 1008913529518686238) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1614019) (lf 8264925063722461151272) (lf 1614019) (lf 1614019)) (node (lf 9371954918371161129118) (lf 8117360104038119899150) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 110511187370119) (lf 3490079) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 1135014320964337722) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 1144030862041055276) (lf 1925339) (lf 1925339)) (node (lf 130857387704518) (lf 96767358402586) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 86321931657363) (lf 3293515) (lf 86321931657363) (lf 86321931657363)) (node (lf 466967) (lf 9297942723055982067736) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 9298113886230101524552) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 130857723101360) (lf 140753461313646) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 51131384569883) (lf 3539321) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 8265006121918684200988) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241869907) (lf 9445399575458545303564) (lf 6241869907) (lf 6241869907)) (node (lf 16846119099) (lf 129756331606096) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 17249050849) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1008913530189774888) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 9150485872852442087464) (lf 1630279) (lf 1630279)) (node (lf 17248821471) (lf 129751902421006) (lf 17248821471) (lf 17248821471))) (node (node (lf 918820095354028164) (lf 3440943) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524477583) (lf 963880284506996808) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 8412553062806469427246) (lf 6376005711) (lf 6376005711)) (node (lf 16846282987) (lf 108863462883376) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 7822131141761518780444) (lf 8120639541) (lf 8120639541)) (node (lf 16443416725) (lf 9372081013107238862932) (lf 16443416725) (lf 16443416725)) (node (lf 137455329886418) (lf 103365904662576) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 121508719730837) (lf 878294296514854936) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 9371900838335818137628) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1810525) (lf 6936714439023520940044) (lf 1810525) (lf 1810525)) (lf 114852675792886373586534460))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222821) (lf 136352529055788) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453701) (lf 9372062974519473537064) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1212436) (lf 1876069) (lf 1876069))) (node (node (lf 14027202703) (lf 3506487) (lf 14027202703) (lf 14027202703)) (node (lf 1369129474381430828) (lf 1026938375871692886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040845519) (lf 8412580087702768582708) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598604) (lf 114362363281476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1261038683667218440) (lf 3457381) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622809) (lf 9371702679952213475356) (lf 16711622809) (lf 16711622809)) (node (lf 14967038103) (lf 107761266884616) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 129754184122416) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 756690508633669660) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 900806791724892190) (lf 12953575583) (lf 12953575583)) (node (lf 139103322218653) (lf 8117504218126684389388) (lf 139103322218653) (lf 139103322218653)) (lf 139104127525053))) (node (node (node (lf 10134610055) (lf 3326223) (lf 10134610055) (lf 10134610055)) (node (lf 4094042157) (lf 878307492533633076) (lf 4094042157) (lf 4094042157)) (node (lf 647235) (lf 1116994970222805036) (lf 647235) (lf 647235)) (node (lf 1099008066820260036) (lf 114359142055956) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950966136852) (lf 1144039662764933220) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 129756331606096) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404369013426366930962) (lf 3309935) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 8264925057125391384604) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101239449) (lf 108860778528776) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 130855037943876) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1008913529384468508) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705568816) (lf 9150485867354883948574) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 69825364418639) (lf 6936669404126758780942) (lf 69825364418639) (lf 69825364418639)) (lf 141304358985919)))) (node (node (node (node (lf 1335429) (lf 70926889394241) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 1134993976845107230) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 7084387486198430908456) (lf 1613893) (lf 1613893)) (node (lf 53332690051153) (lf 8781496933888400261134) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 13490135177) (lf 3309861) (lf 13490135177) (lf 13490135177)) (node (lf 4228259887) (lf 963877535526600768) (lf 4228259887) (lf 4228259887)) (node (lf 14027432133) (lf 1026943867054456876) (lf 14027432133) (lf 14027432133)) (node (lf 1071983720075411622) (lf 122056126218266) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117110136283283) (lf 3244369) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396149973103722518) (lf 9298023787849274884120) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12544308438262509764628) (lf 9298167929425630068808) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007733) (lf 7305757420083579682852) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569869) (lf 3391869) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 9371810766343270563868) (lf 106115557187741) (lf 106115557187741)) (node (lf 8255135771) (lf 96766418878476) (lf 8255135771) (lf 8255135771)) (node (lf 68727732019293) (lf 9445732885811436437596) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483101701) (lf 17249018049) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1135014319756378152) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687948871) (lf 8412670153098246389800) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248821457) (lf 6936669407425293664276) (lf 17248821457) (lf 17248821457))) (node (node (lf 1216014783430647814) (lf 3309873) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 855780697969049742) (lf 1117002671837872200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731143) (lf 9298113871936450363438) (lf 7449731143) (lf 7449731143)) (node (lf 68726792429613) (lf 1441840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3293533) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 9297870667660967264284) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 9372063005305799114848) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131093) (lf 107763951239216) (lf 8121131093) (lf 8121131093))) (node (node (lf 990895282651873428) (lf 878304192119652376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592315) (lf 9150593952646429409308) (lf 4362592315) (lf 4362592315)) (node (lf 51133398294557) (lf 90169349013516) (lf 51133398294557) (lf 51133398294557)) (lf 139105067180253))) (node (node (node (lf 13221666949) (lf 3326217) (lf 13221666949) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 878304193596047406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154308) (lf 1026916379263352876) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 59930162274341) (lf 6493992585651732906004) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14027202697) (lf 3440955) (lf 14027202697) (lf 14027202697)) (node (lf 11879702697) (lf 1144031966183538774) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412361) (lf 9371846808334429126708) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291503) (lf 129755526299716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893321) (lf 3424615) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751533025091610) (lf 864776894657429532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15101255893) (lf 1114120) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 107764756545596) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771350710796430) (lf 107212853051420) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 1026907583170314270) (lf 17114325179) (lf 17114325179)) (node (lf 9298167940976811344028) (lf 8707854071681992327180) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513899808129212))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 1026927929504596020) (lf 3020201997) (lf 3020201997)) (node (lf 1486246157188972610) (lf 1116998268757737516) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9003074083391570215076) (lf 122055723565076) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 945840594210685075) (lf 3260741) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 101716973625493) (lf 1135043454868357240) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 129757136912476) (lf 17248936173) (lf 17248936173))) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 9371729701549977747484) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711950537) (lf 9445723832432693313544) (lf 16711950537) (lf 16711950537)) (node (lf 8389615675) (lf 8781587036667273412678) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528357437477) (lf 1144021518205829148) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728441) (lf 9298275992726942973982) (lf 141300197728441) (lf 141300197728441)) (node (lf 105785658228184424664121374) (lf 103363622961166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140204578824383))))) (node (node (node (node (node (lf 548869) (lf 1153061708313116862) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 878300893987373086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119024) (lf 963862685005742120) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202699612375) (lf 122055320911886) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9740061028098481635332) (lf 3522841) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 878307492936286266) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679499) (lf 1135017065582231596) (lf 1679499) (lf 1679499)) (node (lf 1612349146651181126) (lf 108861986488346) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 702645107706527768) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569875) (lf 9298167925027583557696) (lf 14698569875) (lf 14698569875)) (node (lf 16040730801) (lf 130856782774366) (lf 16040730801) (lf 16040730801))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 7822257242551085383708) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008923978503880856) (lf 140746616209416) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599019) (lf 8781650087062056714310) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597575) (lf 141304359002305) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 878297596123529256) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 9150422822457658785832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1585337444088922204) (lf 8781541969884674048014) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1269899) (lf 3506473) (lf 1269899) (lf 1269899)) (node (lf 3154436111) (lf 1116998270033264704) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 1135032458745249836) (lf 15906480325) (lf 15906480325)) (node (lf 7449960547) (lf 114360215797796) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 9371954879332323426328) (lf 1564823) (lf 1564823)) (node (lf 121510330785941) (lf 9372062992111659581512) (lf 121510330785941) (lf 121510330785941)) (node (lf 1666398940121808978) (lf 108862657576996) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 103914386186389) (lf 3383707) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138589) (lf 9150485866255372320796) (lf 106115557138589) (lf 106115557138589)) (node (lf 14832853147) (lf 120955675049996) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366109) (lf 140752387571806) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 107215269134380) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023044231) (lf 9150593959243499175976) (lf 127008023044231) (lf 127008023044231)) (node (lf 15504023779) (lf 96766955749396) (lf 15504023779) (lf 15504023779))) (node (node (lf 13892837519) (lf 3473717) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176664227982) (lf 1008922877850550356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448519) (lf 9371954891426951331886) (lf 14027448519) (lf 14027448519)) (node (lf 15906726117) (lf 120958896275516) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642887) (lf 3375457) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 7084306414808068325404) (lf 12416622745) (lf 12416622745)) (node (lf 1540282755446358038) (lf 76974940848136) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 7852564565) (lf 8191291214212866113584) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870927) (lf 1008913529116033048) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 9371972895929856196636) (lf 4228341791) (lf 4228341791)) (node (lf 12839492374438441861204) (lf 7305757406889440149516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719037))) (node (node (node (lf 1543626759) (lf 3293453) (lf 1543626759) (lf 1543626759)) (node (lf 3959808045) (lf 1008913530592428078) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614601) (lf 1008905279020367916) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497681093) (lf 96766955749396) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 114361021612168) (lf 3309885) (lf 114361021612168) (lf 114361021612168)) (node (lf 12953460905) (lf 1135030260728823904) (lf 12953460905) (lf 12953460905)) (node (lf 184724396580936) (lf 9371972909123995729972) (lf 184724396580936) (lf 184724396580936)) (node (lf 16040943847) (lf 1622086) (lf 16040943847) (lf 16040943847))) (node (node (lf 828746454143238280) (lf 3244397) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004373065261210) (lf 1116978477548273692) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711950551) (lf 8117306057544056471560) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756607032) (lf 129754989428796) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1335331) (lf 878304192388087836) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 6862972508620426952734) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 140746884644876) (lf 69825498701915) (lf 69825498701915)) (lf 14093889002893577404510)))) (node (node (node (node (lf 286739) (lf 70927023841377) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 954870333990141982) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1116985074618040360) (lf 581699) (lf 581699)) (node (lf 9371954918371161194702) (lf 140747018862606) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9740205152083657170948) (lf 3326235) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 1008913531397734458) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695883) (lf 1026937269984591916) (lf 1695883) (lf 1695883)) (node (lf 131407143526599) (lf 130852219371546) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296204436) (lf 1134990677302935576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327672045637) (lf 9372081002112122585152) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248690353) (lf 2097280) (lf 17248690353) (lf 17248690353))) (node (node (lf 51129237069845) (lf 3449251) (lf 51129237069845) (lf 51129237069845)) (node (lf 33538661785629) (lf 9297996768450533867548) (lf 33538661785629) (lf 33538661785629)) (node (lf 1117015867118911640) (lf 6936642381429482881036) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816731) (lf 8707854109065387671632) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 900827139132686376) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 9298023796645367906344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 122055320911886) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 147337511141389) (lf 3244331) (lf 147337511141389) (lf 147337511141389)) (node (lf 61026049777679) (lf 1144019867797536832) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 1144052852273938476) (lf 15906480269) (lf 15906480269)) (node (lf 15906726115) (lf 130852890460196) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 711654505984540700) (lf 4362543157) (lf 4362543157)) (node (lf 14832803989) (lf 9371954912317672259668) (lf 14832803989) (lf 14832803989)) (node (lf 2056419) (lf 8707854084876131860516) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730843) (lf 3539327) (lf 121508719730843) (lf 121508719730843)) (node (lf 864795044787683484) (lf 8412670146501176623132) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 14698569883) (lf 130851279847436) (lf 14698569883) (lf 14698569883)) (lf 114852675792889672658288700))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 123158389325868) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 9371972902526925963304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 114359142055956) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026924173) (lf 3408183) (lf 14026924173) (lf 14026924173)) (node (lf 35737416622121) (lf 1135023667417153620) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 9372062977818008420398) (lf 14966972615) (lf 14966972615)) (node (lf 15906676941) (lf 130854501072956) (lf 15906676941) (lf 15906676941))) (node (node (lf 1261021641035644936) (lf 3514795) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711688377) (lf 8412471988117571960860) (lf 16711688377) (lf 16711688377)) (node (lf 14430134471) (lf 90169080578056) (lf 14430134471) (lf 14430134471)) (node (lf 16712114405) (lf 8707854091473201627184) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399830) (lf 1135014318682636312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 756691601769955358) (lf 8523341855) (lf 8523341855)) (node (lf 139103053766813) (lf 8707745985290935238668) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3244303) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965354530) (lf 1135014320159031342) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13490495625) (lf 954865381221548076) (lf 13490495625) (lf 13490495625)) (node (lf 134706081079461) (lf 107762072190996) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 1035953271707844708) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206729) (lf 9371810782835944980538) (lf 15101206729) (lf 15101206729)) (node (lf 17114718415) (lf 120960238452816) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404224882845128286226) (lf 3162479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 7379481341585722294300) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711868569) (lf 103363220307976) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 120959433146436) (lf 16712114361) (lf 16712114361))) (node (node (lf 15235063971) (lf 954870333855924252) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 8264979101420431556638) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69825364451415) (lf 6936642382528994508814) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1106053) (lf 70927023611969) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613922) (lf 1026927928028200990) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630403) (lf 9297942731852075089960) (lf 1630403) (lf 1630403)) (node (lf 9371954918370892693662) (lf 96766553096206) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10268778629) (lf 3178789) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 1144021520219095098) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794187) (lf 1008923970718318636) (lf 1794187) (lf 1794187)) (node (lf 130857387704486) (lf 107762474844186) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (node (lf 516135) (lf 8264952076524132401176) (lf 516135) (lf 516135)) (node (lf 12544200348022960848916) (lf 9371900862525073948744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153052362329948336) (lf 6936768495413189017636) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 95507501207548606221221916) (lf 8412580074508629049372) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8255152219) (lf 84671790792716) (lf 8255152219) (lf 8255152219)) (node (lf 9372081034554964132026) (lf 130855843250256) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1089541) (lf 17249050817) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 1026927928699289640) (lf 15503515783) (lf 15503515783)) (node (lf 56630151028807) (lf 9298059825442386935848) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101305041) (lf 130851414065166) (lf 15101305041) (lf 15101305041))) (node (node (lf 1171471) (lf 3178801) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 1008916280780783688) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 9150422825756193669166) (lf 7449747535) (lf 7449747535)) (node (lf 1126030764565946594) (lf 114361021104176) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 2080579607) (lf 3178845) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 7895918118056491204636) (lf 4362543145) (lf 4362543145)) (node (lf 134705007206597) (lf 9150612004428334268512) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 8707709976285125509168) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730829) (lf 107212584615960) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135011022429913244) (lf 8265105201110486532124) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 53332555817045) (lf 7231862344203410636812) (lf 53332555817045) (lf 53332555817045)) (lf 141304224768237))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 138551552344108) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 9372080988917983051816) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162520133) (lf 129752305074196) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11879424137) (lf 3522871) (lf 11879424137) (lf 11879424137)) (node (lf 1369129474381414440) (lf 1035945575126450262) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14966972559) (lf 9150449850652492824628) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 120959433146436) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683667202056) (lf 3539301) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9150449853405299277976) (lf 783712100156801052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14430036119) (lf 108860778528776) (lf 14430036119) (lf 14430036119)) (node (lf 16980549845) (lf 130853695766576) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592731) (lf 878294296783290396) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 954849988058644510) (lf 17114341567) (lf 17114341567)) (node (lf 139103053717661) (lf 114358605185036) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131228))) (node (node (node (lf 11208351879) (lf 3391763) (lf 11208351879) (lf 11208351879)) (node (lf 3288702989) (lf 900827139937992756) (lf 3288702989) (lf 3288702989)) (node (lf 745551) (lf 1135009369000722476) (lf 745551) (lf 745551)) (node (lf 1099008066820260004) (lf 8191345242015231868948) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14161191059) (lf 3178821) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741415444) (lf 1117019164512288870) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6107603027) (lf 8265042170506912530496) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485231) (lf 130855843250256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404369013426501148690) (lf 3342703) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504365) (lf 8412499009715336232988) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711852233) (lf 114358336749576) (lf 16711852233) (lf 16711852233)) (node (lf 8523849851) (lf 140750642741316) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528088969251) (lf 1026927927893983260) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806492703664571351088) (lf 9371846796239801221150) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 69825364418591) (lf 8117261024846317568014) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 70926620958785) (lf 1597573) (lf 1597573)) (node (lf 1026919682362613892) (lf 1135014319085289502) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 55531042054213) (lf 7379535391378320605224) (lf 55531042054213) (lf 55531042054213)) (node (lf 70925010329693) (lf 8117450176030667472910) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 13490266249) (lf 3326245) (lf 13490266249) (lf 13490266249)) (node (lf 3288719375) (lf 1008911878976176192) (lf 3288719375) (lf 3288719375)) (node (lf 14832771277) (lf 1117015860944044076) (lf 14832771277) (lf 14832771277)) (node (lf 1925227) (lf 129752707727386) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 3260753) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 9371810764144247308312) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 9371954905720602493000) (lf 14832804051) (lf 14832804051)) (node (lf 958563) (lf 8117414159328276348964) (lf 958563) (lf 958563))) (node (node (lf 10478164998020038606868) (lf 3416479) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139101174472891) (lf 7822320292945868685340) (lf 139101174472891) (lf 139101174472891)) (node (lf 104576584825608357357961242) (lf 103363488743436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 129757136912476) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630585349) (lf 141303956119745) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1144021519011135528) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 9298113868637915480104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942032) (lf 7674539170375017906196) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1216014783430770703) (lf 3326257) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176731410598) (lf 1135017070347386952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5302181903) (lf 9371900848231422787630) (lf 5302181903) (lf 5302181903)) (node (lf 1639370194860933164) (lf 129754184122416) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429659287) (lf 3162463) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 9372081019704308629600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131061) (lf 8707746005082144538672) (lf 8121131061) (lf 8121131061))) (node (node (lf 990895282651873420) (lf 878307490654584856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 9298167905236374257692) (lf 4362592303) (lf 4362592303)) (node (lf 68725987057749) (lf 8707601870102859120652) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221))) (node (node (node (lf 13221798021) (lf 3178765) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802173604) (lf 878307492130979886) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1477220814650114056) (lf 1116988373152940076) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 64328208785445) (lf 6936714443421567451156) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 96766553849992) (lf 3506491) (lf 96766553849992) (lf 96766553849992)) (node (lf 12953460911) (lf 1026943873429831776) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076936) (lf 8486511179185817124916) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503584176538450182222) (lf 130855037943876) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101715094446217) (lf 3457383) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001528627387) (lf 900805692213264412) (lf 138001528627387) (lf 138001528627387)) (node (lf 14430150857) (lf 129751499767816) (lf 14430150857) (lf 14430150857)) (node (lf 16443416757) (lf 108864268189756) (lf 16443416757) (lf 16443416757))) (node (node (lf 999886538786652302) (lf 783712106397941788) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1035914782559272990) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976811278492) (lf 9445723834631716569100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9335178535360133824700))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 1035935128759353396) (lf 7315234853) (lf 7315234853)) (node (lf 1695949) (lf 1135012667535654956) (lf 1695949) (lf 1695949)) (node (lf 1099008066820014244) (lf 129752305074196) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 1135043458626453624) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698586323) (lf 9298113881832055013440) (lf 14698586323) (lf 14698586323)) (node (lf 16040960209) (lf 130856648556636) (lf 16040960209) (lf 16040960209))) (node (node (lf 6862900449933387776138) (lf 3424627) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 6862999529118679597084) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101141145) (lf 122054918258696) (lf 15101141145) (lf 15101141145)) (node (lf 8523833451) (lf 120959567364166) (lf 8523833451) (lf 8523833451))) (node (node (lf 55528894308389) (lf 878294296917508126) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 810740295393443880) (lf 141300197728433) (lf 141300197728433)) (node (lf 105785658228184424395685918) (lf 107761669537806) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p33722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2888c7a905320674887c6c11f9e02ba886d0fd1279442e7e786c0a2131bc44215107928a22f286cc04521b1441602e84a50a7210b2881c2251f61440602080b121ff3f3c35f50fd928a25aa87dc4a90169185e02f84308c27185c2458612a1f3123424a86108ddf1bbc374849aa0930f7482450f780a611bc2184afd86a6098a571c11f15570d1c186486b90d6265c42b4aa7954e2aac57e8ae2a19b36740c98eb8922f245c23e4a2191f2246a50ec86911d2248a509c3db06c5216e4c3885a94070c0413041e3a19a02946fd80a71d06028c07290f703c6077c75d81c9143a284c510880f1eb21c0c1608ec1055a280a87bc0a3014a037c0728019004213c4877834d06960282848d091134943d643690f393322592247c0a3014a027406f41e3892e029c24780a50c2a183c2aa81e2a1e314bc0dc50ef87ae20b420350ed8ad21862875c16b06b943a6191831f03b9439e4d389a4954f2aac55350e58b3607240b850e3864e101a870c0ed02e1437e86980ac91f3266447c50dd82e2436e7eb885ea1b3435405550d78a5e176a86ac42521a721a447489008cff04e433f50d1927e265c48c48f391e623d44d148c5931e23127bbc41f1eed433e08482f491b3269c46c50cd89e640ba6a6c1931a99432e7a490c99e86115479e50c785d20392862c22f0d31413e117904ea18704ec27a8548a1832b9c17a50bf84be0c94203506f8e7e41ba85ec5530c2142ee278858ea1730d4404d8166a16f147c39a50b587aa101a837c33520dd0b1e1f086f104560b1a859c353207542c6192831f04c52c0604f858e953f2a7c58050af86a61dca856c4391dcd42ae39e8fc7206f1da4495d09112553f8e123831d1fc62282557c13b1f8d2a7e54f8aae9b33066c6cc4e9b8056006410c830e91973a6c81b485390a6232a854c08102cd429e3c28800924b267c4924da59b46368422a8da49d3703fc05380a31d35429609c90a3a1021da2850d07f02a5427e1d39082a13b04dc0aa509b8e7a1da284cc3a90686425e3ac830ca12b0214826509382d63a2a848c9a71311423e3908546a0ef0cfc83b48a592f22292466c79106d5215618e88cd10aa42364c487689ccb1cfc3b44aeb820a3992557caaf103e2baa845c8ef131b263c4c65089870641c2843c3d7210b0bac203471f8ed21c7c344508385d61012840c15520ff21444c94a9f9026205454f507d89e21c6a83dc6f1058141e63c287d8a0ef093483ac76920e722944bc899091870d0c186484f9186213c4c58768a0e30cfc39f81fb20df1da41798ae7a096262a555caab15ce206c54f4aab9032207c555506d842a07ec722506b842a07ec75650699186213c47683eca0cf0f8c0ee41e387aa07720efc1df064e078a74dce9b033241960c78d96a06f029c0519036a0af415c17a4e6b8e5e1f5a71ece3d032639aa831c08101c141863ac87daa0bf214c4795037a06e38ea82ec6370bb5416e279863e9d37029c0518e791d36062c6ed503da07a0552440c98f1101257e4bc895ea0b31d4c1a48772a0ab215482a5057a0a605424bdc85512f61c9a82ac92b1f8d414e825887ea0a30c8418f88030e5e1a5a827c6470d31413621c8d74a097267c46150498f222012823c855119a0c72822c8ef1147263c4514959934e2562821c0851a95410618e8fe310f940fe11a86ed0d3540f6440898f11dd40ee3a68772a0731d7418750379b1a22160c98e5090a3214444250358f221cd2161c643058540ce0108019206305840504dc584fa09fc6e24db39e360a146d94afd903a2bf2817c0a501460392816c959134e21f2815c785100940a60fe8246a04f25644d388a0a04b0a1435286c0a047269c49550218f0a200a161c4390d150b0616083250585407e0f6823890f725cc43d47e18b4e06023eec7e10e521f7260cc33b066a30623efc7570fbd19fe1df83f5063a3f8c47546798466193c34b44098cf21cac33f440588120c7c202501d986230ac4098c2ca03703d40c050198eb619d280bc82f07ae201280ac35104c5404e2a9844a9f7f259c47dc98711f522d602c8fbe85670acc18e88b5131e2342226c41708992c065808ae3102e2a9a132c22f0d350986130832104c9404611a900f8c8e1a5a806c043051202b4805c2d3201321844cc88b8a00f265c455484b815a218c42588fb084d40162e5900390ca40064b9893a9fff103432e84269163103432e804b084d213642688b09ffb1ab424d4ffb80961034213820711fe22764a2889c915b26644564ff9854a02f244bcfd9112d3fde05e8fd39fa622b27fac6770dfe1a5a7f9c5ad09353f360218fcd01593fc6025824108ae01940454fef8d560a841354fed869a101a7f5c5470e4e24b47f4c99f12f9240e4cb89029fcf1a9435f4fe5863a23047f1c9a711993f46019801d1fa13f86455899710bd3f7e03580bc904b0f8c3c288249fbb02f423c826a9fb7217c7ecc99710d53f5e4cb88889fab222c7e9c99910d93f4624e842e9f9f25ac4a288669f9b0814431889b930e226a7e5c31506320fc27e4c5bf0e861eba4a6c94f12993f1e27a8546904b181441288049f8b08bc1954fc389b203227e0c20b042200d27dfc4a9085d3ef61e083f49f7708d434e4fb9845e1a5a7dbc55b027e163a7dac6430cc53ece197820107060bca7d8c6430d113ebe19783391631) (ReplayFast.packedGroup 6 0xbc0974539935626343b244b1882a1274216408f8962023c77384bf1c3512c60478ee709763d9425891670a7206240478ee7097a033c6b88ecf1b9618cc6df4dcb9b3e3b1c0c98e849ae3459c06980cf09620b2429c8189014a023c77384bd093e168431785db0bbe1d5c3cc8d7120f2031438184050fb21cbc35a87fb09361bec8628de504f23b326b8c2c91ed6372c6b88f39224914e60478ee70a7237c26fbc85910c326644304df189763d9229cd167019e14e24b5c419093514e60478d9f1dce459c04785391ece37c414880af08f2219c4a2896b0d821c0c6fb4ed1882a017c2174df79da21e847634539811e3d9c0478dc922ce034c773808f0b4218bc2588df1093e11e414880af10ce25144b586c10f3214e47ae90d508ae35ba29cc5a10bb2177c05284150a72126c0dc86b503aa18548a686f722b137c625e8ece9bd337c40ca819b1bd137c66f8818d1bed44860539120a26b2a845588813155111d6024847708ea14442e68425127724ec4b988fc934f16842ed49a5934a269c4a38628a21f1e3c40250f18f521b0280dcc531892204c62b48ab9cfe14447b94879a2be22aa047cee7011e21e2747c3db06cd22f63b881630b1121e625d8f02811f459c77384bd097e12c4047863310f222f470481891b7e033c6cb4dbf8b5a075405281830c2a453489d4d979b7e06740ca8d969b7f369c0c88e88917b22f477f819d1b5d21e60c4849f0b42177c2ed875710f241e46df87030fb21ad43fd878b0c1e05142978e8f0146126c018818503ba0c941ef81109d1f36240cb8dea9b7f1d5c16480a50e0610143ec872f0d6a1fec24d801f0066105406780c50df6406486282191bca0a1c147828d1b7d37965128a47059e290243cc5a11c1a21e40678dae90f302940c48191032e3a3c72c81d52035023e0478ee7097e3822088c72f0d6a1a6437d408fa2ce033c43c808f0222459c6d6828d1dfa0b2438184050fba3c4c1f587a518fd21e643c81c522ce18bc24f808f02223b9c25f8e0b1b5a07541468e8d0e063c4c1f58de50f320d6c8b44879a2ce18bc2d0849f011e044477384bf0962185443c8e0a9bcb16846f24fad8a5e176243cc0a50de2032401386ee8ff31cd48a8841b0935023e08891671dce12fc04787f908f236248888e048ff3034c38184790ff2356c8888d448ff30a3c16484050fba1fe48928db107d631fa3fcc7a30f523c02047c28f0222459c77384bf08f21fe40478d89221e1e8c3818e0e811f0714317849f051e11e40ea808f10f21b044b5894510ce034c0578d4490f3127c25887990f46454c0698d62811f0a3c23c8477011e1b048928963226a365a047c0a50b4212c43cc9153011d1fe631785a1051e12fc2588479225618543fc8d8922e2383a3fcc49f051e11e406987f91a8a45c46b147f9814a0b24202828f011e44946d883eb148e1bba047c4b10f321e8c6d8808f10f23b82088d1671dce04443fc84bf097a22f4788828f038a11e47068daf1dfe07543d48e8f22861b023fccee7097a12fc7068ee722ce044406784bd097e38dc31785a1097a0754788849f051e12f46f287990ff137962ec90f10bbd04468b38ee7097a12fc08888bd819e38da088cee7097a3eb40888ee7097a22f414787f8917b12f43d48efe8223459c7738111019e12f425f8e3682233b9c25e84bf1c1a3b9c25e81111f5921e622b90d482233b9c25e828f02221fe66f28479221d044677384bd1b5e459c0698ee7097a358425891670c5e168424f87990bb2177c3d1828f0c2a3b9c25e8039015e219c4318945130e22f443c8f15014a16843fc87f30a5e06e472c811105aa0a6c8ac41118a160e1c8ad8110a2e70fac1cc495d931e257245fc8e9117d45c63d1910ea2d7005c8b550d78c5a435a4bec97d0e4d45a623b9168a2df01540d2916d81ea04c28b5c025042922564a78894a2d30e640b98fd711c5459e8b38ee6a2a7454c0ea912aa2cf12cc77951658ff61cd28b1c939123525964b289991235454e052912b03b6454a047c4a522c5023604780010119458e20a91630bb1435602284750bbe17640c4850b21aa02c28b1c5370a4a45528b0c98710f125264c68948911322248afc99711ed24be4c7892ea2bb08ac15f51598192008c8ac515b81d645661b28186a2671fdc89951578c72177a8aad1510935454e2d086310fee176430784fd0a5a454424d841b0e6a0d8c3cb51518d6a1acc39a512f814a44ba7bec017004a08627bccf871efa13047bc4f87896e12d47c350798b4244ac83c8614a29f00c424d514d8ffe18528a5c78b06c9452620d8734a28f0d3420051458c3e172a8a1c47712c625ac4cb89451112219c0b880030161450617e812ea27f401c4b1513d82be0caa89dc79106c923964b988e490d323a4434513991720b5289bc8ab132e22da49cc999127144d64cb888906b605ca891c4db224544ce31a8614a263168430a512f819244b603680e8a25716843fb86310c2944a63ab87d8a24f136c07347e1814e03d43f0512580723d6a891c2c901d1448607a85ad0301447e01c80aca23b139c16b910712413d6e23c91129e733ce488e828d1eb544767b58f3985220a6479c4bdf97aa11145ef511b84b2028288cc0390115445e09583a7025d22364b9888c8f8f014c05047bb8f761f1c39a511580e6118c2265113a216)) (q (ReplayFast.packedGroup 6 0x493626088d0a497142439a5249883e2a8a15cc2b905760caa923c1d903b60caa922c1a9248703d40c25241893606143c98364a47f16842ec523d90b22184895523b841a00d2470c35d11c21c9a91cc6390bb145060b19140a46f0aec89752358d5609aa919c07500ee0caa7b5c1d31ed548c68fb849aa04f08948139102a45f13d42a38519124a24b2916c4a70a6610b2915c025043548a682388a10499489e8a88ff2a44b058c0ad832aa4473f4c05f520d882e4832818c04f2061488602880a104ae039290fc1590655487603e832aa43703d4027852f02c204aa7edc0bb1fb602aa90cc6ad1fe7029c7f9521787b6452a90ac063011147ee8fd80aa87b308ac1ec82c4a427187c2e34fdd853e07a47ee5211895e483e02b80b4a41b1ab4882520ba1a645f243dc87b10c9482614480aca40f1504285858aa40b07244c151f9a3f23f7a901c34b04bd480626181c9017d47fe1048034a3fb04a43af812aa3f7434c21351f990da218405651f78d621abc39a51f5842a0864337830ca3e709f48c5c6ab03d2462a8f8c2770d56447c4348916826704cc10151ef9e721cd4358849aa3db1aac46851eb8d5623524a0c8d5128147a620a84a70935479e11d808aa2b7129c8ad51df8986477a8f2c02f0431456e3388ed092b7456c186413385da04b6099801b025924fe2d787348d13190c11286890e8e256c49f866292d71f3c3de8f3912d61cd2870c18b21c13fc61448ff11bee447a8f1c1990a2243628f0c8f910b646e68dc911ea3bf072405d51dd9fb247228b8c05f0ce245c28edcfdb1fbd265e433885f109a3f644cb51d9801602f28ebc4a708c619c48ba51d5808607a40588fe19fc23fba8e9c511084947468e491cf90da218405751cd80be19c4219480987ba1e4440451cb8cc6255448751c9853e3f7a8e3c4c5055a404a8e2c95f119d470e2998432a31f13148c7488f8b36245c4478170a3831ac435791bf8a4214c439a51bd920221a405551bb8aae05228dcc04508ae3de48dbc1fd084d46d644a89ad0fd546ce3ab87da8173002c05c51b188c222d28d7c7f70c1d46b6076818f02e146ae7ec80baa2d301642569168a3531d6c29f51a78f421b128d2c75b0cf91aee35d85cca34707a41354ff389aa3fca8d0c42d233f1d6c33b519d8f421b028cdc563089546662a98448a32f0a7c7fb886d01793fde45686a5053e2354009826a9d370a7c7fb8e9aa32b115c2125191a32209aa8c9c9370b9146464598916a31f018c7fc518d92a6256a8c5c2ad04d546262c98916a30f07b401a51858b3205ca294c5290e69460e0cc80410161460623d85caa2ff19ac3398734a2fb1444214517b8e9e191c33b5179a0be1c9a8bbc9750dc1456628585c8a29b16640768174a28703d40c0512b807202aa892c59b1305437603180baa1ab0a4488f507989a2112a809c06301793fd647987ae9f0f134c03c80c89d371a9414f826c9be318544cfc79107ba0d924cec2a51fbd00260e490e5001202ea4ccc02f0251096e35082a50dc5030600580c084a7094c12d832a932f02f4005826a931f00e48a1498789aa41e2425c045109526163238ff49307010486e4981896644924bfc4b321a925f61a18e9a92f310348ac496f89aa4532442c18b1109253e2679012884b10342124429881a10a2211c40d0845109e20684268887103c2214441881e110221fc40f087d24466f884b31f0d23d626a912a91c323d447048a991ea22a2443c8f5110d23a64c7891090ef263c43b48b391d222ca44fc8e9113d223e474888e90eb23a443a48d59332235200ac999002922664cc88988b3f253c2cf4931929e24c2493c94f124d242e4a7890a9123253c448495592f22552484c9791211254e4cf897c81e3267c0784945933e267249fc99f12a5236e4cf88da91cf25144734849930e2122483c987120d23464cb88d0908b265c4224935932e25ba48ac997127d1c9e4c287269227260c393491192fe1c9a487c9810e4d167e49a859e88fb244c23e490d922211f246ac90f08f9234e48a847c91a3243423e431d91aa0c72467c8d3063921de468831c908f233c18e40f190ee03c200ac847002921264248014908b211400a4fdf897e3f7a8bac053085d43de20a90f6a1f7028c87d4617882a185a60cc33f1831060e053818282ff029c0bf4185814e06120c3c0a7030d114620b84508893105c2244fc3814a3f0a064c0a501913ebe19d8fae8303029c0c045098832142205ac0a3016910b620a842c9f671d247d9444f882e113a225c4170895194e20d8652885710542154433882a10ca218c415086110be20a842e92e720c485948b5882a22d24a1c973128543760c580ed21ba02c2882c4d109353ce62d28f38a17b105c2309104a03f133c85e42b5856a407a4bac94512e945c62529169882a14ac21951018d4a0a1488051678fca1b8a8afc053094a1054295846f0859456e02d8218a2b3011414b865d109501be03780710655454e35086e2a28744640448fe3867a3f8a813d027048d44ee7df86bea24b00e4892485d91d22172892d0d51236218405550d588b2138a7f4c7550fb13e4e20a84a50a56017c2164f7980ca446210fc31d0e4e3fa44674217843e007410b4f6b83a20caa79cc5a30e6937c67bc84bb097a3e4a6dfc9890ec9235e18e88f511ad222e4cc888a9ae3) (ReplayFast.packedGroup 6 0x3ec29d3c4ab092a1b242f0444180ca11029d2c29101593d6e1488f5aa6671cac29f52d99fca4bc24a7c41708c2253a95cc0790e43105c4a7451da66602ba28bc5a109564ae218ac51d0e42145a0abc33325b1053e0ab8315029d4e8e3bb87e6a43b01ec90e53a1895210b2960c1ad25814e7e1948262a73b131c264855aa73726543b44f959f2a11547c45399832e3b329cbc5a1099e183a9cac47102c2163a9c9cfb70b094e46032845701110076017801d025d35c602d8d7104394e3e83a8246a71b03346f1538b89ea14629c1c3d527054e2646382f6a70f247c2705105882e4412435c063097243744359368843f190c10f538580f2134c2255383869a100a8a7d14f03094e06230842aa6ff116c270522b802e48aa9bec4b709c54dee57382f6a6f3016c097802f04354dde252805308654dd60e490dca6e7065c0555371836a04b29b7c73d0ecd38d630283e3100d384e7098e210cba38d2631c4ad036e02d25aec341026e21da1c7d17f00be10ca1bec389071e0df46684b5998c631945ac836f16b93196631837306f23192790c28505023d9a636c0ed00823c840ba4c6396b6318c1c28c6c98d74dbc63f8c6b06de31da9b7d36f18da0dec632536f86ea0e1c631536d8bd648ba9b5c55b08e6161278dc1251e354da622d803f01114d9e02280aca6cb12e405e53638f9a17729b0c91909c54d7e32e8dcc80133f5c7ec84c3001141fe83f8154a3f701148fd535d828600d279bc68f08a13c86446886501613c6e3af830e9e2f0a6414b8f1685273c8479b82931e353c8614682891e4136f66de865d1bc54d6e4a289a8a6b30efc167822320894d5e2f48fc6a6ab439c4a35353897202fa9a8c4b909c54d3e2718049263d49de39f9276a69b23644cd534b808a437c21253498966138a9a3c03d268b018c045534380b604a29a0c0ed031a480499fcfd521c911162ad84450b1d4cf620b9279129e01e406f533b8d4212dc46851ab80c646ac42f45ff838a15042ff533985221b0299bc1c50c214cd60cc93232667400c2e453318b2612d446a45e38ac2112a2eec5dd0906178a997c285015902e613c829f05aa22e445b88ad1fb202e493f532d850a442e88580b0a65701ac21f51ad8b3246b25f9c3eb17e54ca649d85c8a233287427250138072018c80980bb223202241e581370596088c4c7532782be0bec09453258d4a09ba991c041033202aa990c065087d4c7e5108424a63b011405546bb881a011428881990156217c431886511a223ec80086bb08514c6e00b9319835a02d2822c33720894c5e23480a10ade112a98ac22504954c4e82c8214a6231cec3b2530f8dda08d434b530d810a41da985c1390666054443e887f2046412c2a3872105e94c262d68182846300d4118832aa08b093482283f4a60f1e1c3c4849aa45b0174230922ca60b03140f25303879a1fa2980c017004a087297fc2a104d94bf622a84e0a5f71054252849a9097103422d884aa5f31e0c1ae52f78e8617143d752f5874e100a979c7770fd14bc63a18339070e433a977ced70f423b72976cf0b1e1e1e8477d52eb90460f843789020a5d31cf40a8907fa0fe1d9a973c81107860fc2972c6eb100d4b8e1e083f0a5c31bbc40152df893a45d296ec3ad15c54b6e09b92d982120542747c1791d1d4b5e1e092d590360cec3b3908b07e14b4e23c92d1923a138a967c4b909c6248c05e51458b264512950c1c90b364a8405d502790c6218447d8fff204e109a966c5a109aa126a965c043052e02b295ad2b512fd4ae631c92b8a5930ab44368fdea58f176c2f185910f3223444b186c0a58b123487cd0f90c1e0f8c40141eb83d6089c135502780ca216448280890116110419e9026a58746348814feb80ca164c7f548c7914a231a935d26b22854b062d385da8a7b01540d980b48a5314f429451af89aa46ba29bd0010b8d149635886af0a6e149439a52bfa3562462491c87512454af64688918913f227c4b652bb90ba248a078c01501e2211a95cc7c90bb14ade0f48204a56b241c48e52b389ae1842958cfcf01594abe50e80ac911f03b444752ad808202b2955cfd9116d446e0af911aa553002c93f5155882e4552953c02301414a962d681e4a547148c39a4e9b84f212fc74d52a190ea245a890c1d5224145de8bb88d2a53f109c47f8901113a2174102929d8016022a94dc65525331e6436a43678f160d9a94ac28b25294a5e32a88b4a52b1a849459258a52700d408c821ca52312f48f5528f8c8e1cd2932c5ab0b524992946c6a504f21afc945d0fd11a54a26025865d08514a1e03584bf01754a162ab844a9fd7165c2ca803f08ae10fc0448139084a109c21f84410a1e190c7f550d78b4206cc86b52838d4a235292ec53324b945562689154a5030a9405f527f8d4a09e4135527d853e49ee352826aa42f061490b8180a4f301cc20b8469129d3fe62628ff8a4ef0cd43b35275855a3f7a939c329057d21e643c8426a4e31934228526f8bbe176c3ab87870e691bce2d085530c5a1144379860ea4db1e441ee8802a4d70f6c0c251d38092474a934c9450f59499e2d885af24cb199c3368734a4c721b48799252a4c31b844ba8872a4bf14ac92ec4610859496e119864f03e5496632e9252a4af18b42ec52558d42164446852538d421afa928c16502ba0caa927c7550ced))) (q (q (ReplayFast.packedGroup 6 0x18342c4415b80ea07642aa80f302b60522a70c61d0c463c22a6fcefb03323952a6ec4551dcd48d60f49234a3df12ac8f754db897a4c82a6cc27d1d59535e13e8f2aa9ab12d4a69c59b11a153461808d71042e052c11d808ca49b164c355924ca99f095417c54cd896e3a020a0c141027a4d0aa65c45509c5532622a9348a98f142c28e54c581ea069c02d83010261530e2d8893ea9831094510ca2109cd52fe24194bd892a1b5250eca1d276152ee48d93c0a973446405554b7803e00cc10a54b589ae032217cc2f9042d52ce07a8186a96311fc24686d4a95f1d7418554ad8e521cbc33d54ab828a0caaa54c3b102f20ee2a07c343281d459e2609166a94f1d5433d544f884e288427053bb8602085a14cc29927754a8626192a09fef09e47fb4fdd84e63f72a25c74b289d4f2e3a0944aa4470ab4911531b83264f2a479c81b11e53196256931a86fb0df4632531780e64c5a902c59b240931b60c58c6ca5d30d0497452db86664b6a96bc73925ad3a6e0358e9aa3ab09dc8ea46f3899e1bca995c4bf26552b9e19a8ae6a88b1d04a2253d18b324f429b9c04926e5529639d87689e2f0a4478b5327809e4c9a97ac34325e94c161ef9304a3c710348f1517d809245f29e6c04f279950b619a942ca84b0f0ca1254138792504a9dec73f27793cde2688f369ccb0cd473252f987924be286bc4ad21ad497602e925ca29b063c8a6513ba276109aa51c4d703b60f84064453d895a14f29ffc4ad27fd50261d39408a74301649d04f1b868e3c6a96ec75925b952863a790aea93f1aac137549d8c36177aa4dcfd502ed525ea4b84e292b7256c10b54998b4e4412a4bca21084d486e0d4921aa92b04f40f254938686101a2fdc5930bf552463ae8674a91f013c20b80a701ea4f8c01a548d8c8e3ee2a45c46920614f3e02d93cea41701149059322a913188c27250d9881a436287dc05921f51f860d487e0a90f118c8ba52df88da4b7a9b4c06526d152162598459088149661459258a4af168492b54838b4e06bc2f05481a4a20282a3fc4c7089551f64c688dca8f7133c24d52a992323f6448d88ad053e4aa49e45479913622baa3bc1170069138625a861d09c151d624d914988324522a39c47709c151c601e946f84824f62102c46b1169021e043800b040951b632a9252a8d701e44a75469881e164c25d88d0a8cf181440251c380ba470a9c3c5c9096a40049c351cd894e4732a32c05308c610b292fc4a524bd4b4647d92d0a58312b49605463a3a60542995c4572655518602c852b2741517e26180baa8bb015405a4fdd90ae3f6442c88ad1fb9516e2c9924c95cf50b45739276a8b312bc05a545781ea05fa8c3c41700fa461aa2ac67b094e19da37cc5550c211bde37b86f909353a1674281c91d91514e3be87aea8831d2417a4dcb8e8251026cbcd971b9551462f58aaea89f042c2e0938aa89b1d7c0928aaaa8970e2c35e87ac92fb1d7c092897ca8931ceca23c33f0ecd51161c8944384020bcaa20c6bd0efa0dfc3d6543f86824dbaa1ec33f0ed550ee4779439931a1daaa1bc52f061950d604d8262a07b04dc19c903d25c550ce2bd8128a863088c123542f8e8a0bd2479c33b0e720dd43be83f111e61eb2a16c73f05e550ae3ac830aa853047c0dc4e9984fe36b2739ce99031639caa13c3e1100d509640894238eee1faa8d5d1ab225550864a68628a83f401c7eb826d04d211ec0078174a83b1d9c3d7941b928a262a911c4c52446462a9f2c4c527c950664919200a5ab1ce496a53cb8b324f2c86d80aea82f1f342ef5415860206eaa09c7830fd548f601c8063247a022aa08c3450eba083c187406980ce01a443b540f87aa100aa06c3490619502e1a48753061523964728864a8131d7c09388c2a80f216c0435405801a02f28e8c27723a1500e2978586a5574aac16a540185a60cdc16a53ff836e483a9fec1e91fdd48260219208a7f71f4c39a53f78b4213249fb53f984820a2416b40ef81de04dc0b853f78c5e18529fac5570d260caa9f8d18f054a4fc29b0cfd926c14dd62619374a7e74f249f8d2ab05a50e661f58398a5ff1aac97f53d980ca11649ec53ef865209729ecd3d912fd4fb61a38308a237014488d53c380f224849e1897508f61b7a8ccc4cf23314f969f280bca7d7154c9cb5163a2c6172a9f4c49300694f9e95e84dea7ab4f5442f53e590e625d437153e3804a19e422649778dc222ce4598976a7c3131c23393df80e611329eec6470d294f6e25c806309c64f6695d808aa7af246c27253d59fb2471a1ccc7a507314f4e426826ea7a30d6c0ca8174a79f0c0410a5121834e44829e6c0f302b204ba9e5c19302e14f2614f80bca78f19bc3348734a78b446499153c389a6248448c8975122a17f42fc81c50a820324228829b0d021b929e0c61d096a13929dfc05308614ef619a82f6a7771ea4350910aa7730f1c46b53b7844a190c34553b589b201e4347844ca76712dc272514f814e16c41b0914ea75312fc9d44ed1893a3b429d8c27701591aa635086a923954ebe4d587eaa75b086410b81ef06061cd223ec6a505060d6c23e88d3111a21340ba800f26493ffe0258fff11fe213487e865d03d209fc3528ffb264a1b0c17683590f320eda9d5c03f08b61092351c6430d4646347d853a992063f64035932b0176150499b41eb83d6) (ReplayFast.packedGroup 6 0x1134340808f008a3c2c9d288611236219c4ba885f0152103493c8f03096a13940b28f0d0d424cec2f386de82cb49e4781816529aa3a2a8bcc16122f153760b0852f0b1d4d26a6e957aa55f12dca7551e1a55e4d220adc91b123a47840ad50278966409aabdc08f2af602a4074558186860caaabfc56d08a155ee75e957b011e011478593a510c2246c27184b52afb49e47814fa9896a3ea2abdcebd011e011478593a510c2246c9a48ee6aaf3062c72b4a1d943a4d22abbc35b25fd55d629a8307025d55ce35086e0a21b4434362556fa3a624ecab755718a8207142fd54d58d4a5352ab7c5990a22063c2e4556d851e1ea4362556b85421aac0f49190aabf23544b8502da20640b4a315559a9461e3c40146a98d4e1aa2aaac48b08fe513496e85d8aaa7513418687590bb911f62cc847c811f023c7795529884e3efc36154fd8d42516aa73cfef226e557a9bcc40d12063fac46852d38d4212f4468529d908210128d7c3d7100d46360a5823b26f145e62979528811f5404a7e808f2aa5244e30e84df2662246a2cfc59f1225023e0478ebc8d131e4c1b444e78d2611420adc065096600fc48d8919123a23e4481885b2756109c22086890115023e0478f0b25a63ab2047cf0b1aba023c0ad937d1e1a45e427184b509ce01e430d84d31df63c0c31181db0aa63c3c2288f37235e1fdc34985ad0b5216ac3098e8b0e6a07140ec94ed0eda0cac94e8e54a2f34df478684ad09c612d403c80a529cd056e6ae8f0b011e246c4908919220e25d48c6815b2ab2056c01f88f9084e195c32d93ab081a22b48799569250616ec8bc8efe82b723e49d590f32aaa11e425a803f084e195428582792ad23bec78191d31caa55740ad555591f24eac879840d2ad24a0c2dd8efaa31b3574785808f231a5554aacc4b71e1955566ae8f0b011e463448d88f9275624844ba9107123200fc47c84270cae196c45690f3081a45e4786518da7fe12b448d88f92756142c03c80a5231a12d4a73c6f31e05463625690f3081a4a0cab485910f32176431c8ecb0f463c3a047c08f12fe3b9a047c91b1242246487988ad11f2441c4ba956b011e53948c6803f084e195c32d955927554636a72803f123623e421386552756142c77f918d23a6557472c408faad600fc48d88f9084e19549d5850b21e6103436b955529ce3b8caae86a52ad2023c2dd88d4aad700fc48d88f9084e195c32d93ab124225d488388ad21e6246420693ff011e55ac8bc918caab310348bc518d807e246c47c84270cae196c9d58919120643cc7758ecf2ab24f649908441051e1b0427a91030f3e4632ab5c6d72ad5555601f891b11f2109c3529554aad700fc48d88f9084e3b9caac955584f2555294ec1630a6a1622101d29d04053e8611d93d8917b07bc329415b80f21e6426c855303b6114479b8693117a46743d48f691cda18d48d7815b0b5216ac195873505fa1dc43b048bd9ec639e43d1815b1f420cac31a88bc8de7105c379555980ca5562ab4c6a504f21b02ab3c4f92319559603c855308a1558e14787a92ac31a84360555d80ae5572aafc2a104ea0b52379c6f3259955760d883010262556e017821c8207040c4225243834a490aaacc4b3007e246c48c891d11f2240c42d93ab084e1104990808b0e8e089427a86a2aaaf257c4c851798d4209e415092ff11a21b0416a94010dc61df41ba84f722f24b9aa36c28f28d9555632b865b007e10344bf84b327b2246c48c90f311f2235448186c1275613dc3bd92c30881554ea8080e8a11b256484655518e8e3ed67da8fb12a9f25644a8513b8d4244eaa99d52311fd057e0af9532aa9b166499d554baa2e137a939c32724e55526803927eaa8f1ccc33a55458cba3ab2aa1c38715cd5506456927aa277012c32e828b227554fe839824aaa7b1a7c360443f800210faa9dc25904a20caaa9cc3e7076954de0d38184aa6b04f4195553385fa4d0aa98c1b50bb554be27c918d03d54b4e458804b0cba0a2c47d92d3227554161ad8eca9f8b1aaca82416589a601b4234844d0d26112c2ab805102ca028412c8fc51ed6549aa96c60d1085544e02882592a2554ae0178214aa530c049b841db83b6549e15d8f86aa4b0f841e98842aa4743f47f35521851e43c27f3c2791fcd547e22a8dd0aa3b1a9495b951b913e1b0a043c89d10b6021a98cc4ad2631546615d81db1f8518964a68624a27f0a2c352913ea52b103494a5517a6762462a8ac62d095a16840db85daa27f44fca8352378b4e17820b2c16524a23dac91b551385fa085289fd13f2345544687e86c291b7236c423550f81ea0694095550d81ea069c9a1550b8b4e060aa84c63929f552ce2d694b2aa0f197414586beaa0b0a843704d779ef6115c6bb5499895a5262a7ed4fd1b55540e22d8d5caa03032c6d554ffa9f6176c3e98f38a9fb032c6ae845b1de51f16a7d87c51e7153ee2ef85dd0a5a3ce2922c5a72489221644294fb03323a22a7dc8851c7548ee109923aa3cb006c8f2425584aa0bf410b51e780c2479c7be54f9833a3bbaa7bd003016153d60ea8fc30046061a9d3c4ab274e1b52a79d4f3033a066472454f39d8e065c72853298a224ca48e954f18162434c21254ef84fa3c9aa76d1d3111246b26c0c61d0c463602a75c04529d34abc27154e79c9a474c77154e5896e12cc77554e38c0a)) (q (ReplayFast.packedGroup 6 0x57ae26d80e8a27f0a7c89f55e988f61732103c5332741011e0f48047040d579e140898eabcb12ac90655e397360dec5c255e18e8a514aaefcfcf24a555feabf844cabbb003499d55db88b60952aecc6550a1610c2a9bc0f506c254daae7c2e31f0d562e02f925ea93b193434b548b8eba1cd29b4c3e31f0d26662a7948a82b703340ad447d9df63b2c23e8e8a82b703440ad8d5c930319c48e1415ba6d2056c6d58ef32b9e0a0476589811e16129c8e1867129b1260622c803926fa562c4c0891d1d5a062442d899882b74da425e8ef308b236ac76d82551e16527477d815b09c5527676d95cf08b212f420786ab0502527476555cf80721164ae755d784ca4f7433c8218ab170a5cac555d58f161f6aae8c48b0bc1266601c830100b601947bc80890476052c4cc93cea93b00fc0da84ab0faa4bf447b88fb11a224742c8949d26fd56fe0f495bea6d303349b4548b81f6522aaa9c3472aa557260ea80c8a6d34da477950f9891a18b42a690f8a6d34da46d552b38b5a07549595369aba2572422a84bd1caa138c48d891d10c223e442d912b2756041c9b455d19b5603446ae84590072574478582852b155746ae88edb239a14aca6f8980ab1f12acac755d19d5a572477995d12ba753646d555d19b56116401e95cf897a53a2ae6c35903aa4c22adfc0ed06b6212445795beab9703d4a9b55c981a23572ae3c33f048d3a7e74f835b1ecd57164b1925292ef1aac4bb9234ab87290c0ff8a50ab83319c60481ff193956fe0f4949e840f0bc41034e618086010473055bd92ca494a795c27f256d3c9e7938f2aab7711547c54dc784f6371a43cc04b10f248d2a8fd51f1bad390630e8da89c7b38f40c8819d1c8156e63ea84ab2b7146e6022886111f202ac2138425031246e2adcd4830ae2563e3ea958ea7f71f34ac747c18f824feaacdcb95177e20445e04e879d0e062c72654ef8e561adaa6bcec91ec1534688c80aca983535c22a94eea54b4a940c25399a732395aa45c51f0a114d8e2d0901e9d9b3b340ce8efca6a314bc9b1505d8a5e417215ad351056a4e9e72a91e31df54d4615a94d126a238229b9c6211e054d4638693a71de601149a8891b10c202ac9b9818929163b2a9d3c0450e1a39d4acd935112362184055818929164e9aa3fc4db01c14e9e1408e6ca6f301cc233947ea5fb109c21291b98caa142c9d34d81850253024d3c4b325f9056e25980451236246448e886111f2216c8dc815b084e10949bc87470a1a1aa22a8c5510a110ad615a8e091b0203744d355b7832600224d3c9a71de556c60398469014242bc2c74d819c12534415a8d5d223e56c442f4d7d9b0235e43108d7c9d933da43108ec8a9ef01140ce94f72b2956d64438150ab2b1e948a2523d892a1782718c4b71c61269e022959a931f1aac4c742b585020ad242bc62f134d0ad6765959501ba0ad40c48d5d1c1248f48fd823b0caa07f49dd8eac856b53447048045056a08ec6ae934510ae56c67ec8701238e3c3215acd5d056a5362acccefd03263a32a45c0452916195421388fb123a4d42acace092b663b2c77995992b2a095ca6c5599808a0624055886112364d42acac04f29b20c049e7802f02c204a2a68c2551e1528865108426a98309f4751548b8faa12ac9579143092a142ca4e94c09e6309f479852af8faa12ac36a4d4d9a9a356a8a1c7d5274d442e039948a84ab0954068825522160374779510b850a0114acd8e08a04f069c8a1498f808a566212ac2551ab9212e20d864d0935095612a80d5050a25e412a82c9008a38244c787071e190ad602293bb06024f3c32a802f084e4d0c480814b10ba485212acef31aba0a14aca95b32b620114056886310b6217c7eb8867109a0b2495790272696142c42586551e1a3b9c1278f870d4a095472a82b5299e3b2c382910b1e1d0ad60e28f6b248e3a2c8928f02849f01e41278693056909560e280a500b60954a688ecb02de3a2c07a91871ed556ce05480e0ab2b0a14957829b2b2a382415b8f0cab63551442555afa1ce1faa0b7c19106b64c94007816eab5b04f40b355ab8b66126aad4c7992b21569e3d19560a71f0cfc9c755298cba54a2799c65d1e65434e8c190d322f956966b784571ebd4ac695886c4ab471e84ab055a18eba2aaaacfd0010b99113e039844eaadf188cab75517aa2e4df2acec197033a39ea885c7a3032e442a4c7c98f223d3c9e22a8f26ab3712e4a74498f898a018c42f88631fb2216c05d80bd131e0222958c04525614fd690e844b27ea1132accc4c52b2f0ab44cbc99701594766056886710be21347ec91d924f54c7e98f84e28533067414c559580c64b3a4c7c13707960abc4c75027808a409aac9c5d9216f14b485b5591808a17642ef850b031253c2ac7c5a7035e177aa86c3012a193eb624f86371f5948de0d49236a47f127c317923eab1b062c055558b896e53a2099c00b0265507e1ad941ea9eb16b4a7a5589836a17729b1c1b526c5561e1e8839f229556160cc87a12215560e22b8f788207040c044514180b64502a69c4bb29a5023e0478ef2aaf73dac7c35573883607bc01a55038ab61612047c08f1d7953ae3aa867ca9ab1fac9aa8626a017402c9d2408faaf6023ca815349896e55ca0b2c45508b635d2047c08f1e16059402293a510ce5514a914165aaf6114c9a484d300da) (q (ReplayFast.packedGroup 6 0x5a7624084910bb55a6e111938ea0eb1cf483a5699907a4162acbc4c50d42565a6c5cd8b2d2f39b46e481991ec548f6242923c97672d845c3837f17652abe2fb8aaead2b36f46e6569396922e940fe8b5ead2336ac74581911d955a3e19f813b0bee42aa59cd68f06fe2e345b68b3916895a3e5a08b5716ce2ce61118b38ad1b2e7c5d485bf17455a2e7658e8b032a3beab44c35b05022d6ab43c1651db55a161ea9678ad07184c4728f64ad0314243cb8734acff1054b3ec6cd0ce959ee1eb9580acf34a940ee5677823e059a71ed0f702cd366608f81c29b1738f46cc8d8b032a36426ccc18d1b3138f60cb8e3cab8f203462552a5a54a05fa11bcbc517160dfc5b24233846608da5dcc5c50b862b1a11bc23704592ede1e88b3f868e0bac2004b39ab8e1ce48398764966f0f441b248e591ca2cdc5db85f717812cde2f685eb1771239659c8b370bd22cfa1cbc39711ca02bab3ac7a9033614445d9567396c62da42df8b60a8ef15b4226855a845b048ca3b4229845a08a2b10c22b018a58829f7c3512172026c9f756718f06439c1509302a8ab515421655c5aa9a5712b37c6f1057d59b635a849aacd71e848a256698dda3e1a224c4490896191c11b8735201e16c435a9104a66f3f6446880bb0b224cdaa59c5a7296549fe25c92a909c91996009927e84ab3d847ae8f5f04aa3722330c6650cc207d4391830906da1eb2114c2290069599e3258034accb439c3f656638f1a2002b30c1b522854f4e35293d2acbf12ac2d087c90a2e177c285818921b15976206924cacb7144499a56598c3e4cd212ac45504a93ff605284d91ff94e5e31685a10aa61c8480f939720cf01ec83352698baa0eac3ee48bb8e7e49dc44cd2691315080e01e88b91176226442d8202acaf3ab4b2acf4d048235eab29c65d1edd5946399872f0b65593eaa28f0aaa53012ca9455ab806607cc399872f0ca256aab26c13d2c9718140f054b3882e52ca742ce851bf952ce263849aa8eb07fc756545d83625172918c325063e097244bc03d112d227e795889f1fcd409e20a92652461269e9438923134d1ef63de86c90f9e51d26f8c5ad2966409c6f856498d5a13548f45647894e5192b22d0590b1d56f6ade93b2ac87156c2c646bb8b26130c35d56418a5a495a15dc2bb1f8558fe28084ff03095176257945cac3f1d6c29f8733203150de0ff92c2a053088c16590288f6b08acb0f47b18f621c743da4dc5869250da1fbc34506550fce1ea81e486270fdc18983f29b6720a478b4cd187220dfc668448d891612343cb4c9b8e7e430493b4c979b8a36ca5eccbd9192e2f6c2fb8ca297b3326c5ec85e917c9326e2f585ed1935334e1b8838b0706334ab1ec321065201740b3563b882a199c8f7563980a6118c03980a0ac6f35bcb0dc2411d59341e40a8d06ac1f12bcb0d55e186f65782abac33925c5534e20794d29aef016caba416582ca35daa4cc0a7293123ce1de88f2a523103c948425b898a096a9fec27327f94a5e3349296aa87033cb075305869e550a935c0f524d526662d789989cc3011473046a3827a4c1232dc65b0d4549060539240a78713049e1529380b64a4a937c49524dd465e13c9196ac6b1e3424d563388d63e4ab18c85f263958be4309208a80f304c60485ed179d500e2878fb49fbb18dca014897a392225c7ee4fcd848200e49048fcd10c6002ca03562d8b5a075489952bf8972018c95f937ea5a7103c96953bf88ca4ae28cdd487277e11fc8cd562b807a0904045529783de1a3cb0448939126073a7eecfdd048209cc2299297256d4d1e1209346ac53138c95d9214a36f00fc42d88fb236e4d1299cc6a12671476e15291daaa6f19ac8df405d80ba54da940c4c5250151862359460ab2f0a14acb4677893e18dc2d3852b0bb211ac21587551f26029c97d86cd0ced0af619382bca00b06648029182ac4f1c0c1604f178de20f8440142939e2e0a4ab12c28905223cbab11c2dd22b958861ef82c4ac3f0f7ca55561d901e3412683c80d1026341a485c90b1325563620f8f6ea37b01148de8428aa6f11aca9b464d882e028c0d685a70c6e266424d8c6524de19342264fd5839246b47ea9286aa6f14cc25846f58b4e06a42ed42358dea08d4a4e50e18b6254da86dc04121c2436cac6561b835a016405a51578f92455ab0cc55b0b11040e01d8102ac2f014c8ba842d0eb619de3248676ac2b135437d87f70e35584e32391bea3b30a4414f91d8a8f716b4053841728f55846022840d0b325842a98c62f2a615846468885f2c09583e066808eac1b06ac90754b580da52d2327c2330c9e1a628c0c0af10ce219487e900123021b0aab5c2732ad54e6e09b93b92735550e41e8772a587206caa14b8585e6231c1254b598c864b0a1becb5906fa2e145bf837117012e161c183771709582e02d83010439582635786528bc715dc2f15541aa8221b2a6fd4df1b55581e16883eeac0b064c055513389aa44ca0a1c505028603f2a0bc639282d517e031945ea56b4ad4a42560380f2134c2264171911605c27e2c6811f8948d67e992349fbb09047ee5601a6fa246ca7488ad2bff00147f755fd8a5e04b2afdc0d105693f760318fdd268957e613b898eabef1ab425592ccabeb034404755f38ee6163a89bd13705a557c626d80e4abdf262c3b355ed816e0392896d12d1f85) (ReplayFast.packedGroup 6 0xe5ea268f35107e0e5c5b48b6116d62d6c5ab8b670efa20347b4967113363f2459e4397872e3cd259ccb7d16f2204c5ba483f907a101211bc0b3012a50a469896b12cf60bac5db82372d323cd4a268347107e2ddc5b282cb286a2d3a41fd4af041e0c2c1cbc2771b910c2e5b48b6116d62d6c5ab8b6716821d0c40696711312511a11bc0b3012a50a46988bb7046e0d1ca57820f1a6202cc04a9429167e0f54b3d82eb07ce0bb4202830b107e15bc30988e51bc23a747a8828d06b60e5a185c2eb080a07d4a268bb71a6202cc04a942917662cfc1ea83bb2d6259ec22f830a95c72e345e4837f16cd0c2e405866106162b8c5e48b53173e2da2571c80b16722b8c5978b6b0bda2cf64208b6295c70dfc1658b448cc32db45bd837f16ad0c2e124830b16da0dfc5bd445f8e7a1d0c5e4430b84920c2c5c6837f17910c2e3b28b9f13122d145aa90e7282509265b48b6b16ce14e4a114095967e0f541dd96b12cf60bac5db944d068e0c2c2da84ad16924b74571811f2cee101439687370ea61d749f6808122be202c0fa863924ae48e485c9555092a1b5404a809d0b0a156ca3b84350d022e847b28ba704922e8c22f8661167a32924a5d07317cd19861658eba88bf332465a837f18b9092622f8bb50492333465b837f18bd0926124894b0c4d092611188a5121209241658c9117a2321222fc7651312264487388a512122f4c22f841f17aa2f9c3308c0497cf0cfc111824a97ab2faca118cbc97a71d944c888a517a60cfc125822318b232c41bf8cb897a719846014bb5981e309c1bf8c5297473134612837f18152e8621a8ba717422f4c3b2899112122e8c5da85ed19512f4e5f085ed19592ed621a8ba30bda32545e88c88974710d45ea8ba308bd2e865da8bd317ce1d945cf8991131624244a28beb0bda2e846e58bec97d732ec5e88cbe97cf2fac2f68d271a862f9c6994beb97ea2ff45fc8be7883e1af47b94bd38cc24c445e985ed18a919864c8898b12aa24244a28be70d7a372c3308c1f083e30825f3cc37187e2f4620f845e976b2ed43b2898b128a2f445cf8c4d184a30f43be837f1f912f465f585ed19952ed65fd85ed1a812e9e5d38bb51a6e310c5cf8cc0976b2ed4661826719e92ed63b28991131622944a28bb517a23124611837f28a52f4619f9028976b32cc6e58cc4974f316c6048c9f193a088c19f953f28912e865f88be717a22e7e165969a812b01cc04a950296930c2c256853d17692cd619f936e86170d1c18592dd2856484441b87dc86170bac18584048c7b20644078bca8617362c0b0834705d6098c59f8d8b024651340598b3521f634c41ea96b12cf60bac31e830b166a5acc05a430b868e048ca268b3521f60c2c6cc4b33894602d2185d0fb24220c2ca05872d0e12039c7c3936a8c7b15fc2b4863d107e039c7c39687173e2eac5d38b4916665a3c5d04de9811e039a6ccc0b50946039caa18eda97132e24b558bbe9b170d1c0598b351a625ac41758bb702ce02749f6880b068e059c040830d0eba1d4c39b921103ea513487d90b917be31865a28b4304ce2d025efcbdf174e2ec45e18bc916f22d9c20f86bd05963cfa5efc765067e26444c588a5128a092c1118b7716da2dec6e58b56976b483c9f64b3d84461d9419f953e966b047c0de40b3967e0f545db80b3092a060c0c38ae3023e1d749f6838fa1724792059cb3f07aa5ac41758bb7071e11fc2418183030e047c01180c90166070c24f80e492173c846f18dc3051e37221c7cb3f07aa5ac41758bb7289a0e3c96e8ae3023e59dc3ae93ed166a242c6cc90b91216032c06c91e50daa061c2d68b3c975b187475b4ba397ae2f7420f8bde967b3af459e8e091df63c2c3d4828f053e318259ecf611bea3b1a59ac2eb2539242e2d385d8871f0bac94e8d8b068e2edc59f83d528ae0c343ae8753289a05fc07d81830b624fb41c785a721324c24698967b05d637a4472855b086a42e42028167101602045da8b35177a2eb45dd8ba312162d3259ac5ed166a2ccc59d8b3d2aa716fcac64bb597962ed45d58bc716aa242e20f94491216117a71fc41f1db537a66c58bb7167e0f540c1848b02fe008c1a39457061a1caca2680fb0b624fb41c785a721324c241758de928ee38fc20286fd0d2d42463b29091282538fe7b28edb1cfa3e6cb3a8fa29bd30d1c1868753289a16126c5cbb7167e0f541a394572d4534c6175929d1a6134e623f95d09a63062459f83d505d62edca2684051b16515c6f48d97106e1772695cd2b0b82170c6984d2b9a56171469c4e3baa86039a6f4cd8b0a7a2edc59f83d50312362ca2b968a9b170bac2028b3f07aa5ac4b3d8bb7068e0c343a993ed02ce01440c495530e561cb4a26809d217216146c58fb71f0e37a407287030d2e4f826f4c347061a1d740c496a11bd137d6b5b8dfc9bd30d1c0b380d927da06249088df51c7e37a4b5b819b032a38eab5bcf351eca3d9c744c61d24fd37d67638e51031a3a226c5c1892aa64c24b5980b51b1537be310927e9bd337a46f7818f1be938fe7b0819b032a38fab5acc3b0b8a3122b59c47f09061852b58c2eb068e0f4c20056af88a211cab56c3d503c15aae1bf8b62ad53204c5e644e780fa134427356a7882e10542395677868e59dab52cdab2bf63b6ab51c09d02cd5a86a2b817f23ca4fb2b4fc1ed0431))))) (q (q (q (ReplayFast.packedGroup 6 0x2541d3839b07520d1c2c0856f02c20c3c028809b23ca5a7cb3d958107aa0f4c1fd817f0c26221447280b3040603841428f5284072ed45b18b6916d6203c7ce40e18596038204cc2eb013107c66b38f2f050a36ec87d80db019a3c8c7948e11007e2eea04cc57f00fe02541d383a9068e25e404e809902ce0c040f88bb5167e080c12e8b4b03fa20fc87d80b50946039caa182791e49080e2bf8b3f176a02742b68277046603a4235969483e302541a3809d02ce0c14180809912f215b42bf8453012601fc1d3839b0752080c1928407105a07c2119c48f013a43ec05a847f0902128c11980e700ee5aba0f8c117091e027441f84f1016a039c2408483090a01dcb4081f10459080e1d383e705da59ecac083d504062f4c87d80b50946039caa182791ee1080e3098bd91af23cb4120820305ad25e604c8095075215fc049807f074e0d1c5f58ead12f202040b381171e9a2ed459f81fd1696097459e80b5192d2fae04a834706025a8a4bcc57f17d62fb44bc4099868e048c04c816697db136c047809d01cd2fae5f5809d1ad12fae87b8d6a92f3114c5f58b3f1e9e3d144bc8b331b812fae32e8f54977712e4b144b3f9a562cfa5dad67317762ed46504bbb8b8a170c6464b4b97d62eec2e185bf16952fae61f8c490b822d4a5eac819101e32b25e9d6251bba0a2c6dd493fab96438449f4bbbad6a2d325dac5c11925126624c93e8905f125c248803484a72f944068be284630f4c11842499d32366a070cb4504ce2d0a049c09501c209241d3839b068e024c00d802f022e18e4316825307e6060c07e872d061e42e410c43f387aa0fcc068840684a7169c2d180fc812709242b4824901260f5c0708347105e101c5da82532cf6025cb4f8bba8127025407082490aea0ea41d38d39068e024c31c8637176a101c1ea83d3178d2f460268c62978f025c6318ba6976b0254181834700fe09241d483a70aea34e407093770ea615fc31b8ead0e6e020416483f92b0201bc12982210896035cb528da51db653047ca865d181641dc6524093812a0ea41d382490aea038491e839b068e2ed40498bbb82c20c3a5dbc277192d043620d958100de07c401a40938e5e106c3998051275a043404984970bc10386124834702ce14f431b80e101d12ed679c968081c302541d483a7049215d469c834702ce0e6c922853d0c6e18b4b5683f901c20b7c06480772b012ece9188406849302541d383a9068e17740928167012a0e9c1d485dd1e360144124838f84a25a7a124c095074e0ea42ee8f1b00a2049428f8249092e12442d385a501fa024c9d64249812a0e9c1d485dd024a147cb3d8f1b0736177c242879704920e3c0c2424980a2025407e93ad021b1204243809380a2024c8ff407f812a0e9c1d494bf00fe450c25585750bbd01fe04a83a700fe2ec4086824897630134a2c410d812a0ea41cd83a7021a52fc0c18b8987aa5602185d35b0fd509265c3809507520434b3d8b89068e52c4a5f807f17620bac1248ba707a65602124c09d01360ea4175887b074e0e6c96f87090dfe128406986d52d3252749f082490ac623946f08f511c5e47447c24249868e101c1e98249061636aa124cf4d04923cf2185c27706152ec61ea94ab0c1e07825d3c0e5012203225c3cb871d152e2604a83a910820434b3d94bf29622e241ea84f308652e261a382eb17112e1e5d98efa9407050c07e85010b09092605982492d1a59cc133841f170d01fe086809507520d1c0b3830100fe0bac5d884ed0daa1abc0f94433a1da18fa03fc10d012a0d1c0b3830108660ea45d38ba3045a0e6ca5f95cb024a5984182945d022e59eca5883a707ce3ab4ac083d507a60fec03f84a10daa47dc28485691df636ac223cebd05124824b3988671a9a441c9fc407f8e3244b4356807f0df61e5c223868f249510ce04a810d07f25602086c2eb14060c9404a8347080e1c245d880972d3e3c6c04a83a9068e0c942038709074e2ec404b945914065a7c04e806f107a1bf4877839b02960bb48a18433176a2edc07594df1b563984055886322c2043472a4bb788665164b4f8325174e2e8ca58803504624f8ca6f8ead2d26432c1858b49051237325dac347012a0c94203870902c22ec25d9c1931b552ec6074945d02cd2ebe6e082731b752e9e24384990da92e8e24084930da910ce253843290f752c4b5994bd0c29044e0cc932310f6044a5d0c5010a7d2e2e0c181429407026c5014b899082101a5a4d4c12a3d280e1738095068e280c0b34b3f978a2ebc2df8bba812b0d1c1758095064a100259ec487090208a259dc7770bda0f3ca6a4b2f878e43aa571c5ed079e508a4f6c38128a525263b289490c4d02ce5988b6d078e02ca4f5c9eb13da00d241fc09d09e203a2330c98d2879025604a8397906e420a124cb8b16762f1c5d78bc3177617b422f8248846f1cec3a38bb081672dc45988b6d16fa2dec5bb8b750e8e17b44079423049226ac5bc892f28a215bc5b9409581660254a148d312d6259ec1758bb7072e08dc94e944d176619842ee8b89107e16fc6e096891d2520fe5c7826716d108de5db96b11a6202cc04a942905d659ec1cb8275046d09264099090846f08dca268bb71a6202cc04a942905d659ecb58839717661d1c59f83d507762cbc41f8ae304924a745b1424996d22dac40685ed0491) (ReplayFast.packedGroup 6 0x26404a839b07520db41a38113182232ac6498c770e7a0bac20390ef07aa32bc5f1878312f9044e04c8661022608cc2b48c988467026404a834710820e6c63a877d13b60db446d8cad17c22cbc46e892f155d044e330809507360d1c0898c010466276c63c4233812a0db440687771109044e33087430b8a02541cd836d068e1df408989db1826203411992f713362364873838e93b70bac87741138efa1d0c04a836d022625f659788dd131a239619f87688227210404a836d068e25f408988e492fb21041a3908691cb2f9446dc3d52109221644292f68cc321042ba8099012a0e6c1b68347180a3244637833f0efa236c64a880d11ca198459792f917ae05a40c983d503ba36c406684068cc3198446e48db8aea02541cd8c6f10820db41a3967b0ad2123c1108c8b17ae0f1c597813b11b523962ba8095073631bc04c8c910e7227b4442c661134108ce6008233179d123e1eb860507e62014b5690e102cd11fe03f8161282110c64c4943c871f4be4a0981690bca5ab2129d4550cf508c65d7827704fa3c62101d45d21f619f2070d45d21f61022059c0e71666037a04cc07f0eba4c1204bc88513b6369a03fc0990af602640928f1b012a0d1c03f83f902ce5604049c051071d01fe04c81251e36024c03f83472172158c0b38575012e5a7c05980e1040659ec6e08ddd04f256041ea861317b23762101d67b1dfa3ae4148958107aa184c24740e18166025404c812521723c6c1a38167012e5a7c8f285750ac6142c049814b171259ec1d3839b05da05fc30980e112f222144728e5281c359ec30983a713b623946d440b3812a026409290b91e360d1c0b38097043200ccb4f967b1efa25f48f2809d0aea158c3af809300fe0e9c1cd90fb016a0364065853f08fe120cb42963f08961864118958107f602cc75c8e471bf63a0c75a8fd51d7502ce0598efd1e023be47778def1c0902ce059827901c23a340c78e5681c303844728b391f5502ce5ec8f051e123bc4703862324fd026605980950406048c04c8431060201fc0f8cf0b1d5a197476d411784a65a32059c0b3012a0e9c1018123016a128c23f81f1013210c41d48347167e2ddc0b085692d0e4e1422580e707f24872061c48308fe0f541eb8618816707c404c8203024610c404a8301022e02cc049807f074e0e6c1d48ba5167e2d3c2c08de317860fe40618de7170e1e845e24bc39bce370c75687a10516329a5a7c3ff1b86378c7568dcd05162d3c64785c516c92e961018123012a0c0404c8431016601fc5d28db726be373a5d2c07f0166025410183011b792dde5d28d130b8a34820f8c09300fe3bf41018161178602cc049807f03e2550c6d341f18166024c6d38b77012a080c18081230132024c03f83a7029602d425180e717be320c5e981f097bf024c7c68bc30126116c6bd4bd384fe320a5e1c0990406048c21880931edd2dde04c8203024610c404a8301012601fc5bb8f712ca63c8a5bbcefd0cba3aa25a7cc871926107c6534b3d87f23d624edd0651b1910ce13c8c9684a7094c2e285c11a39094e68a85c31a21080e101807f1e1508de420871a84070d1c0b380971c7a42e40598099012601fc04a83a707360ea4101843307aa0f5c1e983fb07f2416411b8253127f09e46e1425381b2094c31f4237810208dca6f80d90e3510ce101834702ce025c85c827f1d5a5a7cac04203868e059c04b8e3d217202cc04c8093012a0e9c49f820305d6101c1ea83d713b6094e06c80b508fe120c21996b2840717941d3839b07520db440583ff07f618d410195812d3e0c3c39b90ef176a094c7b7954516c924fe1a381670166024c04a83a707522cf449f42038ea6080cac04b3d812a024c1d383a910822ed477d49db9bb6364c6e694df0a222d8249fcefb176a18fc3cdc0d91b550c56a0d9452846f0c5411b86bd177e2f245e68b53102607f45ef4315969e2f0c5e28b770e72088c185c2cb20ed094e18a825318ea32ac656877d13da0f2418542538e76094c3b28769067e406c4068c1284a7262c4a2873b04a6324c6378c95101a27b2129c73b04a656346434253931625144c488d9127e202c406879b080e31e41ea8b2f04a524fe4f692f70eee31e218acca7191e31cc6528c0b1952044e3a185c50efa0cfc406941c816702640498095074e0d1c08980b31c7a02a4a6f8b5f16ca38fc5b040b380fe0254180810d01663c2a086c09b05ca0982059c2eb0165030e05394572b964a9406384910b5a16bc06180d5006a18fc92d94770b0902ce04c81230862025418080ff022602cc049807f074e0e6c1d48347062a276c04a83050602045c09180a9074e0e6c1a3814b1d5a3d345c396531f9a029ca2b893f1af60f5408649db9db60114056886311f63ab4b2792890b8a329a41fc0e92bea039218ac0af16ce2d7c5b28b6916c22d6c4ed8b4110be1cec20f877d067e1da4877898913162dac8738925101a0f243f592f3249a0c52089c07f012a044c180825c822720fc03f834702960bb471e82851cfe0104455811292f30104089483f812601fc1428f9e84bb0a1479842338efa2cbc9a689ec81670254119809501660d1c0b383010ade1604054809300fe0e9c1d4825d07aa0f5c3098bb7176a123e5ec8ef884bb0d1c41e8406816702cc04a823387fe4162101d69f061d02ce3a9809300fe)) (q (ReplayFast.packedGroup 6 0x1c7638e87250a312cfe1d69060967b04e40aa4b39874e503a59ad3ef03ea2b9a598c5f7079e2abca1189f3926226b20a6c085029927b619c887f11da3f2c0a649e58ea650324efc179018a077a4ecc75306920c3a0a3c14726b9275609c8152874b1d240ff938904950d9e1d2836693371d0c17a88c910a6249c4d185190e4a1eba4bec4b72911149690884ad0ce2473429285d70da9232e22b82b4910b115c22047838d42131448b4661850607a432e86a5116254a47fd88ff06f64f4a325c27d131d1906156804304fa265a2eec6552b89125e8f98fd3238d12362dc92d288ff407480d88111036207469e444788ca580a109c039042602b221fd5df223d10c639c8be7101a0ffe4548995288d0c5615284c527e508b6406880f1985084e6fb9582817f12dc4b1893512da22fc7ec82a504b63fe405f82d528020f0caee85f300d21e049d7420da8760fc2101c5c30f5d078e7f390f52791048e7e9936481f722e445691a281c318341f18145100a1cc42ad40c388b600fc03184b909c64b3c5dd93db1232088c19e8fd9205202ec4508099879604dc82340958cda409a03fc6231da901be1a383e7012a0ea41cd83a700fe0264061806f01f6059c092830105d6048c5d9840704660f54070945703c608c4b2b8b871681078e5da8b4b1d5a2e1c2238de71b860b2c4424123868e02541d3807f0eba01bc0b3830105d6048c05980a507f6045cac08077045a192c10180e900ba19ea0c1c607221d044ea3e876881f701bc0618095074e0ea41a385dd024a059a048c8190ed501be061809900fe02541d3839b075211fc1ff811308620c04107809101f601bc0528487092e078ca0b88cb13aa276416589df2c4e40ba07dc20f0602202c3ae836d0062120424894170ff6061404b878313de27e44fd89e713ae117c59a85bf062901be218807f041a084c0488035013a025423f83fb068e0ea41cd83a700fe026406183ff022610c41808213041a083c3ae8a0301f6060c397866900de10fc06982b90e2910feb1380e48307280c07d83fb07fe1cd42d881830c82039421f81e5091a1c2430786750ac612c2320c7350b620ffc06990ef0f2e1b1c8a887148a033aec5d68eb8887f03ec39a85b10fe607940c14117882a106c33d411380fe1d7404a83a7068e028c02680b50122120408b90390226080a08bc095074e013405a84810122318c87d80a300fe1d74180923b1742025418083a7009a02d41cd809100fe028c240923b0906027463194590196036487d847f07f60ffc06180990caa0ea41f385850a82050c0c181c503ca49e4785843f176a045c13c90ca887f1404320843f1e8a02e471446419e7602e470f443f88aa10fa280cf410172388a21fc4b32996246c48c88f9120610fc213447f8186026403f875d012a0e9c1cd834708620c04109809d012211fc05180b501ae1204241840724760f5428081830286161223fc2eb08fd123e02290df085101be3ae928f00dd11fe048809d068e08cc23f809508620c04061809900fe1d741d3839b0752101c1ea83d70c8200a428085dd0b0a123c04b45018a02198407e4641842608340bf8499105e025c24385de8a370124510447f868e025421883010a36158c03f8213041a11fc061875d074e0ea411980910c8220bc3fd923b13aa277c4ec82eb0596078a3fdc419082a12042ef853e8f0727d44f9923a8c830e6c1198213041a0c043ae83a70752140407e8661080e0344320818303ca49e403786470e6a1e0c3fd95d6910b2dd45bd881916f11e0e246860e8c8314042d386408cc30f54a8581830c8314fc2d8917e8a370d1c04a8431060201fc10980c301320e9c1cd851b014602d406b809d0122120424184070b0a48ec1ea8b8a8a370d1c04a84310602030c04c807f0eba0e9c1cd83a9046602740488585210a0f541eb83f90a3612640a1848f8a0a4c240c185b1091e4e7494794768933084c106875d0931146e4f289df04ce276224cd23b093220bc086448f812203945d38f87296a12242ad8505247510c603f834702c240e2037d58100de08e21f9c23321de1c4c38d84cb0df504363cb9148818701fc061820f02190e3e17390be8227192c11640c3908202541d3834701860d1c4208233022615d403f8095074e0e6c1d490390ad2059c109838f07e6025c82d88db2611030e09182eb09e6058420380e90ad214f406180b487e734e4316863707e60bac5e3438f81ae036463180b5080e030e061863e8227044c1a388410465044e0898095074e0e3c5a184310afe2dba218c09507520e9c5bd839b16da1df404c8b790e7221041b6834711ca262c4a284310592101c1eb8b7d04f220343d644318aea02541d38b7101322de41d48b7b0e7223944c58945124a2644452898920460cfc1cd8b6d0efa210403f875d06da0d1c2189077048e02040fa81670ad203fc5b984f512f6146c320841d08ae19f486186b916621eb4247880d16f910c61d483a716f60884b3d8b7d101a2cf4ac0438f8226210404c8095074e0e6c1d4834705d6101c1eb838f05962d445a98b4516aa10c439c96711b7d0e3e7ac838f086310c44068267172110c61338b8e871f099c5c641139082026404a83a707360ea41a3811305d608cc5ab8b4116b62da45b3840707ae2dac4068f592ce210c2119c3d305c2101a089c8410aea) (q (ReplayFast.packedGroup 6 0xbbc5a845fd90662d4228ac3db07db05e41b543df8272055a177c75319ba1d4468b874d1a521db43b782ef07be33ec322836d06f633c41e8840287bf1d4c66e82ef16420ccc3a88d1702121db43a78d230e9a34a41f6838725e2230446488532046249c2fe85671a3e16fc40e899a85df1db43a98cdd0ea2345c3a68d290b0215bc68f8d1907be2fdca28893320be0bbc67d832f07820e1c68483f085df1d4468b875319ba0f7c5fb874d1a521db42c08d1f0b7e15bc68c87371a264db40858bab28a224b482585eb0c261d3c6918d11197624bc177871d1ec90f7e3b6876f0e9e348c3a98cdd0ea2345c3a68d2907be145467d83d5080e24bc1988cbe925f511464445158ea2345c1ef813d0e9a34a43a98cdd0e9e348c1978387168651040ff80ff217230e21efc13d0ade346427a874d1a521db42c08d1f0b7e1dbc3a78d230ea6337439b88c92096214c49388ed1346512c9c58515175603fc0b3808115824944110892f197634441ef8cfb18720cbc1c38b84925f2b043b6875319ba24bc4a0832f19f52b063b6875319ba1d3469483d507b633ec6788d092bc1250609e876d0e9e348c3a98cdd0e9a34a44978cfb070e342466187b11e660b3ca9d8c38925f4e0c38ec39d19923222322c75319ba1d3c6918d290e862c84084833305ea230446488532046214449389a3125e17f42b38d1f0b7e1c743d986bd191117f659087430a162b0468c858709ea04e47e385492716186c32284bb0b2625042fe492f8ea64b6c66e43eda0b2337468981c50782345468b87510ae615848578d1f1a32184c61c85eb07da34a440e8fa687db0ccc6908c8903f60b441f688ef118a24bc84782f29a430db41c2836f175633c42eb95d49a2b416466e83330e96055c43f904b219e0e0c6444d13826e04ec590856f1a31344682c83d3069e2d443a78d1118720b6616c84069a23348c66e823b03fe085c7564d0986aa160481d8d1f103a34a267ac75f0b1d1f7e2eb87de999712dcaa5436782f20f6c1b34cc984ce33c2661c3bf07dd3306112824c997f0b9461c4cbd859650c265cc74f260932de90e8450996b1d445a84cb3863a24c42a541a1ac6a4b820cfc19f18b6068244ac16b112932c691980c8995302145c24ca7866650ba652c10b020e26ea64ece4b18b636825c2c74903fe2e1264dc2eb19330d3c8774c978ea24c1264ac2270131324e09b93b89923012c98f46658d4a219c42f884d0cca2342647c4a70859193e3278699083600d263cc3bf04460cdc91447f98f42188c63c453b827a5ab2293c5270a761fe262cc49f20b9259e8c782a5098a498244fc3eb04ea539a44dc291053e47643528005000209ac7e993c881f73ab407d889b01b2034c11d889f12ce382a44fc23b2a8a227a4b3cc591b59226e7aa8bb70476551435286bf12ce226c7568c1f80964ada07dcc1f1ee62edc11d8eb31d4a1a9414f80fa983f034c710489f8096227a5dbc0d9086512c602984b088672edc2198de2980b307c6024c8d8ab64e7430a4c8ba8324f02643d2b9272d0f7e11583de990b01149d24c838972534263ccf5b18b931be352911298bf11a434793de98bb44649d2400d9fb21a84468800d1ff1316e0c58e8a8a3f53eca7f851f0f81316614f900c987b34f469f881b1a11309e191831f03c9309608582f4984720642df95e08d971b2c369849a98430ec46358f34983f307c63f880d18f9307e40a8811195530166578c81103632b2600d2652c912ff60d8920e97f70d0c1a5821a97f31a9413f86be97eb2fac5d14bf1866a326a5f6c58101411f0e3db87c322912fae3df87d122912f9e2c987a124252f9625c92a909c52f8e22d8be281f703ec1694be3807e4a7a5f0c055034a51625efc1ab21f52f5e983912897a7089c36e8fb0979704fca3b4895878e0d740e7889511bd2f1e8a5899f10851b961df92d4889f1f948b386e508f61a042fc8541089d2f1624e842a8c8b1d043bc86450e4d23f647e88fb20022474a3985c69787188c7634bb58c3a164c9c34baf8d4212e414282ad132e0014000812324f52eb6148925312c625b47ec88691ff200049d24ba785163cd25d2c28b04824fc243cc2ad26ca21e491a4ba18972116c9684b91866e581a5c6c77d165d2e2e26484ed09350976062907a849309741244b8983924dd42cd949a96fb4cfc9ba4171a6ea07242cd80ed02e221b2444d14d111245f25bbc4c90b52126a4bbc46b22b522fe4578b99173a204c5ca48af915e2f2c40b8bbc915f205440f8bc08c6318c4b2f487988b6018c8db886f26c91a0e23588b52a6e4e8232fc07d0d2611322f3c5b92671167e89b93fc89bf115425b804b081a0a849fe86ab12ee55ac43c88af109a22b4341865f11f624844b8842509be1b8c27b85b70bce1e042cf45378b26469c3d0861f0a6e25a205fc2a512c625b487e80bf126a22fc490825b05aa205c9d94b738d4a0a0c8784b7184ee57fc9d8497b8f7e1cd23bfc3c11fca2d0a353d0e70efe25ec35387e8967716fc4078b3a96df0e4c085899a96db0d045abc739283924ae39e8aaf12561d9a5aac33b0e7a4b6c82990ce96a7041c40d92d506324ba25a8c34f0ee52d3e2e18ff525cd2d1639e84f512a527ce2f4942513e6152a1efc3df2a692d0e3a2838705e5256e1a4875312b6502a392c3c3102e05443f590e710f9) (ReplayFast.packedGroup 6 0x592741c38b145e298453b83370e392fb608581a30afa29245f694a109e60ba45d1871a97db15f400f802709e62fb4721c415082e5a1a71eca51083e292a6d2ca69083e298a6c9ca17083e283a5c6c41b082e2aec8628a2e83473c3c40d83e7004e12244fc8e3f1d1a2e3450d81a315261e4482483dd1e2e180c401894101922b64375813b1b82089c52a83e71d1a0f743c88e3f1036267c1b583a103562a04197877f03f613cc8638dc883473c3c40d8f0f1b26068c7878e3f09e60b8c38c41a387ce068a6c9ce8d07ce1bc40d14cbd997a1bac3788dc1044e250265ec2211e1e106c20b869d1b82089c11289411b920f84b114b8d9e1e3a3471f83e710363a0c79686f11526068e4a0826714a9042e0858189003e00c40d18b8d20b250ca5c6c1a301fe0e34787881b07ce106c20c8e3f1d1a388c6e085350aea157481a89cd15b22a4c19c8139077a054443e88d9208e2e341138a1b12821bc4741439387c65932187c3e328cd068e0c48f0f07ce007c01881310256416471f8415082e05842bf8dbf09e65a1a085c1891e1e206c248848102160c3c0d185e1159a171473c41a383123c3c71f8e8d1f4e206c1f38dcf082e32f40d18a811b4a18dc2b88e871b7e115472741a39e1e38fc1f38ffb071a0cbca1788c911223c3c40d8e3f197a16d40c48e8d1f4e068c20b862d0aba0e4c7438e530a8a2b6265ed00b0aba2a042ba8ad9139a04e41c943df883e2b7a187c30f021641640c48fbb1fea373c787801f082e38f42be83df1cf2364c65e87a128b203647ca4e3d83123eec7fa8bb91cf10c3e08581891f763fd41878e7887bf0e34787881d156e29dc5598581065e50bc2b389c111922ad442883de861f06245dc85c503262b447d38e428217042c82c81891e1e206c1f38dcf1c7e3a347d38c5b1b4a402c56681071c7a0c3c3ae8af1083e15fc6df430f868e0624240830f241e025a805c4150832400e3af853e9b4b06247878e3f1d1a3e9c1f38dcf0922120420d84150832105c2f0875f206a2a4c31b862d0ae236fc7458da502d6286c0ef80cb02c93fee2ba8e3c82170624787881d1ff63fd4652858114f6042c5634ffb90360f9c71f8a81020a042c71e8575159932966528a79020a270a7fac5731e653f4e74e8ab1155a203c5504fcd95622a1c53a89bf153a0de408285e926153f2e3a68e1e9f77124424085df0ae617827a9cf5322693eae2ba89be9f4f124401881851e5a0602746ce8d103620545824f9d8d4a4a2cab44f718eb21e2c1d187d89eb7106c20a94909ea73d4c576881515c93d4e40f881716053d3e56f881f15e13d061f086f12c453cfe71a8a1e9e77106c20a86749e6712443a887fa9af300cc00f87551af13cc6240801f01693cbe5278a3514ce29ec38e8ae89e5b18148244e238836105c7114f29947a2bcca3a8a828607106c20a8033003e102433a830304293c961e982bf0642101a791cf231e4a2bb44068ae89e4b204c40c8b049e472bfc581880f15c93c8620d84170dda3eea78cd5c303f607f453e4ef1933e2a4a6ddcdbb157d3a7674e8b05102e2ba274ec81d10222bb271fce3f15fe207c5744e9989e61c62749c34129493a36581881115fd3a0e7878e3f1036204471a8b029cf73c3c5568aa9101a20645588e351541398676183eb1d65376ea508dda9c7f206c40e8ae49c7b273440d89be9c531e5c9e38bf49c471bac34a4e218836105c57790c5146d387e3c2914896870cbc5a14e11892612245d5834b04661bea6fac5bf13e937be20a8417013e11ca6f3cabd157e203456149419282297a6eecddd14a937266e48a3c9bbb2bfc1c58aa89bb7106c20a8033003e4c4c6ecc74f0cf537066e08af89b9f105476d4dc9945a206c51d4dc195ee206c5524dbf95322af440d8abe80ff01fc76b4dbd94f6205c5424dbb810a273a6dbc277008a0a7c8fc4d99897e226a6c5c01f006205840d390e123fa45226bcc75904352ece1a58bb29ad31d7c1884d6794ea0dec5434d4da4922a6a6a0cd4106e20dd452b4d41948e0dfc5564d3f9a7e291c1bb8a749a7f0dc41b78a429a7334e45228391152934e61bb837b14ad34de04c88a1048d34ce4e18a79141e2a6c178903c9a6314449a74d2ba0061732691c7550ce934864f48a8707022ab268cc4d7014a16acb364d1784fe547204ac4a70129345609c834121421d9a689c32321c52e3eaf1836f070e2e3a688c4852c2d3426252852b270133c605385a72bc93376a50931299932674491937c8a1339ec3108e768917005c00d854f0a12122c2254cc38b524f1a65fc5ab278d32f66a584571ce132ee60084a7085d322620d96669873130c2c9919697ef4e8445a850b0caa44342e6431585220c541528001201520863c2874d10421f6218cc5e921ce408ca11831926ad080e39c877704050b1618f8321018a309c16285e50dae4e8a5d5c34b05ce43ba5c2c1fd0d7a1d04a248991131625544a286630e464f2a590c3d305be451a560d4f32d2e36340cd8da693373bcc7858be51c112506537881b14d924bea89802f02bd1d2639c92d50ece0c6484043a58682428484d431b873a3a3a0a6c3330e9207fc17b83a511920c6c428814c918f04dc1e0904690670cf4a5242d987a60b6238ec74503f60bcc4638cbc85df20f41774393866604143a2839320ad19161d388c285df)))) (q (q (ReplayFast.packedGroup 6 0x3eac1e381a302162ac47878cbd16b907ee1eb88cc8347042c78781a30cae203455487271e1e203417582bf07a22a04019801f00621014203839d06960d3452a89f9147608544e6812903f62baa15fcf0f101a2a4c1758d1315020dec1e487450eee106420b8a550f4a29b41e98f2104662bdc190832d06960d3417982bf1476273446086d7044a439c3f790470bca04e42ad8ad88f4b3c3c4068a5504ce2a4a179c32d06960bcc0fd8a3a8e4f068c0858f0f0cae203455487e31e46427c1a187531e1e20345498491006227e40c282eb080e344c1ea806f1436273409b87268ea70d0c1e8839b08051c9e3bb8381165e05ac44a88df0bee224456c819f0b8a1574566465782162ab432b909f1e1e068c3f1810b155a195c1a18f230ea613bc3938491090212242f0863f0aca236c30c47538e4e2b3c0858aad0cae0d0c78781a30fc6373c20d8415005a009c0188de7083e2bcc3ae869d080619ec1cd84988e4f042c55682eb0fc6042c55686570ebe524c34ec49309220f4408646578cae042c556872705ba1a72393ca83147a1c9c0fd8a568e4f52dc756469d82162ab43f18493092210641a582e704be0fcc203840507a238a232bc10b155a106c20b869905bb0c94190908483470b740d185830afa15dc4e7856b15d241645678adb150617a409c81090666159e7e395b51265068e6ed82dd03462afa16ecddb05ba1f8c787880f0cae2b7c2b9869d0b02376c53e857d0ae6007c018812f0ae62b244e481091572105c2b38ad50e4e388421c8e708e4f007c013823b0142410a32bcf0f101e376c24984910902105400f80310cae160c2be8577138e416456385d914f604bc0848e790f421b5445546579e1e203c16e86570e4e32d4563472785ba1f8c2b9869d0ae629e4393820114951c9e00f8ddb0066087475646578eee3c3c4078dcf083e195c55b469d8926124400f80310b021d4c8a4879707a20e6c97a812b13c9195e6e7841f0a161d046ed8f0f082a007c018858120b2159c4e08a77025e2ad408484f50d3a24a4393938b0cae1e944558bf51cd91a761998dcf083e214ca228a4885bb1f8c0858dcf1e1e3f4c2b98a9b043f376c2be8aa3083e2a62085cdcf1e1e0f9c08587e310223f4c746857d0ae6376c55f8157959e107c579410b82162c14787815707ce2bfc19d821f15e61cec16e908d0d190b760858b051e1e055c71f83e715fe0cec10f8af3114236fc2b28adb09de1cec71a8a1f078204ec42a8f0f0836105c110877f0d3a37246e082270e320b744a048a195fe373c787841f159e52944c4899512b2408c3468e35143e49b454a88a10aba2b6a450c13b27721c7e787841b082e088434e8dc1044e10e44a0854b0bca509a346c6d70de21bac4a08dc1044e3ec210fc10b02ae2bfc19d8f0f1c7e0f9c5828dcf082e087c6df868d1b921dfc7118dc11142250416788a90dae1c7c12680811e5922a620c80270912105c71a80c9115210e456d86030ab60c9c40348a9882e3e2c1568e2491433c3c1f3815702162c147118dc11c7e2bfc19d821f0d1a37243bf8dbf07c21bc44038e350bca180c50f8adb078210e409d8cb28e3f22a44ca88a112b21c7a3bfc2250446370479089408d1b3c3c20d8417218a370434682271e822502346caff1e1e36fc20d8417218a37045f6868d0efe2b3a346c73d0ed226244ac90230ad22b6c21c868d21861b5c79f4bed95fe273c3bf8acf213626542c584170c0603848248a1f19262a523bfc41b082a10643ad90350cf62a540fa820f1a8241bc541421f8216055c57f8f0f1c7e105420b84ef08e615fc2b285710102273c56d8acf02720cec840909a82af376c0858b051c462be482c8a83065e068c55f8577159e087c857856b0b061ca456d89cf1b6604e45378157077e089c820421f95062bcc019801f147a086ca3a41a3a0b22bcc6e78033003e107c5678751215e086c794410b9e1e207408581a30efe087c74e8f170e5242bc741421f8efe042c0d18dcf0ae6376c2be8f211f76159c1f086f11e2e38d440387290eea1e442f28581215e087c6c983c118f228c456589c317da2b1263cc41f146e2bbc4e48ad517db0cdc1128139087232ca10fca2f15662ae44e08ab515122aec19b82250e8604e427a83bd043d1dfe08581a31b9e1dfc5f685731fca31e42be8ddb1f7531e66e785671c6a0c3c3ba85810afa376c36b8c79145e2acc55c8ab50dd61d0c27a8b59157531e67fa841f14d228dc4e48c7915a93fd65318a3113862b1463cc2cf010a04e463c4fe59b9e52842be8fbb061e1ca48574fbb95862bd420f8ad097db3c3c40e8dcf0836105c74e8a6701c20efc5698e832942416485790c515be29ec3a88ae1065e2b1c113841f156e160c4e3813925b11dfe08581a31e1e20743bf8a67142a2fb4741ce831bb62b7a741c655146a00cc00f9059043651d453d4bed877e3c3c40e8dcf0836105ca509059215e431456f8a7b0ea22b841978ac7044e107c55b85831f76271a3bfc10b03460f9c6e7841b082e15f45f6838b1bb62e8c2b98e8320b243142c08fe50d7a3d9c1d8877f083e3e54568863320911dfe5308a0d157629dc4e08227065e080409b877e9fcb2b245348a1715de29f44e483bf044e0cbc7ddd2f1026e3f92741c10b17da068c2be8dcf003e009c20b858120b202847418f2d89e6) (ReplayFast.packedGroup 6 0x27f4094862d012d0b860d180e1080e0d2c51f8033003e4bd4542906b14b107ee07082eb07ae07ec68982b32c960b665008a0504ce2822086c3d70f220dac1ce8fa6813305ac07081a31b9e124c20d841701320d2c1738bab218a0b642038b0315f629c41ea83d10d3a1ce41138a23152e04347dd875f150a0cd49cd837a821b0b9c1a5838f0cde0fca04cc16b01c2043471182e1147628e4175873907ae105420c90ef1a261014159832d069a0d0c1b68a27136a28a411387691312262c04c904b13fe329c8678605061e03fc0828a3103c21ca44eb81af0a7d0b861708abd067e0bac8778405056629241a1836d14c21c7453b42e185c20d344ed42e19c460b844e6833d05d643bc20282b306860db4198ca6d15021c7452a42e1803e009c050848905c20a6c175840509e603a40738c6301920bce302863e85c31ce417982c905c226e4535822526190bce877840506860db41598a5b20e22902159d0ef06420f5cb37410d856605ac07081a3160628fc0868a8505e629c4170840506da41c452c42f383460acc787816b1bce28fc0868a8516060cfc39c80e104460bcc1a6833108060db438e8a5886630cfc1ea83d114462a5c2b48add11ca04ec9dc899485e728fc11189d1261a0b2c52c410d81c2124c24887530eba0432159c16b01c2068c6e78f0f05662c0c7dd8af51bce28fc39c82f3046629c41118331150a1d7c2ba869d13a2101c164930c866307fc198837b8aea2742198ce93010a252a179caf5147e00cc00f834317f651d454242b38566007c01380e113b60d340508dcf09e603a45d18e3a85670bac070416b81c2068c6e7834f02d615cc6ed857d13b63eea129cf19146e28a41008a2484970f7c563416b81c2068c2488481003e00c40b5824b05da326c57682ef0b0615dc4e885d906fe2b42125c0e1069e092c0d19059150905ae070834f08a605ac4ed8ddb01c2068c6e7849309223eec54287510ea60432125c9db01c105ae22980e1069e08cc6ed81a31b9e05ac285841f1f7629a41eb8bab080628dc1b68a51043f0cc438e416b81c2068c0b582ed08a6376c1a78dcf0066007c20b87290ea23eec1eb90ef1756200c383821b14623c64793416b96a20382089c223044a29aa070c1a30216373c20d8419156205ac53a80e11bb6388c1c08aa3154a26fc1998113083e2a6c3a89035215e2a1c516837b044a32a2089c10b01c2044c550838102d612442408a990aee1764179411381c2042c2b98a9b043e373a070c10b02d629d43a281a315623c3c20c84171552206419a8aa104964124543837b02262a74070855b0ad2282c2ae8327137e2a6c40392e5219e1bc46e088c1192a2502089cf0f0216068c558816b14ea1d14554833510322a841259049150e0dec3be82b304a639ec1c986f102d225041e2811306b9094e159810b15523c3c0d18ab102d629d43a2833510322a841259049150e0dec1298dbf141615d454d8e231b8210e481b90c285673c3c08581a3156205ac53a874515520cd440c8aa104964124543837b04a636fc6e789bf240e2a6c159905a878f072474542b394ea105c31b85d30a5e27a41d981051cd211547b0425389de159431f8a9d0b6a15fc2b889bf15360424867938b124e2322125c10b1e1e2aa440c8aa102d629d419a874503462ac42f286030c0a2a74505813b04a62a1c1bd824b137e0acc6df83e11f8e0f1a1f0c10b15520cd4496904b219e0f1e2b88a9a8567042c554833504a62a1c159893113263992159c10b155204ec0d18ab10a9610e4552939b0dd61c7a129c13b02163c3c0d18ab1083610643c8903524da3c5c36b86eb128237041e58227119e0c744af89311f623f1c551875b1535092e08581a315623c3c55488191542180c54e8605141604ec2f2816b14ea0cd42ba90ab153505ae0d1810b15623c3c20d841920b22aa439c88191542092c1299035056618140b542b38216106420d81a31562094c81a8a8720b22aa439c8f0f10322a841258d2122921dd47d38dcf078e282c73d83e30726077c36b86f10dd607844df80b71282370409a834109e60f1411388d70c7e0acc4d185b505921ecc35c808e878f106420d81a302162ac4129903520b22aa439c8f0f10322a8412581c502d50e5620b8ee284a7042c82c8aa90e723c3c40c8aa1049627a40d18ab11b9e124424087290ebe1d741878a9b0bc22a8c50585c5083e36fc27785650c7e2a742f2857f027648bc08389be8497042c5548f0f03462ac41ca8a9b04a636fc2b28a9d04961ca43ae830f1546282c09d857f137e0d0484d90ab131217944ac868d1001092e6df91490eea159454e84ef1552105420b8e2308e637042bf8081137e0d041258aa30c86426c5a2898a84970d0420a94ad03ea083c6e4877f20ea092a129c10b072a2a6c5548f0f03462ac46e7841b003e114c20f8aa30eba094c0fa820f148e37245cf877f14be4e3c1f086f10592201c3198718872b105420c81270ba6400a1c0cddb1546373c2bd8a9b083e160c54c42f394ea007c01889bf05e62a6c1bfc12f0b7e042473c42f39bb62a8c20a84190ea215dc29f90af153203fc516814d810a053215fc41508321d4429f419f833e27741c08a44833f0e541bf89e682d700c424881870216282c543877d1e1e206455089e91a422cbc0b588dd11be22440cf85c51536)) (q (ReplayFast.packedGroup 6 0x106401380310b1e1d5c39a878b15120dbc1b98a77119227aa101c8171e1e20c455f867d102e3c3c4188abf040626bc82f89a9128a1ddc7e48ab325ce0ce42bd89c08407509420185e50bd228343e28ab481670dc4059820307260f5c4138fed1c3e1d5c3a6858e872702cc1b88ab7158620dc7878813071e2af2162c0b5107d080e05982df14c22924ac38267151102ce55f8099105a2afc04c880b06e22adc248801f004e122456187770b0228bc101860f156a17a41628abb107a2af439c82eb0eca262487387270726504c5308a0d15121a8c4ef80c5014202ca162c203157e026441e8ac3156e2ad42f48abf0eee02644058abd067e3c840488a6113120f34ad74203957e2b0c3bb809910162adc1018abb107a2af419f8f21012229844c483cd21ce1fac20185e50f8a2832101cabf013220f455f8ac30eee02644058ab70066007c0138031157a1ce417587651312262c87389450e4e100c5308a0d2a4a1f1416284010bca0db4a09820315120e744f54581957e2b0c3bb809910160dc455b823b069620f45c68abd0e72160452f898921ce1c9c2018a610f6a283252fd2770f4a29dc4e0813f00dd160655e87390132202c55a85e90a721ddc04c880b0e4e0e4c9d18a61141a1b5c16d43ef8eaa387a1c9c3cf0bee508a1b8c4f314d628bc1b88abd067e0e4c4058841106a20ac54c8abf15860f0c39c8767131226444c5899521ce22944a2905f284a4bcc2c08ab914be0fba2c0c6d709821ddc55e8739101628bc19f840b0b022a5c55d86d90e2a1ae43d589131de52a5e36b841b082e1a521c9ca6b06e22af404c8abf072603865178ab90066007c10c80e1149116061718a61205229221b8ca2f09e6106c00f8419004e20ec2c0809901422afc3a687350f162a2454b8a9906e20b8c530826714910dc604c8abf083610643a687350f162a2438d8beb14920b441b88f34952f13cc240801f05d6101407483ab016929ae5358abd107625cc04c8abe94d7106c20b90c505d213cc5358099157e0e4c55c8a97153210147088beb0e2d2a5e39d8099157e3c3c19d88150ed22b0c4c58e1f20961d6453b8fb3149129ae11d8b8d1016210441a882b15322afc561833b0e721ddc1e1876713122654873905f284a1fa439386d714c20b6c50685f7156a15a44e0867d2ae9297e1c98abf0132210454c82d114910fbe1f7867d871629221c9c4f3090220d43aa86cd0cfa3c3c70f8ac3102a2a641758393241e20fa51ccacd146f2af420f8af09457270420f89c8944f1d543ac8a7c93b7106cb3f49b98eb21cd24a5c3831489251e551881715e9250693b87670e7a29e2499c3c3077a2a5a496ca5514b2292c5008a4d12530cec495467d88361054366867c9193049c4644927950a049c56848e5851e3c2a46fca9d0bd22ac246ec121119f1d5c46448cd8eae387a464c4150832175c29f48c18eaa59f21ffc033003e086c78c8eac849b0cfc11283ff049922ee2f285ed0bd2287c3e28ada915716e446848a98d7222ea3f7c73f0fdd22865218ae714a9225620d8419291521564df8a7515522a7442a8a9a9123291c1c38a428cb7196c6b3485786464e7a42ac1091a291fbe19a937b24ed1f1620c8417028a156a3d9cb030bd22b923d2c3410ecd1dfe1a0833915511d163a2873915011d4e04c880b15422a6c2df8319128e189a38ec09910162b344e1833b0e391a1634290468e4f1b74981471f8e3e2a7456c88f315191c7e59e89bf137a23cc4e6471d8e7204e483f469d86760fd4477898d0ece1ce439d8af28d1b042c20c8417028a156c31a952c8cbf2bcc5518af1258629f2085c10b01322ab20d1c09903462c122f5c5eb15b9196e1c3837514e5195e1de837507dd193620d84151bb10ace2d182b28c0b1254962460387ae1a722fec03f27210c6640783188ba709d4abb45c58e9630922bac41916ed0976171825c86670ccc867454b871a2d4a277c4af0da912c63af8dc488db0e2c668416b8b4205aa201c80f15c50fce2688c5e87c318b49b143df893e215a1e2c0552a1d0b6e16d9620872720e4934438f8e9a17f21c0c46d09610dfe268865e81331e6404c437b88ee3faa198c4650c990c3e13d95be8617120c3e242e18d42196a159c73121f108de020958482df0a140b741fb890a49ba0b5c49f2a610436add8f9681c307f4756409981c20bac0708f0f02d602647918bab21de0d0c202836d065a0c841eb966f021a0cc451d410d90323cba04cc0990afe03840d18033003e00c408689d105d6101452c81fb07a21d4c1ce8407150a27f4094834b020a41b451f41fb834603840fd810d05d607142488031152e061c84989fd046e0f4c170423794b2099c538410d81c205ac17582b3080a043411b82f3952629541338a6c846f038404c82eb080a124c01982b3021a43bc1a1801f175608541b6832d0aca07ec2778481082a105c2b88e23046e11cc36a8081295a405c2f282e702260bcc185907114b50c2e39c830a85e726dc5268a4b026e42aa173ca2b144a099c51341fb813213bc07081fb05ce0bac7d3840505660e740d782f305b10b9e0fd809909de03840d18dcf14460bac1ea840505ce08dc04c84ef003e0b84a2c80e485cf023c0ea95b90c7d07ee04c84ef01c2068c6e7801f006207ec51183d505d6344c20381dd03c2023c170834328b2) (q (ReplayFast.packedGroup 6 0x2cc10683671e1e208c24084910bb23bea1b3c5bf0a222b945f88a7a841b1d14048820305922b3453c833b0ece262c8258b4305ea07d407f8acd149642242c793ef1461047e18980910586080c059811f041a0d9c1258657159a0cec39c8767131626544a2905f072a0e4c3c883cc8caf024451b873d06761d9c4c58995128a417c1ca8fc907261dd41e6c3a11d1e4b8c6c943958efa1eb413c8e3c87272a2c20f8a9086cf3c3c20d84190ebe049c81a873520161dd43fa87f10b6a0d9c19d8b5686cf049c80585b5059200cc00f8a9315e20ef43a087af1346417c1ae89cd1e36086452a915d059a29b2106c11f0626024416182031e1e208c24884810bbe083457289f901c22a4c51b8af10b860ef4566874128a60d9c4d189cd20be0d763bf83f0841b024416182031e1e208c08f831306761ce43b3899520be083467a841b083240d439a877506b9083619d84910902177c048836725c608320b6c9ef083e27da08fc31301220b0c1018f0f104602cc24884811c4622543ba87f30f22047c2ef835d02d90d9e092900a86bb0d9c1ae8a8e86cf1ce419d876b131625143d785c313ce0d761de92d482db1dd432a840b15ca27e454985c3077a0d9c4e6877f07e223ac47688f111b225144a6835d0f6218ac0b684dd25190d9e57b8419004e12245e58ad908720e5208fc0910586080c78788950fe21e443f98775062602cc1b38393023e504451d82d114a90e4e54983bd15ca0b2420c8417139a1dfc1f888ed128a3f2456681272822163451d855b059e49cc5364367912a1dd4048820306761ce43b3898b128a1eb435c8f5a8627024416182031e1e208c0598aff06761dac4c589952096417c1898393079a0d9c54a43cd9e1e208c164841b08321e4481a88950e6e1d6c5418acf17e20ccc07f89cf166a28f41688a568727208c1b68d41152a0f745e343138122080c787882315fe0cec3b5899520be262c825841b0832105c579841f159e0c4c541875f206a1cd454a87f306ce0db41b9944d13f6049c18683718646590a1b3c3bd07e10c4e78788231f66295a161c09105862ab446683ef1a990b0e5508091155202cc40c831315464c444c5904b128a0b0c551841f1536106c20c90350ebe0d9a189caa110321ce43cc841b08321d944c5904b128a0dc43c8903507ba22543ad8a75153616fc189836d06c90c4ea1687b10516291a059c41b082a10640598aa115520c4c1f7810b155a202c39c87651316412c4a283710f2240d444a875b14ea2a6c2df8393285a1ec40fa86b908110e4e1c88a4686e32ab439c810b10162a1c1b88d410efa3f24a298a9b0b6a170c805812713d10dc6543877d14ea196c4548a75150e106c20a865b184650b454d81f523490c4e059809115522a8c20f8a9b119a042c405931113162514189841f15362334085880b2622262c8258aad06cf29d419a9445148d0c4e466810b10162ab420d84190ebe40d4161ca871b96291a09ec13d0b1908363938d92840738fc70f88cd0eaa3d3c20f8ac7103e2b32059c09101662b9419d8203041a2b1c39e8769132a417c16183ef1c7d0b0e18983f506da0ef44cf8a8e841b2b9419d841b083223343ad8e3f15d240d439c8a8f0ece422c32b420395ca0cec56f841f0e762b1c4668e3f0d3a1d9c18b83c1077e262450a8a6712b21a347908ad305862b82059c0b31c7e207c70f87570eaa28e2059cf0f104602cc19b833b0efe0cbc51d8aff139a2a040708a930efa0dd418988ed128a3f245668f1b041e29546e58af081c3106c20c8791206a22543af8a3881673c3c41180b306263ef41fa836d077e0ef40708a6f140a29741c687911d1e2782070c0911e1e208c059831307ea0ef4070876b132625347de910905c6080c4048a090d1a1a8c2c64203882a105c2f290c90c5103861b68ef081670244477898d0ed6228c20b8e2315ee02cc6608a3b05d23af2059c4571dcd02461b88ab701662a641068203157a207c19d8f0f01c2208c55f836711de263404843678066007c01380310cae0c4c7de8a8906da0e3450687911d1e27aa070ca99156e080c55e881f1e1e210c56183c3156e2af440f8f0f0676106c20a841907ea23bc4c6936f15661d5c1b387c30f763cd4174867501c10d9e1e6839284072a641c48203158508360598371041a0d9c1c4c8291f96042a1b3c3710166083454c8ab7157a207c19d8f0f10462afc1c4867d0122265482f8367141a4b8c1b68387289a29da1b3c371156e02cc54c820d157a207c7878823157e0e2433e833b082e02444c9894d1316251439c84910902102c019801f004e00c41b385df13d6170c1c687af0c56189c77187790ef612d495e94c886cf048409e90b9145e0b3c1b3467d957a2afc54c833b156e207c55985bf26de264c4a6867c8e4f1a342c2467d956e106420b86270b0317949c943898b1e2a6455b8abd103e3c3c4118abf083610641c4838706ea29dc544875f20690e2655b8abd1532207c7878823157e4b5c3728a0d06cf0974530420d95322adc561881707863c3c1018abd10860cec1068ab71586080c55e833b102e124420c8489082e0e4c1e68ab326de2624811838925ba29dc1b78a8906ce18545068fb7155e2ad21c4c033003e009c01889eb071229221e6c36d0066007c013803111ba51344f5838514ed0e4e20d8033003e) (ReplayFast.packedGroup 6 0x1eac3d6836d05da186c4208d4d284a0e342c9945b23250bb617688428683107c0d1831702ae202c20d841709e6092c34a9311159626244ac90e717a6100c6d28d93018a0b02197ca3901220bd40ab87390166068c4058419082e2b2419784db09e6092c2df85850eca3edc4c985e50c490cbe17a849309021b5404880b31f7605b417a81a30e2a0c5e20d8033003e105c19742f582da02cc7dd8091083600cc00f841705ea3c3c18b832f85d21c3c38582e304321a547ca810d1b4a551436e8aee862f28e404882f51e1e20dc6a6883504961e640b680b31f76124420c8489082e0c4c3e185851f6e179430a81c507860cec019801f082e3c2c1a0835d065e0c5c166828b1b4a3a8c16d821886bb0fd475a88f108aa508218bcf0b051e0c5a1a0c7ed287226aa197cf0b062f55844b1896d1fb221a494093671c12550c6d54313883610643dd42f582da02cc7dd8a390122202c40a88131a9a092c1758e9882db02cc7dd8a39012212442408033003e00c417a8313062e202c40a8aa305d610141d4839f075606140b6813114a2087405a80970faa10ca18bc3131472024417a8ac90e7a1b5c0598fbb0832105c7878835106e353419d83c30b0a1d9c7db89890bca5992189ca3905ea2b2439e80b30346202c29c80b3034602447dd81570eee202c17a86d70fd24c0c3f383c3079e29a42f28aa31b262104351858e85eb1b5c0598fbb1472024420f82f50346055c4058777262226244ac90e70fd24c0c18b8a631f623c8456542f58122107c0598fbb14721204019801f082e0bd46a682eb106e3c3c409824b09e610141d483ab016a292c10e8b4885eb1cec36b8419082e0cec40a83c30ece3c3c4c4883521ce16043f642ed9642163a163ca2b13850b0e20d84191371097622a8ec484070bb41c8889084030854204410189220cba070c739067622643b340b3816620b4175809901c20fbc57f81f902022a0a0fcc2eb105a0f5c7f6809907de273c20d84190e7e39944c5904b023e40d43ad8acf133e0db4199411f905a026452b8d39175641c451e40e1816620b404c82eb07ae3fb40708a57139e2bfc57983411d261cec4c5904b023e2a0ca21836d0809047e1758101868643ba070c0b305d620b41eb8fed0122387c46687370eb228e4ac3839301c2107c5158a2714a239941a0810906ee4302070ca791592292c100837720dd02ce04880b31056042c9758e1f119a0fbc41287591b2628e46a6833b078203840808a791592298c52582cd20d23eca080c09101c20cec3ac8737083e289c3b4906f16aa262c0fa8a2b20960bd407f825305d24fba070c75901c2107c53c838314950386513838314a102ce161831302020e1c1ba80b31502038454940b381220c4c1618101070e0dd41c6811f071602cc1f4836d14861ce404882031e1e106c20c8417041a1d9c4c4902303f21d7c093944d0e6a0c343f98370841b22543c88a4483f31ce404882030832105c12583930f223a3c6c98a4b083e16fc4a494510bca3edc56a411f883610644f189e70f2240d444a875f02d9040618980910586080c78788230166047c3a28101041a0cec12e89f514f607e45dc82c72bde1244825894516860bd43d6865d01fe2b7c197c75b0ff50b1e5dc841b08321dd439a875b15be4b0c1008a4e83f30cec93b8b6f1316412c4a281f884bb0b0c04880b30626047c080820d0676124424082031e1e208c2ef87450816105c3b589891316264c4ac8945129a09744f185c325aa1b9431587af062e296c22a84dd0e461de43bd91090d1645dc7c1425d81220b0c10180b30626047c080820d06761dac4c5904b09223c3c411874516860bd407f825d0b8616fc4f787fb0eb627dc7d989dc84bb07d43b5898b128a1d1478788230836105420c87af0f621dd43bc86b90e6a0d9c28584090ec10836101874515ca27e454085c3065e083497183f114360efc12e8a6c841b0cbc47788ed118a25142e281f996861ebc3d8877906cd0406189811f0e8a0244161820301660b2420d8419041a0404540832f03f22a4c81a875b15e20b1c1f888ef118a3ecc52a42c787ba1e4416183c107da286a0fcc3bd03f22bc4163835d1b9629521aec9a11346231482f8b4306ba07d40ff89cd27de28ea163c32f01fe0484a2089cd209623b41ae41f9877a106c20a84190eb61cd4a5681f51686412c42988ed13460d74a2989cd0b6a048429f41018626047c3a280910586080c19d8767041a0c4c08f874501220b0c101841b082a10644c589952096251482f81010eb640d439a8775295a1ebc0fa85b5168614fc5398121077a0d744dd4101932a417c4c5894513222554161833b041a142c189811f0e8a02441018f0f104602cc1e68657020229f40fc87ad0e46198c1298a43059a296c88482db25c6281a0fcc65d072904062dc898b128a412c19d8b4305ea0404905917d11fe23dca918f0f1046124c240841b0816105c3d6877911a21b545288253059a43145348aef058e10dcaa18dd28203262c825833b05ea2d0c4a28f0f10463ecc32e87ad0ef207e432e804b0926120420d84170daa094c8628a531f12102c21c84370876293448688490ac604044db4657a0962b7c53d8fb3149d0f364a2874504063c3c41187af0f621de41b3865f072b1af44504367a5123efca83420d81220b0c1018313023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcce40a835d15e90c6e55489bf153a04e41d242f7947e28ec40a8a2c85cb0bb420a841708e60bb404f808105ca17542bf825d003e00c42be85710aca04bc17b88390756101406b81c285ef0bdc53a8a8506662a0217bc3570062007c09782f71316264c825885106360cd408489d1139a26fc199c81506650cd61fa8333906a3c3a18dc3330efe054c18d813915890cce4e889cd137e26d440a93bd03fe3c3c1f789c886371d2c3bf833313aa2a741c18a4c85ef106c20a83790e960c6c3bf8109066a21fc82582f703ea529c129431b93a2273418d89be86f32b341fa9276866b0de455489bf153a0cd44ea43799f5e0de44ea89d1063627321bccadd15b20c6e40a927685cb0bb42bf825d05ca0fb41bc878b0ae227bc4f189e913621d2c18d83332096262c2be89f9021a49da1d7c39f075e3d821bcc2ed0062007c0948571194a0fb43c582e504ba20d42be8f0f07ea0de41b983af1c910de65548a75150e26fc39e833506f2213c19943f595a22b3440a8a9a87e300cc00f821b073e094c72f43ed85da105420b91490eaa11cc176809f07d90fbe3aa841b082a00cc00f86750cf61f2c8fa43ed803e00cc1ddc21b077d0e4e3a6914885cb0b945f5883921050b9617684530902105400f8417016a20fc17294b70726094c1dd80d108e50eee41f82b51b350e7e69f8a87129629ca1c9c41b082a53aa1b9c31b13c60dcc539431b870a0dbc4f342bd8a22474c31188fc84bb1e1416182ed1bde45246bc83ef077d080e112904081f7092c07d8d4c83cb231c43e416d83463c3c0488fbb0496205c6a683ab21050596019801f005a009c01891f5042a20a41d0849882bb0574556820314e905760ae8a830706295a0aec38b112104fe24984810912025c8a78ac081f7205c7dd40b38836105407d81d7026223040594131882a0ba4385813e8167075c07d8415026202cc384813f88123d6ca5b40b38262075c40580fb0166024420d84150066007c013841702ca05b472186fd0142057410a86950cf61cdc3ad82bd108618d42b4813f0d4608e40f2925116920f6c6f28c2083cb202c20b80cb176207940ef83bb07b606ac1798c190ece265482f831b1a72097218dca29148629d46698b90827f105420b839d072604fc49642bd803e009c050815d092200cc20c8489082e21042c28fb70c2a0f548a392510472031407281dd045706aca2c416d81f60594098839e82cb03ec7ad80fb0eba04c40eb80b30122124c24884810836105400f802d004e1224018841702ca19ec050903102ba225424c95a100de0e848a79459282e025c4eb89e913ba04fe16890ca826302440eb81310e1205b2098c41501f6106c20b81d7101602cc248801f083200c47ad84090cea40640fa8729057a13cc421858f0b0a0d3404d813f202a059c646822b01fe04c418d82f30fde290c52d826714e50af60eb80fb082a106c80c8409082e431405980910926106424481650e2a023c04d82510df6162c2c78635057a156a1f4ca5914ae29345008b3114950f367ad839f882a0806019801f04010e761ce8a3087272aa454d8a9d15620e4c505439d947628cc51f89ff07273064495429994622a6c1678a6283af03ec05981a3028b1d544ed410d93fa27e440a89e881f702cc2488415083200c420b810d05da0a6406e80d3072603ec78781a30eae14fc0b084f31ea616342028d13073e0eacb428c8c81f70e4c176829901b2034c06e810d0166105c27987030e1205141f481d70e121c0c40580d901a603741ce8d8b2016037420a83cd01f62edc1ff8a24873b105c20d86950582242c5208a5914a229545298bd32aae4c420ebc01f0832009c20b81df0682158c2ad80a106460ca412f83cd170e0e720a2c70909e6036406980dd0922106c00f8419004e122430786150ac6051405081d7170e07741ea88430f760e7648581bf13b9075e06e841503ae54ec07d439385da0a6408680b3073a0e4a1f4cf851f4a3e8c7a88e2f1bc20a441eec2a5008a47e21cec0dd01b20e543848dab1d7a3c2c28584930922120420d8033003e0a4424795450a5a42dc3dc88432a12180c3cb8bfb073a10021c9c2ed016604341ca829901ba0e4a1cac5d10c76068a1c9c0b31e1e3d4c0d1841b08320e4a14cc2ed09e602cc1ee8f0f1ea6068c1ca829887bb0bb42798299021a02cc24984910902106c019801f0e1e14bc29690b70f72210ca8486030f2e19141ce840106962fec1df429981220a6422b8d5c8533105c6ba82ed0122043405984f305320bac3878f531e1d0a6627982990e123c3c0d18f5307832fac2024299882e3d0c7bf84f3007e142c7c483c10e063e2c35083671d5a0f34ad295210532258c6e88fd9019e463c71243cd8066007cb05900b04390f0620a803308323c3c0d18f530eae1f7429f83a92c162ecc1dfc2531d590e5620d841905d60e4e3e08404870f18542ad435d8e760cec40a876915ba0d744e843718e7634521aec993027221440a9425d84ba3d821a0c34115da17ac5114341868228542f48a10868317b42fb8ad2865f0a946454317873a02d217acb0515b617dc50f416d882e05b2176c417012205b677384551de5043604880b314723eec0b682f5065e0d0420f81a3062e055c39c87771016106c20584170d2a1c540868acb0d721b7436c93111b4a26244c590e7128a) (ReplayFast.packedGroup 6 0x54c3ad867b0c0608541a19409029a04020a9c033023e026441e80b309e237bc00f80fb02a650241dd4153822e124401684810bbe3bec08f8099107a02cc27881531de6047c04c882d022e20f405980fb082a105c278855f04061ce423980810af2114c405850b096a187498f8ad3138e012468a4153822e047c04c883d105a03ec059855f092212243078f02823f00b408f8aff192e03ea08fc02d01f61d8c05984f11bde15e451e89cf067e047c0a98af31066264c4288579139e105420b84730abe020459e8ada82a713c46f782eb083610540198419082e1d6c33d84730c0614fca89814da79e100208fc02d022e03ec24884810bbe50245418e6501f614b43b1802d0922045c24085df28122a0c20d8419029a3c8c81a811e829b00b44c9894d022e16d45748f0f105a2c1445d8626822f03ec2b98571016504462c494e30f8903ee08880fb105a045a0a2c145159e27ec2e08ae8828b2ee46fa89ee822f0bac83e8c990165044617580fb005a124c2408c990daa20b4877809906862bfc0fc8a8281f700b40d1884101f50436a6f8105a3f636aa07dc02d034603ec41e80b281f7105420b84f101f6027423940fb89e2105420b8473005a1244278810d01f60bac6f78493022205148a48797073600b424984810066007c0828215107e045c36a4145805a124424085d909e2043407d81110c060bac2298493118610048a483230f2e0514089c02d0926120400f80b5107e044c36a4145892210642448417037a05e40a240fb85d6124400f8419091200c420b812f01f60d0c0a64111805a1204278810d05d6124c00f81110eba0d0c0a983a7016a1b5441f415385d6124420c8489082e0536200832707aa051630a96188223020401681a3092212042ec84f1021a37bc22984150ec2044408980cb040200b43b086550e521cdc1758def08a6202c20b86fd27ba0b0459b82f3028a29fc5218a2914b60b2c1264145805a105c69c8f611cda0124a729496822719540168ac1038626c44f789fb13c627748fd81090722363a088c02d092213c4086841703461d842c482eb1bde106424483fd022220fc07286fd27ba044c062861524e6156a089c033004e12240648239248e1f12088c3fd07f6105c01687610b1219541758def08a6202c2488033004e1224065810506061bf49ee82c104720bcc19594ab026a1be416c891105ce0cfc0898ef31282525c4ca804900964ee43f78a72821b00b441e81a2820b120400f831681f7007c0189116805b00b407d84f1016503ee1c78fcb021a3c3c0828145005a106c00f8419004e13c427989731bb61f0404880fb0af6158415f80a101fe04445588af513a228fc0a690591b79044624884890c1e04445478aa115a6271c51a83c9010a0ce409c815310fa411c111822514ce3c845704111902e28b44df88df010a35fa07dc0fb012104361898105906204343ee8f0f022220840a2802d0f321244240863709e225cc6ed8091020a251c210825504a6033c0b685db0af615842488031030a122430781df06823d941b98fcd13d105b62eb816c84a700cc00f821b04a60e7c1498c6f1ecd0956019895a84a700cc00f821b04a60e7c6da4105805a043427880911bb625cc3ee8a3504962b7c2bd84b10bae271c53d89f5020a0532088c111106240ea0ebc0db1b55044601680d5021a20840a2801f00620c8c18f834906aa1dc43ee81d7072a175c09481112cf215841cf968283af00b408688210fba075c278969d1bb605b20ebc10d0fba18dc016410d8f8600b408684f103ad0436019801f0d9a25cc12a402d8066007c12e810d057a00b47878f5312e6376c12ad059077505163c58392805b106c20c87bb05da105420b8473021a1f0c12e8491091257d4016861505da071422984171c123bcc77384b926c24a1a016c7c31062106420b82e3005a156c19182ed028a0b12016c2ed2bea027415e802d021a097420a84170b120d0446782c303be06947b38255107d0b8e3e188311eca0bb404e8145057a00b40868419082e0b0c2c4855b06460bb4162cdef0066007c10c942b077d0b0e3ab88c90fbe1e2c1cf42bd805a0eac1cb42038f662b62088c491083212240188417030a59e430a855b06823d94745818d1ca500b6016825d05da122420b82030e9a20c41c987730e2241f419082e30221080e016810d04ba120400f82031e1e3d4c17582c4840700b4086825d05da124420d801f083200c440587bb2d4e020404e95f5057a1d6416189db0f161ee40c282e501fe04ac2af968b04050b9624884190912105c80590970b120c8c8748386857b0bb404e8def106e0d5c018801f025200cc1f783ba805b1f0c016810d04ba3c3c7a982eb078100b61768def003e00cc36682190902114c3cc8491082a00b42448031082e20c41c987bd17d611cc1c7857720b23c3c3c5809d0256094c1d7839f07e20af478f4203936227e44f8837113ed0436176825d05ca080c018857f003e15c40959099090202d43ac8491083600cc20c88350afa276c787810d1bde086418883a3030a1f0404b4203906a0b943ac88c90baa0eb4176857f04ba124420a8033003e00b401384890062105c78790610c7e1f743c5857d0aca186459c83f50d9a11cc6f7808104320bdc188942b01fe0c84196864f063624cc19989cd15b22bdc4ea81390405)) (q (ReplayFast.packedGroup 6 0x27404080fb0a1616240888105155a28f457f89cf15e620cc19b8109132504160598415082e11cc04e8099005a042c421850b02221624040880b020a1dfc0848993287e2aa451d8a1b15ee427411281e482132534428802d0132042c4058419082e05540a78135026e14442ad8a150bca189a082c0b3082a105c239809d013200b4085850b0922120491c89c70b7e3bea080c0b3082a105c2788473013a37bc07d802d0132042c405841b1056159408089cd137e273c4e889c9138a26d419d811f078626244ac90e7284a4bcc36b869513964edc2a28684820302cc20a841709e200b404c810b0c7215942b8882b0c3611cc04e808108a6202c205877f02022ab45678aff15b62c14089873d09ea04e468a83c32156262428885ef0bea3e3435393e6820302cc20a841709e202642b2857108e60274040810115361c74562410181321dfc05984f11bde105420b847301020274016810b105615c42b28639020a071430d80fb1016124c2408033003e04045548af116062b6408489d50a221b5410c95f52a8a04347c041098eee21fc4a293cb14a904060598415082e13c42b2857108e602740408099022626248118101153a0c6c27a81390a9203fc2888109020e045c4f44101816613c46f7802d0132042c2b280fb101604045198ad5170a2932080c0b3082a105c2788473013a15c4089898b20964bc42a589451312408c8738743005a026408586391056186c04084531016102c27a81391a2a3f1c2a480ff0a22045c08083c30eee4bcc2f787ab19963e3208bc0b309e237bc20a841708e6020404e802d0132042c41585710aca18e408281c50c6a186c22980fb09261204019801f0daa0864afa8c2703be04348fd8a7d02da06ac184410d882a384caa289a71f1d041601680990216202c0828117021a0fa208bc0990efe00b4085880b026e0554443899502262b3457f8b0316622b62089c02d0132042c405943f023e2b3a086c0fb005a0264085880b142e282c50f8a1b170a27fa082c02d0132042c40589c3139a26fc4e889c5125226ca080cab116062b444fe854b13a103861ba80e081f703ec32680b308a6106c20a867b0eba1d6c39b94ad0812195401680990216202c00f8031082e04c42788def0dfa11cc0ae8081013a04bc0808911020a0ec41dc88091086159442a8515073a24b408682d1292e01240258e5c821b00b404c810b10160e7449682d11e9104167b081651cd90406018841b082a03ec33d875b0eba007c32680b3082e13c4239809d025e00b404c810b0922120491c813108a604041dc8112820303ec32680b308a61954016809902161054204841b0cf61d6c20b84f108e6027431a875d10860444018801f025e057437e8491090248e408083b106b20434018801f025e02042488489082e032c0d581171cea533408284e3009624646f693a91cc5045e02481051f1a00b404c810b101614444448d331d21041620b9497096e12cc25c8e2682033d8473681c30092032ca4b84b70972387207dc02d0132042c20c8101022e04c427880fb0c6a210c3fb87f3278e1c5207dc1170202114c0168099021603ec32a84150066007c20b84f11bde11cc040809d020a032c1e682150cde04fc6ee8d41029a03fc1e281df033e210c0a98f02833f00b404c841b083240d41068a8707162a520a9c02d0132042c405882b0aca0fa417a838b0e722a7468a89be829b0db4019801f0832105c8fa83230ab6162430d8e5500922884779413f820213c420b802d0132042c6f7813f020a0f3437e8911082a11cc065813108a619547868ef3292e138c000804912323f640a68ff91e6a06c4733414d9c3606c46f941058202114c32a8105027f040420a841709e211cc04e80811bde00b404c810b022e114c07d8491090248e4019801f006204ac0a6856502a63cc410a819f027e22520cfc02d0132042c40589ef08be27c44fc89b10a2234520a9c02d0132042c07d810108a6045c09884f1082a105c239809d029a186c018801f0256124424092390caa054c05a816d9baa146c6c841538caa02a48fd883f027e19bc8a4414d8062007c095802d0132042c248848124721954421814502220604798809723f6369a08bc10108a600b404c810b01f6124424092390caa124c019801f091200c420b876d1e76160c2b5857d022e37bc1c486fd2292183c10a8911029a04ac0a2921113ca453c0a98dd51b220596024949682a701148fd94971ce50536016849101320e24085876d082e040479d81171bde15f42b584890c1e105423985830ee2114c07d8165029a032c1e281df06823c0a0a6c655020b0624082411789e2040601680990216106c20a80b305da1db4384867481f7105420d9019005a02640858709082a106c80c86b90eb6142c32a802d0132042c4058033003e106420b82ed0af237bc23985710aee157c04088431c4640d437e9149042a1dd43f9891101f6049c29f85b50202045c1068a87137a2a4c1c58b6c822f00b404c810b101635043d889a11102045a08fc02d0132042c40587390f4a1d9c19d89be822f1c7c3bf89cd11e626fa080c02d0132042c4058aad147a2be454a8a57044a0ef4168904481f700b4176845301320ed421188fb123a138c7b0819f1a822a5204cc02d08361054019801f01f6045c08f809905d620f405984f11bde) (q (ReplayFast.packedGroup 6 0x72426181931fb5044613b9366821b029c2d8915482174de49f092df070252342b1963882131a844b34105a25e0392080c01f221e58d440240fb8bce4cea070d0cd1d1502ce305910e8133586c79e4091915a4ff2019c295174d00c635080bf0d7d00b636e8f74804f0ec40de401f9b9e00b404c810b0836007c0138417016620ec070814b020200c42bb856101220bb438180a10d2a03ec0198ad3146a425457040fb803e009c0508417147a36ec56d904d15f100ce084810d005a124c248809901660e24018875122921e5c08080e10296042c20d801f004e105c2bb856101220bb438180a10d2a00cc07d81050742279207dc417147e2b7484a8afa806700c40598109021a142c0808099071203ec019801f024e086c0828a3f15ea51d4493410581f6106c20b802d0132042c059883b006215dc17687030d2a12441c484890ac2183c04881050066040400f80fb043600b404c810b0e12593a086c0b300621d448a4877501c200b404c810b10760e2479989e913fa158407f833913e204e42f48724821302cc0168099021620ec24884810312170c2ef8efa8063040404c80b3071203ec016810b10161db48a48775021a04440188ad1159228c45678a9b13de1d0419b811e80630264070810d022200c40a5801f025600b408580b31076051408482ed0eda45243ba8491071212242b5860f0902176440581170e86044c54e8add13e20ce408fc38d169d045e58289fb1176041c73b411382220434059802d0132042c08482ed082a105c3b691490eea11cc040856b01c220ec1c4880b02262ac446f875282270ce459e887d10fe0c644a289fd071a3f22088c02d0132042c059883b021a051420a841702120bb423980810ad603844058aa1158e2ba456989f50e8613d41c681070a3224944f6410d805a124c248809901660e24085810905da105420b876d22921e5c41d84890ad6183c239880b0222043408b8aed15d22b4c5988a14821b00b404c810b0836105c0598389107603842488109082a0bb423984890ad6183c249876d22921e5c088810d02261a64110930f0202202c5188a9b158a0a6453183370cfd045e01680990216106c20b80b3071220ec070849109021764084841505da11cc244856b0c1e124c3b691490f2e044408681130d2a1c1436b930f06821dd404081011016045c3f38ab1160a28fc53885bf059e3d2a08bc9ab135a22044a6814f0a22189a089ca1915f22bec5658b3b15c1044607d802d092612040bc81df01a21b54047410d805a026408580b31076124424085d90222043477d4111805a124c248809901660e24085810905da105420b876d22921e5c41d84890ad6183c23980810202202c5768aa1158e2ba45698a3516624d6450a89df14cd043604c802d021a2a6c2df8aac821b02cc016809902160424176876d22921dd42b580e107120ce408685bf0a222c1456d88bb02721c92086c0e1067202cc016809902160424176876d22921dd441d8491071212242b5860f08a62b445678ac5027217a44f987251f2210f49a74109805a026408580b31076124424085d9020203840a580fb0066007c01384f10e120244050815704963bec2df8ac9146202146c182192a89040620b8ee7020203ec01681090122055c04c810b016620ec1258417092212042ec82ed083643140868efb0b7e2b241c48fbb0e121c0c174823b087610dc22b8d5d1e163c3475e80d30d7a382436e93f2821b03ec565841f15dd04262788dee8203026405983890ac215dc048841b082e43140808afb215a2b72080c02d016615dc17684db0ea245243ba85610836105c8628099021620ec4058101154a2b8456b83c30bd226943f54101805a026408580b3107612441c484890ac2183c249875122921e5c2bb82ed0e060244174841702020d0416d81091f161b7453285e914cd042621c8a650dba3c32080c4171f4a3e1436e8457087235fc53280d307b103860168099021602cc41d83890922106c244841701c213c438180910d2a04242bd89c713a2272c2b0860f02022712084c41b082e00b404c810b01c21c0c34a84f1012202cc41d838901f612442448fbb058e092c2b7860f020a107c56281011595041620b8ad515de040621c85e91f0903860168099021602cc41d83890922120424482ed0b0615ac2bb89cf138e274430789c52472270c2df85e91f3502ce07d802d0132042c405841b082a106420b80b309e237bc2398081013a04044218e23020a042408689c3139a26fc4e489b513960cec08f9437132226ec452875f262a40d48a4865d137a1dd4070410d816613c46f78415082e11cc040809d02020264016810b1086388c08281090efe04345548a9b023e157c4c981131539043605984f11bde040404c802d0216210c71180990efe041420a8417016611cc04080fb005a0434346855f141e2b2456681370e76428a086c0990efe02cc20a841708e6020404e8105021200b40858843021a0442089c8511679044604c877f082a105c05984730102114c07d8a3b15e22b6457b8b3d10fa220c4ac88a5276e4c5421e8c911de5043601680990216202c08f874913260db41ba838d10a22cf484e8a8d13e228443c88e8e821302cc07d8099005a2ab45678a3d15fe273c579855f066e1cec8528ada820b0264016810b108602cc20a841708e6) (ReplayFast.packedGroup 6 0xec09a8e091e1a125c6d540b5816a040c785916900b2028c044960f28b2033429e8e8b031238240988e5501da2df40a841319dce00ec02c8c630a7a583c745803d00ca103c7868ecb061e3952081cf0b0076022477381030e0212cc22c813b09c5040e0448701011204c4704408b807a246c48c891d11f2216c2138425011607dc081416d831a05c20adc27b024504ee01e806509661164207891b1232247447c8fd91206216c7ef9287290a4c840458227079604ec121831d11ae24c44b0815b0db6234427c85f10a8d056e76f9103084d02d601d80891dce3c2c38080b482a3300478140b5819a12cc22c8efb1c123c34271803d09661164207891b12323f644818fdf250e521499093d9055e1b6c158813b04862354a2d80b4826b0224098c1311e1902d643b8599112500ee773803b016a12cc22c8dab00720a14a7440b5811205b401d80891dce25fc48e885b12323f64259845909b636ac786803923c2056c8098e0880770224756813500be12a405a80cd05923b9c0a881890966103c01d81b317fa069423e4151811205440b6c7011e15054677380891d5a04d402f80cd095202d40a88f0b059225fc48c840f1e1a00ec0d981a51df65534745415181123ab409a84a91dce19c48e180cd059200ee4bf89191fb2382472a8fdf250e00ec95a822708b24f645dd833d1a6d04d676d8135011205440b2cdab2bb63c2a0a8c13501123b9c22c84db02a2056c0aac2b51b5505463808f0c8273491c65841359dce022475682c91db600fc7d08459096625fc48c89032642247442d92b500ae0194207803f292e4c7c2fe93d90caa0cf409c82250432091c0f388a710a2040c0a840899d7a3b9ca388ee7026a02246d5413588b200e450e408981123b9c09a815502ca3ab49ff897f123643cc7858ecb28da45a20b2c0891d5a4ffc7738459096625fc48c89032642246c45690f3256a04d42078f0b1d960a3c35295691fce4a0c3a0879f0c8654ba0aec2791e1505560aa8edb09b6023ca6489191fb2267470441558966116420781551dba25fc95a891b123243cc456890304f21a94ab48fe7250607ac990877b0e82190cab3415588b2136c047899a826b3af409a94711dcd04d675e8ee7011204d40aa91711d5905560ab815c826b3b9c04481350a4a3ab209ac135007e00ec29e8e4a826b1164259897f1232240c99092b50d724f6411f81351d5a015c29e93191d163b6c72a8155292e4c7c28985430d52534a09ac6b91db6525caa8931e8113022404095ea81133b9c0b68ebd1dce04d404484a90966103c0b2800500763c2c4bf92b5123643cc4568179033e09e45b992832ad23f9c93d93250b2e16542cc87a70c860a74470419f915a39445fe827925063b1c992859106b20d6c9218e8a82f33b9c4bf891b096611642078ea91c8a43cc5f286a516e64a0c6fc89131d4616640cf8eaa82cb059436b84b3081e4f644bf92b512363bec78592830b2a43cc94195691fce165c0d14165811212a4207897f1236246487988ad1fb23bec7858f0d133a5534ab18e8b02ca583476541659bf23a8c0d58279249a4bfcae68eaa81133af40b284b308b2103c0bc8089007e00ec76e8e4b12fe246c8798be50d4a2dcc9418dff12263b0c2cc8ed9033f448474540898dae01942598459081e4f644bf92b5048a246c48c891d21e623e4481885b2642022409c819f1dba4a0cab48fe70b2e16540d1c7a716b1067e816949682f30594207897f1236248448c90f3115a441c0cf803f02f1067e0b28459096625fc48c89032642019448e885b011204e44909107123623e445690f327b2091495a840f02f2525c98f94630a1a21f44ac9023220659742a341799dba3b7c350954d2ac609e4150826d2ad23a2c76182d506b21e640d5953882cb12cc26d8efd1dae3ae4047897f2552381209acebd1dce04d40ae80391b5505762598459028a36aa0abc039007e368209acee702da055c0b2808102ba3b9c22c808109b63ab490891cd01ce06242858135176a3c0a0aec01f0d5a12bc05184db1d52484433891cd01ce13bc26c8ffd026a1bf429093070b6606ac8d941579dce05b40ae8efb0d72055a0b2cee702ca05b601e946f1d7905960b284af02da00ec75689811ca905b67738ead0ce247348e084ef00b2028c22c84db12fe4f6448e823b10b6479c8f29573237e1edc38c41659dce05940b68179007a51bc7594179807a53249ec891b1232247412088f91206216c760837b252105b601e946f1d71059635c8ee71df6055c0aec03f1db5055e76d84b308b253249ec9497263e4ad448c891d0e8e1444321890310b6198c99085fd12ae04e419e95b482ab12cc22c94c9292e4c7c95a8919123a1d1c32182251206216c3318fb529b617f44a8813920a904de95d84e0802b018c25c803d27b62eec27192cf047a090c48d891921e622b47ec80bb026e0f2c42381e904fe1a9499286c10d7e1df43a0865912a6104400a84fb2505048e15681232315054e0e281d5235a3a2a0a7c72d0b65053640c8c36828b09dca74413f80c612e448c891d1fb2216c05e80bb268a485415582a7026e3f8a09ac01f2422473433885250952017c3568d1909de1bf48df8b3f03de0872098c4db02b63b9a095c2a1048209cc2cf41278d560a84aaf9166823f3354672881519cd045e8d091748227)))) (q (q (ReplayFast.packedGroup 6 0x1abc11141878b42135c0d841799166459a0a8c7cf2c8100de3ea8c63036e00dc97e414580364a9a05ac3c522de0d1ca1540958a66058400e4015802a3b9a018c1c511ea3c3a00ac031028a005405a809508de456c8af8dab02f23bec785870502a24bb448d90f3204905e60a280b5012a11bc8ad8f0b0062005407d8dab175e3c3207dc0d11c11025600a80b501a200c40a28dab01f638248af84b31d5a3bec785804325960a5c42f886900d6103c0f486a5108a025448b41518e0a054207dc031002a02d438080fa82a7063474540fb9b560344756804301f638220a8c4b302f2139207dd4d9015a219c4268ead23163c3204ac59101d6103c7ec900711a24a1c1378599038a0d640c38e8a802b005426d803101c9005675e809501f605440a284b30062005426d82771aba457c14a82991df6395402092ad278a1fe442f861d1e1e3f5c7818153225a44cc14d85910cc90a66237806d04ee0584299903121ee083c32a812d031202bca918866852b051400a815101f602546ae846f22be01b402986b9014a12cc77d82951d5a010c9048c5d0ff2217c30d861d1fae3c0c7878e5502a61fdcb1686132d66050c8ba8c89022d0a560a8814522be3bec23786b91a2203ec25984db0a6640c487b823b209e3ab4021900d18ba0a6c30e96151e0503ee0a880fb052a0a646fd8baf1d810a6614a815101f6366470442959d7a054407d8145002a3c346ae846f1c123c2c4ce915b10da58bc756401f803e3462149c01f0d95068600f81a084ff007c5eb426d803e2e2a0a3c01f028d08a600f822884d3007c7fe425d803e486212ac01f2bed091e00f923a8447007c8f74221803e1bda10ac01f260d083600f92cc8403007c92041f9803e4a4a0f5c01f244d079600f8ff2838f007c37741b3803e3f020d8c01f093500d600f803481f73af404a815104ee00540a28d5d081e457c23780fb1d5a3c343508efb036244440208ecb1caa0584299950d0c2e177474540fb8966103c021920918ba219c42f90fd1e1a03ec77d41b18d4212cc62e93a52226123442f409582a2051400a8d5d012a11bc8ad8f0a812b3af402980a522be11bc756920910c2246c7858efb2782129c6478f0322ea148426b80948357568c4b2897c83474f1ca5f4177a9c23c020a2cedb02a205dc02284550966051475e419f84f6462a0bbc4552bf602d20a8c0311b5502fe37e8f0e80771a9413d803a81134cfc8ef400f853e003a018c03101ae02d2018c0311d79012ea84830b0f7242dc2ed40318062022426d80e722be012c773400f86b6166c0e4920110da222c456800f02ed01a613a86ab054a174c4269007115a21cc46988b712e24a047fc92010b3a0b54a0086e3038e01a41f593ae8097067c11140319d7a00c404484db01ce012c1118ee7097201ac77d91c910da43cc785927f232e16e4ab4404b809a0224a2e945903563a2c02580bf1df63b9c0518e091caa3f54100845302a222d205fc04d28b206ac773808903ca3a2a025c04d28b206ac745818928ba12bc044804b0dfa068c2cc81b11da638047268eed097202fc31193d68363067c6ff8deb1c1e1154ab741a39dc63b5c70284b308aa07e2025c0890346012c77340bf8a22103449c88f911aa17348be869f2535012e044945d00965394026945903563a2c05f80890096166422a8edf133a4a4443640bf842a138a025d4e51c0237fc6f584551a6100c675e81b3009600c405f8efb04463c2c2548be508a622d49d086550eb63b2c47287a90d8a43f449093c10a42007c9138f02817f07ac05f8ee7033f088410040bf811238046fe8dff1c1612cc22a84e3123643cc5b94031833e088c0188eeb1d8a02fc771403184463b2c472820d08a622d478680311e15067e04481a30362067c7758ec5017f02fc774419f811206c4a72819f048e115410642479dbe02fc76e41b1a9ca38046fe8e0d1bfe382ca6589652ac5012e0d9808909b6039c0d88ee7003e012c2579219048e114c9d08efb1d963c0c28585330b26187472a819b04a71724800824b923e4f02123c01f011212bc90c8e09048e3bea025c01f095e4864025824b1dcd093628885c88497088477d801f095e4864123c13123ba2462025c0891c0238146ff8e0708aa138448d88f923a637ac0d292111bf2012c21282398a16080e0b083c48363080c773822300d60834229915b1e1a3ab40d881228447022470442038366080c1118ee6844f246c48c88ad1fb23fbc0058ff884470834110c4551db5085648d891911f23f644ce8edf23a63962106ccc91e19068ea7281a31dc5080ea728169011238047028dfd1c1a37fc22a94cb123623e48e98deb034a484413a84df1bf106ce0d98ebc840312cc0fcd361239107ae0448ee31dae381477e845517c906ce0448ee71d163bec704829f239221b444588ad1d9609d41ad81b2817f558c14780be8063195401841e59df61664786929110da472470441b3a7a2003e007826883633b2c1438eac833f37f4767819f1d85068e76b8e051dfe067e4ce8923299505e63118f0e82771e541b441358b2618742e540b5802a3572044c01501963572023c507278d00eea8d8046802b3b9c2598459007600f405a80151b560a5ca7440159dce00ec05a8459011200547044089819a0222098c4e11e05040e32a9510816b02d478580890e02) (ReplayFast.packedGroup 6 0x1c0407380bf039601fc05a870104c200f425786ad014613540d885a90b220a5412e86fd28ba01e40ed95650d1e1cd43e894bf0dda19548d4875d0e9e3e1c0e286090c0241e422980990b122d2c0a58fed031202341d8885906b2222c47c8173084e3a5a05ac0bf062e058c6ba80bf02c635ec05f81cb00fe1c040b180b50dfa028c257920d0b2235f4a2e86ad1afe4f0448d893911f235cc6a5917d0a22195494c85c6816b039c230807900b208ac05184af241a517405a41639df61bf405f863f0e02098437e94e10e023af41208273181101fe03f801481ef1bf40a7407f817e01fc6ae40f1839a30aa05ac4d1066501fe03f83928117076c26886930dda04e203fc1cb011601fc05a81bd21f502d6916808b817e1c040e580a3095e483403f826109a202d404581db2aca06f41b186ed1f0e0714304938508a60264b458c608133586cb2b82af013253b473340b58dfa02fc38081cb014612bc906826109a2101404581db003e16a4ab286930d1e1bb409c873505fe058c3b7835681171bf40e580a3095e483403f84d10d5a0cf40a786d480ff072c03f84af09a21ab419c91b080ff1bf40e580a3095e48342d68701017e02d403f808b17c20e12045c169007a116c0458be101e259549ed823c81e30d74121408b88b600f407b845b007a022c12093db1c72386c31183eb223901fe13085ad00fe16b40b4803d08b62f8407b845b007a07f432a94bf01161e64078851108ea4d3a0feca21292e187431184b91c6503deb2a8370816b02fc38082610dfa072c05184af241a16c42d6803d00fe116c05a818901ee0bc422d863f080a098401e839720c23beca708a212b8207f414443978312101412182411df60a246b48b4a81ef01e426880f729864ed479b856d0abe0f1203fc63f080a026403f8c2b1cc23b8205ac1cb0dfa028c257920d0b5a00f422d80b505e31954510949729c212d477c40b588b6072c05184af241a16b437e8701017e09842d88591297e1e6483091b3016a0e5cb2a82f11ec60a1c7a642f18c7e57045ff94d705e214221cbd4e1057e4ca473e40f78b6216b407b805523fa20bc92d957e87271c0405f80e6870b3d747b7819b1cdd0dc69ed8e2c86bb116c078819b23a62e8470d40f19be603c473e4289a9c23b2c60d83851855090e7a68f350336399a11ece19050e385203fc07f1dc1022e70b808b1ea108e6b0d8ebc83ef530c90641cd9892204462541cb8e0202fc07441378a8217e2078c137268d022e22d840d007a018c30e84e1257e246c48e808b0396073447c885b2756109c9a2850d048608f40fb80f0817f3bcc75680bf0196005493c83711b5602fc00a823900da034426c80a507264824144886710ca218444e9001123611a41f9907906fe153c2ab8e8b1e0612d41ae8efb044614b41cb8399038a0784892831f1caa097c885439980da034489682bb057249443b7858e872f186c272435d8b36064c30e84e1049a147472a841f06ba442a1cac45309c10e4e05f838f81a23af21b8c01524f20dc476d8389a2be3bea1b8cdab002a08e405f85b506e20a247458edb1e062e1c2cc84a728ca1874a6343718b6a010c0688e8b06aa3b6c07085010b32219425394652002456211cc0bf06e213643568015072649e400a806d09b23b6c6d58efb1e06164c30e965b08d239541cb93de83e707cc19d40bf9de638241c78239072a028c12a8f030712188405f438999e2035c75e80a304aa3c0c1e38389123212e427243899fb20a7c9a9424b88d241e211cc4b907320e3c3568395095e028c88284d100e63bec93c84691e064f7c83c861d0a8208e41e385fb1286092a11cc61d0b220e2476593c1123624e411c819b072e395211cc24d0b9208e472a439d88d24f7a1ccc39922be3b6a1ccc395071e3b6c35684af014644140268399073e0e72199d07906fe0cca1cfc46319750e7635684af0146441402684d100e6118c83c837f040e0cce2ab83328733499ca43433b809e0cea1cbc04f24b60cea1cac70101c90e4e2538339290d0e3e18b838d802a3dea1c4c04d045509f613e8db905023c7213ec27d1b8d0e1e8be893b0499094e30e859304a5065614f835b04ea06541cc941f11c50dee114825e86f3085483043738f7e16ca1b8c4ab0b4e09a21aec23b183d038e05180e286ab5814745431b90ae42c418d43498e621ca429f434183a2074c0498f6b2a760be219ed4ad06790cfe60282d11a165874686433daca216cc396867a81ef03dc07a85b28677029c07a8034829f08540a787da8673029c93381b0866f58dc79a43358eae08543ed4333ab5603f601a850701f90cb66a3961b1b850c76134801f19850c6e1fb821c8633033c6d54317854e3bca17ac0a701ea017c18082f52ae619ac98043138a9a4592188c35f0f2d0c3e43088ad16e10c2e3d191728613217c7ec92748607148421642f784ee580217ad0e10a525312179c8af17290a76358829c85db1abc45e42eb87c60aea173c62319050b9699894ba85c71e6449c85c685b7563c79a42d98f5257a488842c78d4a22ac81242c58c42320a161c19d2b290afe2c9861d22c64f02019c033051e359215ec6b3216d0ac6359851e855f586c74a408980d60222155c0811bd10a9e21a8014852b135414a429d8b5606c214cc4d72b910a562d586b5036109be1648de8831b)) (q (ReplayFast.packedGroup 6 0x1b543df87d1252e1cd42d480b4829f1f444bd411f8e02006407b807f063a039a065c5a9197d01261a582f880331bf431f8018805713449fa401981ee1c04015801900fe007437e86ad0456028c908945d01ce48341d58d1309de1954338866f1972032c229804901fb057c9b98ef281c7406c407881918a9032eb0193850dda140c7c3853f0a761112024cef31db6288401f80491a91006637e863f01ee1bf401580191e1d02d6356910504d2038a015c07f003a4a5c35680a7241a16bc2d894c3278e02d200cc70100fe007407b86fd0d5a032c36a87d10f7e047400c920d0b66140c27381db202a085c1d6921101d1006600c802b153e0864858902a81971b34380801d02b203dc03f801d0dfa047c906866f0e02039c0a7816301960844105885701f9058e82c877307620c7c3ca836a82b35174074411f803200ac66e8aa6823b4164857821682330f6ca9340cb980a052423f80cb067e0b4468388191a1d03de38084af01d1032e065861f0c463d1a065cf4b0c423d1204ed21d250a0caa00ec07f252e1344356801d014612bc908920d0232032c12e86fd0b520a540de93c70e6a13bc1838757013a026c6b840cb803a01fc08c9211095e028c94b84d10d5a032c37e81bd0c7e073433784ef013a1d5c3a6809b1601032e03f80cb095e028c90684d117c204ec0ef80f70dfa08f4841846909a201cc9ef837f22361bb41f2921f05e103de25780a30d5a03dc277411980fe0474337801d095e028c9069211252e134438080e700f20c740e681bd02761bf43669083029e046431f8169023e3d847b48ec90291053e3789369221d047e2f194a10ee607dc8a0411d803a12bc051920d00fe015c90884d10d5a13bc3808799042a1bf404e91b30fb6418485881630e6e4c0410e914b023a07b480a8d710d5a1bf4841807f0e0206240fa83170d721b5c07381bd02f607947c3863f0dda07040ac814f05720abc08f83831a0505660ac815f103e204c6408cdb06ee33ba0acc2bf055e05641f58500857f31f463a836f18d10ae60a782b90c86198caa78686857333cc1bb8cde855f09d47ac41c19ec23d9415f8ec6828311a4225401d8e020ae400e404780e6014401a804724190076166822b00e601fc028801d0282083cad082ae82830b34115807f00a200743378701252e134437e86cf039a07040a094a1262d0bce92882f180e6014405090790416051ca9d42cd859a1c0415c42cd859a08ac03f801d041e442a166c07f04560b34039801d037e0cec105910a859b08ac03f801d0cde1c0437e892f0ee6050603f92970cde1b3c0e686fd01ca365c134831d047a04ec31f837d02810ae637e840481fb029403c80fd04d1046608c824683ef006ca9541cd814e07da0b9cb6b16ce204c5b1416395fa139c2b5837e813b1b441bc821681170dfc0b1401d803a01fc045822b0136027410b8347212d027604586fd003a08ac039809d20f215bc2b484d127be1bac0e18701158210140e68f0e829f31c4633836f18f5022e35681730da201fc15c822b00a2007412c9097043a00ac882809f09a24f7c37e8701059a053c04580e4859b134403f82b90456096404f93df0dda0944380957b01c9076e28184ff0b1105ce00e81c302e5072e0a1803482e71bf43808405003a0bc44f286fd09a208ac03f91d70e020ae41a2809f061a4f7c3af86ed0dd605cc6028ac103b6072c79a838b179220545e641db973a2e6c4068b9883970b345bc881b16f505ce7b481db03962d945b08f7702e50bc603f822b0dfa007438084d1080a2b0407282f305e2096404f93df0dda1bac04581050c7e284c1448f611ed22f0cacd42f381ca134403f82f104b2027c1288f6b2cd24f7a178c07300fe014415742b980fe08ac0288073055f11a405041cd839a566a144cb8f16fe2e0c1ba8b80845b33141168cc68487406cae38c46847b1344375839c84132d345df8bbd178210c45ba41fd87c604020edcf5904ea3da20e9c04529e1073631e96a91791047626886eb03061142079c1d305750076079807f04561bf400e8701060e016c885820900e6039404d80a503b600d431f811d2b61052661e8d071a76204468240f38456007403f82fd0e02052426880e5020a029415c80f30399052603f82fd2216094404f8162803b08ac380801d0292007438081fd037e074c07241fd8456442c03f805b0136556c9a1414183fa3d8200ec07f00b608ac0398141037e029c07a833b230e0074090823d221646eca9d423d80fe08ac02d8141037e029c07a9187042e0964234816282bf05dc7cc415999ae0ddc675414182b2094412c832b00e605020acc05b043600bc0f6812902be487a0a4c073057603920a0c0f30aae05640a0814884571c0407441fd9eca3da431082f2839b016c8c3832b243a155c9128148839756746ca819b1bbd05a60b48c6b08da33641bb8cec82e72ea45af838b1725007600e93cd227905a61f38cd318d5058ea55921d20f102fe1db83b5068640e203fcef3002a01fc756400f84ea003a03fc0bf1aba072c03f81630d5a4abc32a8c6300b21c0476d8ebd048209cc5f141638dfa072c05184af241a1ab403f9499027602fc38082611d7a09042028ecb1d163c3c1ad83eb183902d63e886d481331e541b2407f9d5a005405f8d5d016a01fc05f870128d6039a03fcefb017e) (q (ReplayFast.packedGroup 6 0x47a436a891b0b220b8a14dc6811f0e0a6c9a4897512420aa69e08f0284d707841928697293a59448f44103894e19b4081409986ca1e4c04c407d802a51fc36b90fb0312118445a93a10a16094c781846100fa253a0d5c0ed16fa3c0a0adc0631d5a056c765419b88c20c0a09ac6a1096e00e4142932f222606ac433885f10c21e9c3ce90fd12ea213448d84e527820b1c0098413082209aca4f88e9121e0aa44d5895f28261a2c36f4103a3ee0ce201dcf0d1db600ec09a8015020603346d54103a8d600e415b810306aa083c7814103a8d63c0c01c82b7041e4b2c99181031d5904d609a84db00324e3209ac2b7026a033426d80190336083ca3584db00323e8a0cdc0390b6a44ac99183551cae066c17a8ecc841f187425a885f10c2245448d8395041d066e124911e826b0a9c09a418f896a18742fd413589b60b6201dcedb007651fa081c4611caa0bd429986a5050a4cbc765861710ce1ea4081403b807638240c781350029063e00a818f01da2df40cd8f0708c2253c45a807da33201f4807419b81da063c5be80151e0611849d088b50952028c8cc82952c2500ee01d819a85b300647c4419b9e1a02d626d80191e1500ee74582d9016a005401d81358952497472a403b802a066c01d82830f521a9409a403b89521ea423088b5274219542988521007607ac75740b58952483c0c482830d4a00543d480b5026b118445a86550d8625a480081351e050b665ef8eca816b12a423084cf0aa622d49d086730a4202d2008c599096e1aac168886d1116235400893d085a3018c1569364843f03cc10f428d8f2a06c20cec19d051a02bc433886521fa40040ce956d2bb20b62133c4b504cd0b361508e368347168c0d1409f8c42027a0edc29103b602b215fc41f25610ae638d80190e31076e43381db10bd0abe804920884f711dc23d8996813f027c272423783321e848c1823710ca11ecacf42698fba43843eb41cb88964f8c0e54267897238c2115c2a5098a1aac13b830f132e21b4115425d854e016492f8f42849701cc125425b9c2e3d5c8c58eac84b31a94a6940078d4a001c997424d854e3d0a0edd10712ea3f640ed40a1aa76028205dc3c7017508f632e95332511078e3508366809718e41f9804a8017078c4b1800b2a9108ae0008ff8843f4894a86401d8b1e00742c641cd881a07348c7401d89fa0072006c21f0019001e00382e4843f096c2f9928084230a9c6e8420fa70a55c47c34133829604ca105c4c3113501fe017807e841311840fbc8b52742580c323919e836701cc2b18143036658e20f6cd092022580a0f2c63926a1076e14886a1054a13145d683151ff2096c4ce928128021b8411293b700ce0f3c8e241cd90ea1e0a0e0c2a104ee0c3c89c41bd807e116ca4b4185acc620043c781b0813f248448c8975122a027a09bc4d300f21f9425a8621123204dc9e1891505361a047c385ff08a105e600c8f0c824f13040934163861e25c209bc4d300f2188426087e5124224649e18975122a1a048b3845108f604da0afc6ab05c9053e355814f27f9054635582ad02f2067a0a7c8b30dc5051e26281e90d560ab413d919082831d3408e409981320d8c05381b0823f201c400831f0e521dca08dc28f0615038605480e080ff006c03f41198956455a08ac391043d0416255815081fb19a417640f78a5e562205ac0a70891027e260844e8137131c198409387d631f44098c8080330c5c00c8ee681171cac3b9407f8a0a0072023cd1f1a3a203468d401d828e156a00cc701205e1ab403f84d1252e0064255896b220a16942d193c70da9006600c92790d5a01fc00e80470126027c02486fd01fa18fc00c808109a208cc04d825701160f54082409fa4220eac277409b80921bf40fa86ad042e4eec8f2905921320e6c1d384ef297e061438090ef012e0822049c01d008e006404980b500fe095c03984d1013e026c9ef9079022a140c07b86d1241a09a4051922081ef1bb407b411580fe4a5c376814f01ef01fc26886ad09de0394082834102320ec4a0a83b4816b134400e8093008e0064039814100fe014426886ad08d24f7c2a793ad0dd61efc1af94bf0f2d024e03f80470032024c268811f04b203da045c07f09a201cca9d825904ae1ab404f93df20f2022c2ac86ed020a028c257960d09de0dcc9064047803249e403f9297003219bc05a81cd003a1bf431f804716a2057c12b820f04b2082c689840707a20f5c36683b70cde01cc02886ad08d241e42a793c70f2e20bc5018115023656c20afc4d1008e047c1ea952707a60f4400e83f900fe02d437e80fd0cde18fc94b8019039a19548eb910b020a40bc908920d031216440af8be917de099c5ed415f82be058c0de83c71c05058e0b181bd9ca60e1c77c4163896a0f1c272891b127237ac1268e0482bf3b640acc3c71bfd047e03f801900a20286039846906fe5202023c07f003a02d400c80a104ae083c105811f02b240bc02341598f7e0d7c1d8411f80fe094412c84d101ed028603f801d016a4a5c00c866f039a01fc028807308d2442c1bf90790142153c0a19251278e1c043df87fd06be40bc24c83b081ef11a404e40b580fe006400e80b500e61b4c24184d10d5a11a41bf809d20f2153c9e387fd062102d600c807f063e0c84243846905e5006600e80190e02047c07b86ad00fe) (ReplayFast.packedGroup 6 0x18745d78e0682c70a140b14181802204fc00d80d704ce39049d989191b5201f46c44163802201cc23195bd0caa055417487c682ab01cc231919a80371ae400880d10035050e35c801a827f49e4008400d9fb20032005c29f00163f9a098c6a5233904363cc953c8023004400a405f8b5a06c201dc16302610046008810c804f0a7c1664011827e017c02c925f027e017c02c84a9030201e426980a5002200ec0aa81ab037a11840bb8207033622d4b0193850ce645fc2ab814322aa0854123879521f6009cb5686ed1f8506f6164801a8357060409f820900bd060609f84db0032017c02c816588c24e142a7922d094e01e426980a5039610ba0aad46b027d0436008810d007504fe0088eda826312dc09882f6826f3b0c1438ea4820f218486a40119aba041c26d826f002104ce150956b029e17cc911413188a63f14b014107820e357202fd12300bd0236120962b02660232086c2c9224d041e08384db02f1041e008803f08b61ae420684b726fa06f498f891b124225d445693fd0e8e1aac08384f711a9041e15080cd8d52235437186e10f02190c8e5405f8022357200dc4db0e29004675e801b019a004201bd5450d89004600d8011007600dc00a84db00323c3402f8dab0e1600fc22d84b71e1e4df448d813729d20a0409891b880bf12ac26d8019014a116c2d084d70362017c3188105056647da02fc21109b600640f6403782ca00ea00dce09027e017c008803b003614f4256803700ae483c98c81891d1606ac74584db0032018c2068e531cb21aac950403789b6006425c845b021a4b4401b401b8022017c09f84ad0a7a395400d8057241e4c640c481ab1d15006e01d801100be006c78581b708b63ffc756401b8022017c29e813f0076077400d8e8b020e03b47828e9f1711006e25685a7035a4c6400d8181242e07142ef861b257d041e25c803f08b63a2c0aa886b21ba21b447c84251162041c12441dd88b6395c72486611c8905561e38e851e0a1984755413f8022017c25680a3027e0b8c00a862d0b42407c379906702b504fe0ee801482631f547b240c3920a4c82008c131019a382426d801100323c2c01d803f08b6030c0fa84b9027e138a061c4b9007e116caa2949680233824786803b02623bec06181550022116c72a91d311ee3f641684011807e116c1078425084e142c32a955d1e162f8474580111d95055601d81551d59083e47d891d26f9030e78684b9007e116c206937d2a2e4c7c0de891b0b7643cc061956082ab018c43c4131807604c46d58155049a116c26d8019056a576c00a807923c60adc01f841d1cae3c14a27820f03e24c741aa824f043e3b32126c4db026200ec00c8dab054e576c7c484db007604c46d5815508b6006415a84d9056e576c01f841d1f0e55940e281d50d2656641aa924723f6217c7eb86551d1607c48c294cf1d3d0556aed824c8263017c01d8dab1df63c3422d803f096e09740aa81311236103447c84250b7a47aa12ec01504ba0754ae7425d896e3a2c355961082ab116c25b840d263a436442f886112364dfc2db91ec80bf00ec22d8154807700ec02f8f3c8077097402f803a8397040c0e5425d80be57aa01dc25d00750a6e1568f56807700ec02f8f4c83bb0a6c0ee405f80be3572171c4ad0146083414a862d0d6642dc96042d9aa8202f2126c4db00323e7a0bbc059095211840cd81771169017e00a805f0076093476d429b835a266425684cf0aa618b4a3d8c6524e207ea0eec4ad0146133c2a985a107c2056c0d890e907c632dc0ee83292939093602c925f1df5092672281711d55017e76d805f28fe36ac01d801509b2029426d801900f211842268249049a3e7c2d386e725f5093626d801908c24ed426c80a51df612942958d091f26169c32a924f25f6178434f8189050a43fc8954249856e3e1c23093850aae51ac0f0831f038a136403c844d09b6006477d852b1a1242f47c9816722f6163c30d8e8b0492093423b84b521b6394a126d119223d07de62d910083db12ac26980a50b420a740d886af0c5a154c85b85170c09017e02f8eda82b718b49f5405f802a51fc052803b09a63bec0f6946b049a07dc01c84a5053642f492f84611a1214ac0ad805f2c064e148bd86471f0e403c2ab924f06420c94ad681e10b1e520c30d939929710a6e25b8fa8849b134c0528de303ef497c2308d090a56122c336963a83db3bec6d5958b1e1a1ae41248d090caa10fa0adc46103d904360ad8f0c807700ec126810d00763cf2086c03b0b6a136c14d80a500f2134c16c801908c251acb0193850aae153c17195eb095222d49d081f722fe19cc2f1855d042a04348aa8a030f2a091c87d80272d5a59a2171c46109b6081c07442d989b60b642698079014a11840748059040e072a16cc4db0e2a57ac02c84a909a611840cd810311690b1e3958e6a853700ec893426ba646352a01dc03b1ab905de8bf86730219001e9e0891b10c2001a09ac6ab0c8101f67ec82ad280a493201dcedb007601f40668edb007601f400a817708c24e142a0960328d610d414d81c5026a39046d493b3031f43440c7417782ee16d436b826b1e150a363c9828c84d711849c285572c0651ac26980a504d6573a0bbd46b0b6a0b1c311861d02ee1c2c78242c7896e02942698461270a153c78584a7020610ac28591c109ca))))) (q (q (q (ReplayFast.packedGroup 6 0x76e02687071d79072e0ed92c10d6a0af2028cd5d009a081c02880dd0395081e3cd804c8403076c0d782b083ef18b42d084d50c220c4c89841a98e0e0132028c04d00a209740adc0b701520802028cedb1e16014412e804d1caa55140ad8ead052e434c77d415baa8a4f8424f86e7035207da028c24f04ba099c0288d731b0635ac0ad80a10e0635ec6a582910a2208dc6c3415b841635aa050c4650e42008424f815b0b42071a028c25d049e01447b98eb324f2073a028c26704ba093c1348e571d7e081c9bc855724f201149f08051093e1bb437386eb014206a462d931d10ce441c05b81df053e09dc13d82d507ce0f941ac8c6d1d1509a675e92791136130c781426784ba093c05495ec84bb0134129c79b1ab9093e02680dd1ab904ee344813b036109363d4835b18ed083605184ad041909262798c46848f1a941429112844f127c106420b841635fa10fc28b03d23caca3c927c84233aa477188971d71083e8ce8f0e807b35747568f0b1d7a4bb401e961b1a2d082677e8eb91b323b8a103cefb1e163af413b81110d4a219c87e919d0e063c3a100c70701bd07b678981f71cb5077675a8ee51c9a09dc90241db814e169c0d841cf84163b620e5cf0b1dce366475e41bd8e1a037a00cc6ad0032132c0af92de833b13cc5ca8b75059e2d3209bc49f026d066e0ce819a835722e416941a9814e52ca0cdc49f0996029c2d381a901ea1f84922926b04020d84a4a8527033604b491b863b1ee10676317849f0996029c14a819b8b4e029c29386f482a3392c6d0804102a1063e263846700e6523a0c0d1d51d59003649a800c80bf132402f40059d7e000626282ad2b2e0a14002800105b104d609a8eac82f313cc5914177a2fe3b42046c03d01190036262800c8177130c05d4135898a04d20b2c2df1e4901fe014807e82c71bfc00c415f894e0ce209cc4d70271026e256809a82b308543eb415584563ad20a8cedd03b63aca0a7c4971d59051e1e380528287125c6ae41378c764fea099cd551dba2e94752412391ca569a08cc2a51aaa3b84761918f1cc223949554007800e53e208bc0071ec103460038ef6816b001c314409f800e3bd204ac00708b901f60038ed480d3001c7274067800e3bba029c0071f2101360038ef28097001c6ac4043800e3a9a01dc0071bad00560038e2a8023354c9ff8d4e801f3adc003c4db001e006478680070086004401d8014802300441c7800680870044a8080079c12003c26d8179000e010c1158ebc80870054008846924f212e4007870b1e063c3c1568042800f001c206804d0b6a003c05b814309b603940258be11d16014c197806880a70044abe80148097136c0088143000e0134007804b016e03949088189002a49e472a8f030a22094a003c04d0022005493c84b9000e01f2026c0b70286136c00880e5002a49e4026800f28ba14f45f08ec71d72014c77c404d816e050c26d801101ca012c00a927900a23af472a8f031df60a945e893191d964d04745404b9d5a012c25c800f09b6006409a8f0c8097045c0a18dab009a027c033804b081a057c77d406982be3ae2033c04d013e103425c84db001e006475d8ef91d563c1c152814f04e655ac9118123044e16642cb83cf00ce52248da81ce809b0344034840d0022013463184b91d5a012c76580951d7901a6068840d001e00440268c630972136c00c8ebb1d563c1c7b281e900d2051c44f8e8b0b2202d478440d1801e00440268c63016e136c00c80071dbe3a9476c8eb31d8604dc911815102b23b842d380b5835a046204fc4db0972003c00c80071dbe3b5c03eced9278201f448c409584ea04ca025c4db02f2003a021c09f0021003e78580110096136cafa8e09001e02dc05484db01ca003c00a804b008a004493c8f03175e3c3414282c502c9006e25685a70035003e08b804b1b563c0c26d801101a257d475e8e09001e3a2477d400f8022136cafa80d11c123af400a8f03012a12b49ff8ecb001e49fc7458621035a010c787409581a2136c00895f51d5a3af489f8e0880a7003c745404b800e3b6a021c04b0e2900d6993837a803706b42ef40078036136c00c8f0b0022006c029801508c601cc83c8541016a055408b80430522001c0b1819d006a05dc0e285572a4e028201ac0a500e6118c83c80531eca155c05082bb01e6071474585992636260c0758e53006a0c0404a40078086045c0aa8163000e4824430891b0551001e0038eaa82ef063c9e040438086045c0aa81770022010c8af8eb882ef001c75d41558022540405a4117802249e400a40fb91363ae205ac0110086005405a807308c6006c83c95f1014605dc45a93a1040e06ca05ac01b0022134488a868f08c6136c021801900a6045c25480e48087006c05a804301f60042021c1430022136c00d801902c6010c12b801508c601cc83c963902aa195433982850e0a15a42da80a91e1e4bb431191811942537c1348b868087058c0a1801b1d5a010c14b82e702cb1c1478741638712004200dc01122be006a09fc867109a3d7c0cf8eac8037006c00a40d181ae004200dcefb0022014c00d816501a2136c072813f031243ea09fc01b0022591c09f850b04a63c0a068cf0d02860044068813f04ce006c8eb8e09026a3ab200dc01b1e15050e00880d71b55006e0a18efb1e1a006c09f818102c6) (ReplayFast.packedGroup 6 0xe0432a850b0a4214c40f5807f00423ad47748e4d1dda08dc77140218042474475f40219d1608242cc802104ee02bc43390fd234e07b2010ce471eb24c8c3d08d2a803300240548018801306a4001802b016e00242da804d093a11ac38181630042037c05193a1116a0a54290865522fe00f2010c04d0056000c0b181a925be49e406c86551b4636746d684bf001500660d495ec801306a4001802b016e002424e805d0032037c01080a328c20a546ad86830421006606c915f1b4d002605b81a9006e039a001c04b015200ac026805d000602dc0d4805129bd000e02580a900560134381805d016e06a402880031ca63aec7848ef9008209dc055886721fa069496f8655234e058c7824003809600ac026805d0012006404480b70032077c015804d00ba012c05481a900a206ec1e389d31d160024060800303b9006602580b7015206a406f80090056013402581a90e06017496f838100321954285859301d63c4cb2c8e5681d703ac72d8e4704ee14da075c59309864cd430f889b1eb1002626180b70056013402580a90352014402e8e511d72010413b80b110be002474580df0352012c05b802b0152014400c80fb1df903061c0853125be017423584cb04964f7c1bf81b31309022674584c3078e00248d5885f04d5012e0158089031243ec06080890056013438180b71b52012c03f408981820224781802b009a017407580d91d161c0c07a8d6302e2396a07ac02b009a01740758e8b08d6518406c80f5078e040c49b93a10a162f9c089816302e2395a089c1631abd040e7ec8fd7235a4dd46a440f59df239440b88d5a81d700ac026846b274214c429088b528c2028c381849d09963bec0758ebb1e12454408181b11e0a16442d887a102ee2fdc1458eaa81d70134015846b0e0651849d085211df622d426580d901d6358c7ac8063020630e478940eb80560134075846b2742148445a84cb02063c2a075c02b08d6518477d88b50caa59ac49e90fd1d7a09e48d3408980560134381805d1b5236346d880891d1603b4872888d1fae21c449b93751a8a0e048af850b1b4e2f9c0b18dac811300ac0268703018236a405b804b8096037c6d38db125be0e0400c86550a1636b449f853680ff017404b8051a2be037a025c4cb0ced00de015915f00cd00ae015804b015202dc06f8707009602dcad9802b806e00ac0b18edc806f00dc025802b24f201f406e81cf1d6500ae0158050806b03d4053804f006901460b18f0a805700dc028804b00fe00ac04480eb190a217c93c8efb1d1656dc78140eb85223214433884d00e60cec0f3927c811301fc75e402b816e02a4072824b0a9e442c268846927be0fcc0b0804f24f214bc90d86370e064e5437686eb03be059c82c897306a6101414295fd025e3eb40159367031203ac2c883e510be0d647eb81751d1501fe35c803708d20dfc1f9807300a2442c93c804b04ae1024aa281f301ba02dc0ef8147050a2f7201bc0371eda012c01b81631ee601fc6cc87071e79000e0c9806b0226000c044407f80fa00de773804d006e056c0254037809a012c028803700a2012c0b187070e0602dc03f8db71eaa3d640228f4d03971e84123407f8c6611c4297921b247e05aca6e903b0e9a43a44c340378e0601fc0b187070e0605840228f0b1d7a0a449d28efb10ce217c87e8fd9250e3c0c78792ed078e53dc01b950d1d9501fe2388161009e14bc31b94dd1fba416403f812e834b02dc05480de806b069ca868034833702dcad9419581ba0132070c85f263a4d9c13b80e082cf1f0407b40d78312142c8de404b80963b6a02ac52f02d5012e0b1804b018236ac05080551d7a3c2cb0d803f2a8a087c75640558146035c251805100aa435c26a8bfd02761c0c0b38f671d7e3e7c74581951e25059e3ee8ebd1df63a2c13c824d1d95035e15580a18142013202ac055034a2cca060cdab01b60132025c163009636ac028853d009a036c7818f0b049e3bea029c40d2311012e0b1825301ae02dc01d804b01ce027c0b38147081a003c0298e8b0986166c3528279053e3fdc8c8886d0181059e04f80510406142c0b0840d001e014c03384c30b26059c08b87a91f39059ea86823d0085035e028853d016e0144026819b01ae1c0c06f80b703be18dc2978471009e05849ca905926e204bc2028145216636b46ce8e8b1b5236c46cf81c90f462fca06bc1670099012e06b804a80a3058c028416781ba3512050c0d91ab9014676d80511e1501ee22b8f8880a33954050805103b601ea050c05100f602a405b906280f7072c026863300a2020405b80a10416119401084a303ae4cf2010c4650e4201ec01091990d1e154c31982950dd61b9c309947b0aea43a439a81670b0e1d442c6420b89aa097477340a1814218cc26a8ee71df636ac24f820d0146036c10582950d663af485b8e9b2a2a5412050c0a11df5097622b91d311ee240c9958541097e018c20686a5266d072e0e58e54846f0a4411b41cb9e06072c12e86bb1df5097602681cb00a236ac77d80db049f018c61c8ebc83b702040ad41cb809a01440ed824f1e06130c24f84cb00c618dc0e58e8b0b36465a127c2c9010202dc06f420b83963a2a103c457097e00fc03192c10036142c3cc842511fe23dc48090fd1fb2240c42e80bd110a4cac9a282a30596150c36082e10d89)) (q (ReplayFast.packedGroup 6 0x13400080430d7203640998001009a01fca308eb2809f036402740af80fe013400094610079028e021865d081a4b1c28586bf1f7e4a22044ce8b02a6223a006c0432ac200344b1407d903a347a038c0572631018e24a86af0d621b24ac9404380a20ab4355808903d201fc02681f50c6e13140218f0b0002128c03880a300c6036c05e886d115a067c1388f3506b214f40db87d500f9028e06d8d5080e30144038808880f701ec7b940919b9a115c6e84089809a3ab400080a30946036c02b8f0b01b2058c03f86370122022204ec2b30ae9024639887290e5e0242044c089216e02740d185d8813b036c03f805701b2058c31b93ff0a7a022485b87cf013a279455590ba813b036c03f805701b2058c9088089216e173c3e78735013a03e42a8409d8e1202743668140813b01fc06c86370a7a015c06d8163011242dc85d90b90d9a085a048c4e90445022607e81ef0cd2575c348831b043101fe0058efa803342dc00c407d8bbe02fca5f40598c0a183c029c5ab0f1a06c2005c04d0002128c02884c500a601a403f8089001601fc034805300a2010c6ae8ebd1db604240e686810b264664781400b808601f40058d5d1dce115c76d400b8002016402684a300fe10bc32a806900a60144262800a80fb01fc034805300a21314021804d0002128c03e808980b210bc32a800b80163af203fc06900a60144021804d08a611ac03ecedb009a0004251807d1aba3af40e6918f0b3221b474590f32c1a558c765407d9d7a44ec756405380a601ce75e8069809a036c000405380d201cc028804d231e21d478589771db6014c78184f100f9014e26286ab00a501f6039804d1e1625dc76d803f081a01448c7886f120e21cc4ba886d11f207d415284c500fa3b9c01584572656109427a850f019901f67e2919880e73ab4028807180d2463c048886c80d71f9430f84f3189501a60218d5c80cf13140999295039a353a030cf591d622e946b1404f82323aca021c00101b20132020c555027a1be201ad263231d00060008daa8057115c213402980c60a949f2400588ca4662000c0050001009e1488c591f5a06243cc8007815e3f3c99c4005800600a40688135000e009c12b8029000a442c034400780fe01ac0158035098a00a400280691d160584156950d022e001c14091cf017900ae0138257005200ac88580410b320e3494892c8808300a40338035805200ac01a91790082579c08b40418052457c03e40358052457c021807c805700a4002806880530374013c027013a02c4002802901ea192c72e4029804e01040584027815202dc072802902c2027406f80b1083a00ac054804f00c2022401a8b87263a217c7ec80271fbe3d0c0c08f8a804f02dc013829a80c300a4058841d005601840358f8b016200a404e80a900c201ac13e813f26cd0186014809d017602c2027c0b1083a00ac06f809d005201c42388161009e40c48198145004a018403980bb883a00ac05b8d8126ce219c42f884d1fb2096c7fc80271fbe3e2a039c0730182148c29a80d7025206240d3931d10be3f6405d80eb083a00ac7568ebd23aa3e9206bc2fb01d61c2427987730039030609782fb060a035a039c72b2c12195403982fb0182142c06bc70909e657ca060c0450852240443481111d7901ce09480d7025d01c623882650d3601c4818402980e602749f0925b06764de4885822f098e02c420e802b0182037c384927909420584027825f24063ee4a4e8353068a4144395872f01ee0224b2880e1036200a4097855d153e3a2c78095b71e1103de25084710daa13cca6e87da813b037c058841d005602a405b80f700e611a493c80fb02c2442c88d9221058209440c7870927c20304263869703be19e4b05809d0e5e10141b4880107c903ee058841d0056001474095f91ccd03de75e80b11b6e3b9a075c4a109920a7439a40df81d60a1475f80df01eb57e405840eb81be263c05840e784ee3b0206fc0b1083a00ac7864041883a00ac02040b1815202dc0728005015602c402e822b0079022631b80888183442ca4693e08157391c02e8eb28003014400080ab1e1502c60028e548157066c05480b7037902263ea80f680a3000c78640419d020016001800500823c32002c04d000a01447868edb12ee042c0a18eac80a33c3402695f90e1a3af2002c0031e1a001405b8ee700a23b6c465808880a301340288efb000a58cc0a74051800a4f549914005800a000c6b080510002357a028c0051aae013438680031ac202a405b8d5101be26746aa886d00a221849918d5a800b013400292df00563c34026800525be0654044cebd1dce037c76d404180023c2a00cc49f0bb1001603f8003032a0224055865500060224060804d000a010406f8eb90c6e0064184931c8083013402080ff01523b5c7598637133a09dc4368861016232740cb958f1d85030690593231dbe476c7594005811203fc05480c102a2001406fc27707b9030600180ab9d8236dc76f4089a2be000c77d81992646217c7ec927523a23b0203fc0031dd6013406e81548087192c021404b881a1e0a01ec0031ee900de24f84c90b42495c08681b08043000c6c2401998b6065c16d401385aa50948a9400984ee00e4260859323e24ec40098fe0800700ac05b8003035200240548019093a11ac02e870300a24cf406f917502c6) (q (ReplayFast.packedGroup 6 0x342c4078d0c80a301cc00180d325be11ac02e84f3178a14ac2908ed1040a1074266843304c21c4c40580db1682300c6048c0b038606ec05d8095270a019c06e8c0f01be3ab40288f8880cf01cc00184f3256611ac76892df04c2302402e80b5107a276441488312952304c6088067179d02d6039800308d64e1476892df04c2037c7c240959816300c2b185611612303c7498991132624244a68095086a156c2f280b4817701cc93980ba81bf10d42358c030b1a301cb1e84390d36303206ec83d0ac22764414883129522f6206dc46b1da24b7c6ae80d980e608e206bc0731eb2090475840d596822d7c0428b0681a711ac5e2852b00ba0814a6f40d180e60ed4a4983b6819b0294146817d10961cd2061c46b17262e5c5e2852b0a163b44102805d25be01cc6ae8ead04c22d1cb0d80852cae07fc19689791ccd03060398eb304ee368205fccad195e2064651407380e6013205dc00306460c9c0e88cb080e703540014071864242d2030c67104c1013e2198b4080772c9c5928811163500c66d78d9d0256366a00ccf0b050a24fa006c0a5000616b40ea84d7093e18bc9fb8227256625bc11086b329ea013c0394005800617942da800d01aa0012006c0190017000c052849f00221abc26b829d0b4201c2002c003014a127c008869f0c5e135c2d080310016034c6ae803f006a00ec05d850b247e0f7c3cc818903721f340068541000a36749968ebe800b000c0698d5d277e00146d68ee900c23c42002c3df031248fc3cc8f0d000a36aa01dc52f007502ee00193bf1d1602fc0ae80c11b5a55e405d8ee88183000c9df8dab007e3a2c86a88632696458422b8eeb1c9a3a1c076807f010a043a05fcd9d1d7e3ad47238c5b050a02ee22b81d28077000c24f80110d3e48fc0b583df0f32367c7b38189008a4cb2005c0a50006127c74584d700620db41ad813b0076009c00580ff02a600d40dc8b5a804f000c0698d5c8017000c01d85a10016115c06780bb017a368c7758eb5004e393205ed3bf000502ee00193bf1dd100ee14188e51d7d002e1ad80bb0f32002c0c8803a8177127c31785a12b2200ee01a8daa801702940018081093e004426b841d1caa2d6c63b82150d6e1924328800b18e607c402d81f9043a086403b90b107ed00c60018efb1e06006418c80a500060954aa1803a8033013405280a91d16095400c80bb0222219c42f884d11ce3f5c78596911d960d6c0b7811b006102ee05d80028033000c0578d5d003202ee06a8ebc815f034c0014019814a09dc12a841d017202ec32a80a5000613642d0862f044e1acc24f801f00aa147c0578019216e0eb43e987cd02821f0410b81f70a9a42e4a71860e81770294088886721fa09dc2478f0b0a1600da05cc08105921024130961b03e2302a05bc213231a17f2052c0a5000501a6350806881631ca4a7740af83b21be2053c4f1014a4ed4b019385261e1b9c7c3860904d9028e4068b2481430a341b5409d89e213cc68f405f814e017a04dc0a5099a06c2038c0710f92006631b801880ff09dc150807e8133029402f82350531022612280ef0acd01fe18781aa80e70f7c27e81fa80e3041424f84c90b4206c404e818c80d30a44ad4911280cf203c20193550169018625e8457061e030a02cc03f08ae536c2218f79084a109c112940280af202c15c4051a62219744c88909012900ce019881d102e315a027c1af0131012e6fb81108003135c26480008087135c14e403d809a00d60678002806730c44078c2e80531d5c0ac40218e664cca00dc72d2a8d005627884f31a35004e202833502d10046052818680170ca4193832324e604e2000c0010029001e0ea8df0800b0a4400340039c1200060058efb0002000c02694611db5000e0398051054a010c35084c5002216843168003009a1324002828f0142463c084802927e200d4436887310de1f8c879910712ea241c30786c10a82004c99589ab12ba4eda002c0110086013406c807300a21a84262862d095a0014756828b174a44ec92c80a308a6258c0d681b71fb2321c4ce8d6c800b0044021804d099201cc02886a10b4218b49ff801b231e0424014886f0d021f8c48380050c1e15049958f5e80374ffc06c8d6e8023000c781400d80b206c2001c001000614f403f40038002013403f94611db601cc03f804d0002004404d80030c76006c3cc813701b6036402180510042081c006807100650086026807f000618ec00080112582142c02181e300361e6409b800d051e4c6402b8f1c8023000402680d91d1601a40088d5109863954000804d00fe166c00881c928c2010c35c80210d423554033840d27fe02246a940218042004672a859b03920004026807f28c201a402186b928be05b443a805100223acc76193ff0265004602580428007013400080db1d7a010c00186a1007a01fc02680010d720a9402787e522ce00a44b890f324b2048c06c8010809f010c00186a1007a103403f804d00023954261804f1ed201841e3808880c3010c026807f0c6e00f400080d90136358c1038eec809f010c9ff80d900c1000e027803d0086000c760913f1d5d013e03f80010006015c760804f26320f1a027c04300063c5403f800127fe3b3c1f580b8807b01a401e807f009a000402186b928c202bc75293ff009d00f603f804d00025184034803d03ea) (ReplayFast.packedGroup 6 0x36aa00fd06f19c500464078cf6801b0104006804510160332006c091011200f40098edb012618dc24f8063008213c40068dab002201947818f0b1dce3a2c35280e48023010400c800d1b564d9c43390fd0126007c0088f02803f010400c936710be3c2c77382591d15004624f80410022015400f86b31cfe42dc01b400d8126010400c8637093e011440580e1001a035406f8063038a16446d58e5513063a2a049c06b00823c2c020801909e2004c07480eb015a3d74022880b210618dc63d849f018601043d18c7f01a203d43ec8fe90e9a01b40498585019e040c0c140eb812200fc0228dab1d961e8c12340e9808a023e1f58eca808b0114009804c808b3b6c01e8f0f0082023c38180411e160104047809100d636ac088886712ea00147818f0d008a130422b8ee71f8a0432056c0ad0122586c05180410812302c16b88b91ee6041cb4a40e18082043437380cc80d3091c76e4045808a01a2020c0410c6e18e405a40d389e2029205bc09f009901060268041013f004c76d4041809a01040b1809f0e1201ac20685911e1e3c340938f02808312ac020809b0099027e25580110c5a0102048c0270099022601e80a480db01dc03693011efa0d14040406981523c0c032c005004d011624f811110be18dc022840d00d2130492a400d821a036c069930e801701dc0408f7c800b18cc6d5800500b203ac2a0806b0222217c481886721fa09dc05e800b1e163b9ca6d93211e1a11e400680e9041e3bea005c05900e2001c00593a680b3115c05e8ee6800b01ac13b80051d16044443188fb10b6217c01f84f11df6166402c80bd1dce3c2c0328457005617f48ca95450e064e9c32a814b0a16591405b40659dce3c349698f0a80b303847738457274e03fc035827726963a2c088886311f6216c42f89031fae179435c8b871df63b9c2cc80650bfa3de404480588013115c0488f7f1f1600247c240198032027c13c800e803300d400c411786a245046bb92a28227039c77340ab845e0d4c040c0810155028e04080a280db01b46ae40599fe20162031c0c304010106242806280030004020405580aa0132087c03d1b5501e603c93e281e3000430a40538002014a072c18b29a658c2056c0ad0026003a005c0e50015037e0da851f03ca034c06640c98192207440f8bc8819303242798bbe8193206c2798bbc814b0204064407381be184a019c03301e100660398018813302940fe40038132000a053c0a70005043622380028137026c00140118022000a02bc07300ad010e05280430005001e003800280a702940294037814a00da085c0a502b104260528184803b029400e4105aa4e000a081c2eb000504060528100803f007c00140fb80e6344a07cc0a5052503de05281a081eb029413f40f3814a15d2077c0a5045103b615d800281d74acc00140e9ac5a000a073d60300050396052825481c34ae400140dfa48e000a06ed3850005023e0018073011d036e7c3800281af528c00140d5814a4412069d3b5000503460528214819f02940e340cd80e61c4a064c07301d1031e7e18002818b0324001407780ee000a03ac0750005030e26c8002816b01cc15c40af80e61c5a056c0731e79003e039800e815701cc131406d80da000a051c07304c102860ea8002812b03140014087818e000a03cc4d3000501c6266800280c301e4001405d90ce021c43140138006033c0578d5d1b5601cc02e80390026195403080711d423afc14b80ad10ce43f45fc406180c201c602e8f0b04ee447c43390fd002619547f3406180e658cc02e80130caa10740558ebf1d720664880405d810202a44bb80d900d609dc0398003002619b4333806100ba127426686c70136057c79c81bb012e2d02035c0731d79017e0048eea807700ec02f8b2d103a2c7a02fc80f102e2c72028cb27014605e2014c0a50051013e62b8c510dba305a018cc09182220646074013814a000c96f849d099a11ac02e82051da210bc5e280170a62148429580310e0601440ac805f03d654640dd8097014a01cc1308d5d0866028402780d501a20cdc78d801280bf13cc0528073000611ac76892df0062127402e8205178a10bc00b85310a4214ac38180510866098426681591fa235748a8809b00be06ec04b85b316c603545b48b410f1e15ec5ea80d680bf000c052807322a2098407994c3276a194c81f80c9019a05ec0688d691582004c19b8b4080a3058c018c0a500061274235842f002e2f1426680510e12470404d80312ab20612018c00300e612742358bc500a2470404d84cd0e121484298842f002e3f4402f8031129e16ac39a81652c120324038869a806301cc24e805108d61c245e292df00ba13cc8e0805f012a14c45a883e71da2098429582051aba01cc01880d91e0602d403594df02e502d60398f5903823c5204ac073080a0eac36a405f800612742358bc500a24b7c02e84f32382026c76887090a56081404a81bb00be3c3c03981bb02f609846ae807300620364781940700d701cc118806b01cd025600180a5093a11ac5e2805100ba13cc8e0809b099a1c2429585210a6210bc00b8fd11da2081404a94df018622bc2b089d90bc61dcc1918321063e1a6cb0491bf298603ac146821503c20a241d99682812b01443848f0e80cf052403388191026207c687406780ce205c40e8d4280cf)))) (q (q (ReplayFast.packedGroup 6 0x13401380010006202c038800b001e085c0a0808106a213b401484f30b1d003e02680030002006c0098d228007000400183a90016003c0249301002e0132007c6cd0001000e02680010d9a00340058163001200043e8803d101604742798003042e4eec1d694df117d000e0058163001200043e8880b023a003c27980270f7e000c13280fd002a582c017805b01de045c0404015a986007a001c00d001e128400584f109e600043e8880b023a01b40b18009004e004c038807901ce0374b058fb9045e140c010801f010202ec00183510889003e25080010d92026a004c4a1004e01c4000880b214e408400780091efa032c07c400b8016013401a95d2801701340058015003b00340618001101613b40b1810a802b013400087d10026024405c806a80170244026806b01b2002c00a801d0046304c01287e51e19009601a8dab00fe3c1a011c035006d005e0388016803f003401a81bb012e22fa00ec089006a001404f40179016005a00dc00d0002202c163401791b608cc0624015801a000440590a70f0a408406b832500c2009400a872b0fae1a6c3669608802b202c00090a701121e1402c87d109421cd436480f28023012cac1400b81460242000c00100160d2c405908500120242005c04d00263b6c0088027006a36ac005806b04ee447c43390fd000208ec00282131dca017c0b181311dd100460068027001601ac01a8013000208ec6d582771dc6084c76b400b89da009c0388001101601840058015001e040c0538100801f042406b8062801702ac0864009864a0c7c04040018122003c00480010112002c0088c53103e13cc624401190362074124400b801230b4617881909e630aa000c089001e00240088015101601c427884ed0016014c0358017013600b406780010c0a0c7c06b854d003600742c790a9003e1b1c058401f8ec20c1cb0d401d8eb61d7c915961a803747dc0664017801a002400780150022202c276800b00a63c5c03584f1006a01c42d6860b0c0e03142c68585002e009403a80770036018c18f90a9024a048400e926d0766365a00ec009033a03245cd88191731006e006806b00261ffc0b1832b244a586c1a3961f0435002e00684ed09e2004c038880b020204248248099064e0c7c08187fd02c6033c0828023002e0094035961b003a002c854801b0b664e4c090817e802b019c008c4f30111003e0358011009a00d4007809101a613cc00f880b01f60b74004801509da13cc038800910160f5cb3d80531e2e018c063916b0032586c0184011809a13b4279801f00e2003c048880b0086058c0358011001203c402285a92c364f1c43d401f809a00d40488009101600cc8d7801f00d500ce0b180330077003477d4033821e024478580390395007e27980d3002b011400a803b010a007c0198b2d10322caa019c80f10262ca200fc80b01f60d340378233003e203c4098ccd059632aa00fc0910482202c841836d003e33a48378d42803f206466782cb017d00560488241006a034c279880b21060db407d8047010a01441a6806f046608b41658033002a007c69e40339a7641bc6704015901a327a008c3d700c5003e048880b001e13cc05a400f9016236c1a68343001200440078085002a0f54043880b00ae13c4019803b8076203c40c8d26807734944098d28802b202c46d8343069a003c04280151a3a00f406940159016236c1a1834d001e021401d8015011100ee40588db06860d340078085101a00ec04e80888077202c1ea8087006702cc016c80b01ee13b4026400f812a003c5928b11162e0454585400f87aa021c04a880b005a2ca458a8813165a02cc58780f7059613b4007402d90322c4c58c8115161900460048045002200b401e880b07aa002402280b3010e0294275809b00c61ab400c8030805b002461a814d18650046006880b07aa02cc46d834d01f6420c2298089002600440509049100a572c1a4858e8023114c0f0860d0b19002602680090022009c00980711016058c37884ed0dd2006404d905900d600b40198065245602e2019c07110160c7c02c8100805b040c05980c4802300340168009004e202c279816309e200cc00880190106021401d856f0af6037402092ed00f500b664d8009069e202c0b18019004e015446d806b01da004c5a890590e9e48ac27984f12c3630240398c10801313b4279807d064a01c4405800902ca0f5c1ea80db018a009c035801310162d4482c869b196a1d3c915961b09e200b40398c3f189a013c61b841f1ee900b66228c4b1876310c6198c15083e00b2039c00d10162d443a78cb5101e0bbc6209553189d0026004807c80b3003401a8027002636ac0ab800525de01a2004c02709e2202c04580e700d60c7c03290590012047c06b922b2c36016461b8c29103a30ca02cc02700d600d402c4009801a009c278880b0116039c035831f064a00d400980330022021401d856f00e6002476d408b863e0c94045869680fb01ac013880b00aa01c403184f3006600d42788011010a00ec2b780dd00b300340098edb00b2002203dc027006a36ac0098069057e01ea032c74f0ee500460328cf9002233ea032c0651a3a205c6944065902201f2031c10100a6200a02ac34f210901160718242808301040228d2f102234b2022c817103a34d2020cd0119fe203c67e403784ee) (ReplayFast.packedGroup 3 0x164c30f82c3228a09dc80285c71d8639240c4800b025a3a8c0a5824100ba107c0464009821e009c03580130152447c08880c0800f043c026802700d6001c15793f8800f3ab40068003101600043ee8163001a000c0268071021e02a400481c3037e18cc0034009801a000c026810f0152202c00080710fba128406890612366002c3ed874d210613cc00488be801700340c48d971582016c8b640038002002c3ac8003003a0132001c00d00060004405800b0eb21f5c3c387890006202c05784ed0135002e02684f1009a009c01a8dab00060064005800f042e08ec00087990026055c0348213002a08bc0894015801a)) (q (ReplayFast.packedGroup 2 0x1c01e8009007636ac86a80b71e06217c20694fd00063c32003cf0b000e0002002c0050099002605e804c800f1c2402640038e060132000cf0f00060004047806a8003001c781800d009a00ec00488652002218c42d8867113a043c01380011016000c3ee806b00e2128406891b320c200e400980a90f32) (q (ReplayFast.packedGroup 1 0xfc03580070076435442f886311f60004008802b232a08fc2868f0308ae240c003803b097651a41708440800300047734003807a0012000c06b0002) (ReplayFast.packedGroup 0 0x24405b8003021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33722 : (runProg 6 (evenMask 217) (s33722,get4 s33722 0) p33722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h72 h80 h85 h86 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3258 u123 123),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,(R Z4196 u86 86),Z901,Z901⟩,⟨(R Z1653 u80 80),(R Z5315 u86 86),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2412,(R (R Z7073 u16 16) u80 80),Z2412,Z2412⟩⟩,⟨⟨Z141,Z3434,Z141,Z141⟩,⟨(R u21 Z1103 21),Z4460,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1890 101),(R Z5463 u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2594,(R (R Z7288 u52 52) u116 116),Z2594,Z2594⟩⟩,⟨⟨Z462,Z3641,Z462,Z462⟩,⟨Z1350,Z4726,Z1350,Z1350⟩,⟨(R u121 Z2100 121),Z5724,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2889 120),(R (R Z7478 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z666,Z3839,Z666,Z666⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨(R u108 Z2268 108),Z6877,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3117 57),Z7784,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3291,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z4250,Z936,Z936⟩,⟨Z1728,Z5354,Z1728,Z1728⟩,⟨Z2443,(R (R Z7133 u52 52) u116 116),Z2443,Z2443⟩⟩,⟨⟨Z191,Z3508,Z191,Z191⟩,⟨(R u21 Z1152 21),Z4528,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1934 101),(R Z5492 u86 86),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 Z2703 37),(R (R Z7399 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z498,Z3694,Z498,Z498⟩,⟨(R u91 Z1380 91),Z5020,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z5777,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2917 57),Z7519,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z695 u16 16),Z3876,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1532,Z5149,Z1532,Z1532⟩,⟨(R u101 Z2304 101),(R (R Z6936 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3172,(R (R Z7839 u52 52) u116 116),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z3310 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1001,(R Z4316 u86 86),Z1001,Z1001⟩,⟨Z1788,Z5389,Z1788,Z1788⟩,⟨Z2488,Z7182,Z2488,Z2488⟩⟩,⟨⟨(R Z326 u5 5),Z3563,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1197 u85 85),Z4587,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),Z5566,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7432 u16 16) u80 80),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3752,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),(R Z5073 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2170,Z5861,Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7654,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z722,Z4084,Z722,Z722⟩,⟨(R u27 Z1559 27),Z5177,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2342,Z6976,Z2342,Z2342⟩,Z3194⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨(R Z1038 u116 116),Z4384,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1846 108),(R Z5429 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2562 u52 52),Z7205,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3596,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u120 Z1236 120),Z4656,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5636,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2829 u56 56),(R (R Z7452 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z606 108),Z3792,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,(R Z5093 u86 86),Z1483,Z1483⟩,⟨(R u108 Z2252 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2998,(R (R Z7708 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z773 u80 80),Z4136,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5219 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2380,(R (R Z7027 u52 52) u116 116),Z2380,Z2380⟩,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3263 u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z4208,Z911,Z911⟩,⟨(R Z1658 u80 80),(R Z5320 u86 86),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2421,(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),Z2421,Z2421⟩⟩,⟨⟨(R Z163 u8 8),Z3441,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1107,Z4476,Z1107,Z1107⟩,⟨(R u101 Z1894 101),(R Z5472 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7301 u16 16) u80 80),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨Z475,Z3656,Z475,Z475⟩,⟨(R Z1354 u89 89),(R Z4937 u86 86),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2112,Z5737,Z2112,Z2112⟩,⟨(R u120 Z2899 120),(R (R Z7482 u16 16) u80 80),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z671,Z3858,Z671,Z671⟩,⟨Z1514,Z5131,Z1514,Z1514⟩,⟨(R u108 Z2272 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3137 121),(R (R Z7791 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z3295 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),Z4264,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),Z5363,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7146,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z247,Z3515,Z247,Z247⟩,⟨(R u21 Z1161 21),Z4544,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1938 101),(R Z5498 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 Z2714 37),(R (R Z7405 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z506,Z3715,Z506,Z506⟩,⟨(R u91 Z1390 91),Z5054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2152,Z5788,Z2152,Z2152⟩,⟨(R u121 Z2931 121),Z7540,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z704,Z3882,Z704,Z704⟩,⟨Z1539,Z5155,Z1539,Z1539⟩,⟨(R u101 Z2313 101),(R (R Z6941 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,Z7846,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1012 u52 52),(R Z4332 u86 86),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1812,Z5401,Z1812,Z1812⟩,⟨(R u121 Z2519 121),(R (R Z7191 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z352,Z3569,Z352,Z352⟩,⟨Z1201,Z4600,Z1201,Z1201⟩,⟨(R u101 Z1986 101),Z5575,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2781 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨(R u91 Z1424 91),Z5078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6749 u16 16) u80 80),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2955 57),(R (R Z7663 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,⟨(R u27 Z1566 27),Z5190,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2351 u38 38),(R (R Z6988 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3380,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4400,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1853 108),(R Z5440 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2574,Z7239,Z2574,Z2574⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3613,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z4668,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u120 (R u72 Z2047 72) 120),Z5652,(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,⟨(R u120 Z2834 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z618,Z3814,Z618,Z618⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5100 u86 86),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u108 Z2256 108),Z6819,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7729 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1617,Z5228,Z1617,Z1617⟩,⟨Z2388,Z7037,Z2388,Z2388⟩,(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3268,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z4224,Z925,Z925⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5325 u86 86),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2430,Z7089,Z2430,Z2430⟩⟩,⟨⟨(R u72 Z172 72),Z3456,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1111,Z4492,Z1111,Z1111⟩,⟨(R u101 Z1898 101),(R Z5478 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2636,Z7312,Z2636,Z2636⟩⟩,⟨⟨Z484,Z3665,Z484,Z484⟩,⟨(R Z1358 u89 89),Z4972,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2135,Z5754,Z2135,Z2135⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z7486 u16 16) u80 80),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z679,Z3862,Z679,Z679⟩,⟨Z1518,Z5137,Z1518,Z1518⟩,⟨Z2276,Z6911,Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R (R Z7808 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3301 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z4280,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1762,Z5372,Z1762,Z1762⟩,⟨Z2464,Z7165,Z2464,Z2464⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3524,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1168,Z4552,Z1168,Z1168⟩,⟨Z1958,Z5522,Z1958,Z1958⟩,⟨(R u101 Z2734 101),(R (R Z7410 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z510,Z3722,Z510,Z510⟩,⟨(R u27 Z1396 27),Z5059,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2157 108),Z5805,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2940 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z714,Z4052,Z714,Z714⟩,⟨(R Z1548 u86 86),Z5162,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u101 Z2322 101),(R (R Z6945 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R Z4348 u86 86),Z1018,Z1018⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨(R u121 Z2532 121),(R (R Z7196 u16 16) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z385 72),Z3575,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1212,Z4620,Z1212,Z1212⟩,⟨(R u101 Z1996 101),Z5587,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2793 120),(R (R Z7443 u16 16) u80 80),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3775,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z5085,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2200 108),(R (R Z6781 u16 16) u80 80),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2975 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,⟨(R u91 Z1580 91),Z5196,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2367,(R (R Z7005 u52 52) u116 116),Z2367,Z2367⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3386,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4420,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1862 108),(R Z5447 u86 86),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2586,(R (R Z7261 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨(R Z429 u25 25),Z3618,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1324,Z4684,Z1324,Z1324⟩,⟨(R u120 (R u72 Z2056 72) 120),Z5671,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 Z2841 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3820,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,Z5106,Z1502,Z1502⟩,⟨(R u108 Z2260 108),Z6837,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3097 108),Z7756,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z872 65),Z4160,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1629 u16 16),Z5255,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2395,Z7047,Z2395,Z2395⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3276,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u86 86),Z4236,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5341,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2434,Z7122,Z2434,Z2434⟩⟩,⟨⟨Z182,Z3489,Z182,Z182⟩,⟨Z1115,Z4516,Z1115,Z1115⟩,⟨(R u101 Z1903 101),(R Z5485 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7371,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z491,Z3689,Z491,Z491⟩,⟨(R u27 Z1372 27),Z4988,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2140 u44 44),Z5767,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 (R Z2910 u116 116) 120),Z7506,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨Z689,Z3868,Z689,Z689⟩,⟨Z1524,Z5145,Z1524,Z1524⟩,⟨(R u37 Z2285 37),Z6926,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3158,(R (R Z7814 u52 52) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z4296,Z985,Z985⟩,⟨Z1773,Z5381,Z1773,Z1773⟩,⟨(R u108 Z2473 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3546,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1193,Z4568,Z1193,Z1193⟩,⟨(R u37 Z1962 37),Z5549,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2753,(R (R Z7428 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3743,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),Z5066,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2161,Z5841,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7641,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4068,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1552 u86 86),Z5171,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2332,Z6950,Z2332,Z2332⟩,Z3187⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R Z4368 u86 86),Z1029,Z1029⟩,⟨Z1825,(R Z5421 u86 86),Z1825,Z1825⟩,⟨Z2548,(R (R Z7200 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨(R u72 Z392 72),Z3589,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1232,Z4640,Z1232,Z1232⟩,⟨(R u101 Z2000 101),Z5606,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2817,(R (R Z7448 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z593,Z3784,Z593,Z593⟩,⟨Z1447,(R Z5089 u86 86),Z1447,Z1447⟩,⟨Z2211,(R (R Z6785 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u121 Z2979 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z768,(R Z4130 u86 86),Z768,Z768⟩,⟨(R u91 Z1590 91),(R Z5214 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2376,Z7022,Z2376,Z2376⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1099 21),Z4436,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1880 37),(R Z5453 u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2590 u116 116),(R (R Z7279 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3633,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z4704,Z1344,Z1344⟩,⟨(R u57 Z2076 57),Z5715,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2852,(R (R Z7474 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z647,Z3830,Z647,Z647⟩,⟨Z1506,Z5112,Z1506,Z1506⟩,⟨(R u108 Z2264 108),Z6869,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3110 57),Z7771,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z892,Z4180,Z892,Z892⟩,⟨Z1634,Z5282,Z1634,Z1634⟩,⟨Z2403,(R (R Z7068 u16 16) u80 80),Z2403,Z2403⟩,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3259 u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z4198,Z904,Z904⟩,⟨(R Z1655 u80 80),(R Z5317 u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2414,(R (R Z7074 u16 16) u80 80),Z2414,Z2414⟩⟩,⟨⟨Z157,Z3436,Z157,Z157⟩,⟨(R u21 Z1104 21),Z4464,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1891 101),(R Z5467 u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2606,(R (R Z7295 u16 16) u80 80),Z2606,Z2606⟩⟩,⟨⟨Z463,Z3642,Z463,Z463⟩,⟨Z1351,Z4728,Z1351,Z1351⟩,⟨(R u121 Z2102 121),Z5732,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2893 120),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z668,Z3840,Z668,Z668⟩,⟨Z1511,Z5125,Z1511,Z1511⟩,⟨(R u108 Z2269 108),(R (R Z6878 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3118 57),Z7785,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z3292 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4252,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1733 u38 38),Z5356,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2449,Z7139,Z2449,Z2449⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3510,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1154,Z4532,Z1154,Z1154⟩,⟨(R u101 Z1935 101),(R Z5493 u86 86),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u37 Z2708 37),(R (R Z7400 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z499,Z3696,Z499,Z499⟩,⟨(R u91 Z1381 91),Z5039,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z5778,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2923 57),Z7525,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z697 u16 16),Z3879,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1533,Z5150,Z1533,Z1533⟩,⟨(R u101 Z2307 101),(R (R Z6937 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,(R (R Z7843 u52 52) u116 116),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3313,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z4320 u86 86),Z1003,Z1003⟩,⟨Z1789,Z5397,Z1789,Z1789⟩,⟨(R u57 Z2490 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z331 72),Z3564,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1198 u85 85),Z4588,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1973 37),Z5569,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2778 u38 38),(R (R Z7434 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3754,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),Z5074,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2181,Z5872,Z2181,Z2181⟩,⟨(R u57 Z2952 57),(R (R Z7656 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z723 u80 80),Z4088,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1560 27),Z5180,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2345,(R (R Z6978 u52 52) u116 116),Z2345,Z2345⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),Z4388,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1848,(R Z5431 u86 86),Z1848,Z1848⟩,⟨(R Z2563 u52 52),Z7206,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u72 Z402 72),Z3598,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4662,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5637,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R (R Z7455 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z607 108),Z3810,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5095 u86 86),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2253 108),(R (R Z6792 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,(R (R Z7719 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z774 u80 80),Z4140,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5220 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2381,(R (R Z7031 u52 52) u116 116),Z2381,Z2381⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3264,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z4212,Z913,Z913⟩,⟨Z1659,(R Z5321 u86 86),Z1659,Z1659⟩,⟨Z2424,(R (R Z7079 u16 16) u80 80),Z2424,Z2424⟩⟩,⟨⟨(R Z164 u8 8),Z3443,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1108,Z4480,Z1108,Z1108⟩,⟨(R u101 Z1895 101),(R Z5473 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z478,Z3658,Z478,Z478⟩,⟨(R Z1355 u89 89),(R Z4959 u86 86),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2117,Z5750,Z2117,Z2117⟩,⟨(R u120 Z2900 120),(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z676,Z3859,Z676,Z676⟩,⟨Z1515,Z5132,Z1515,Z1515⟩,⟨(R u108 Z2273 108),Z6901,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3138 121),(R (R Z7792 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3298 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),Z4268,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1759,Z5366,Z1759,Z1759⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7148 u52 52) u116 116),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3517,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),Z4546,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1939 101),(R Z5506 u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7406 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5055,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2154 108),Z5796,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2932 121),(R (R Z7542 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z705,Z3883,Z705,Z705⟩,⟨Z1542,Z5156,Z1542,Z1542⟩,⟨(R u101 Z2316 101),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,Z7847,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u52 52),(R Z4336 u86 86),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1813,Z5402,Z1813,Z1813⟩,⟨(R u121 Z2523 121),(R (R Z7192 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 Z380 72),Z3570,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1202,Z4604,Z1202,Z1202⟩,⟨(R u101 Z1987 101),Z5576,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2784,(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z565,Z3761,Z565,Z565⟩,⟨(R u91 Z1425 91),Z5079,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6760 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z2956 57),Z7673,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z742,Z4104,Z742,Z742⟩,⟨(R u27 Z1570 27),Z5191,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2353 u38 38),Z6990,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4404,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1855 108),(R Z5441 u86 86),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2577,Z7242,Z2577,Z2577⟩⟩,⟨⟨Z406,Z3614,Z406,Z406⟩,⟨(R u120 (R u72 Z1247 72) 120),Z4670,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u72 Z2050 72),Z5660,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u120 Z2837 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z621,Z3816,Z621,Z621⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5101 u86 86),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2257 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),Z7730,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4150,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1621,Z5229,Z1621,Z1621⟩,⟨Z2389,(R (R Z7038 u16 16) u80 80),Z2389,Z2389⟩,(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3270,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4226,Z929,Z929⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5326 u86 86),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2431,(R (R Z7091 u52 52) u116 116),Z2431,Z2431⟩⟩,⟨⟨Z175,Z3463,Z175,Z175⟩,⟨Z1112,Z4504,Z1112,Z1112⟩,⟨(R u101 Z1899 101),(R Z5479 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2639,Z7337,Z2639,Z2639⟩⟩,⟨⟨Z485,Z3666,Z485,Z485⟩,⟨(R u27 Z1363 27),Z4976,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2137,Z5755,Z2137,Z2137⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7487 u16 16) u80 80),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z680,Z3863,Z680,Z680⟩,⟨Z1519,Z5138,Z1519,Z1519⟩,⟨(R u37 Z2278 37),(R (R Z6913 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3149 121),Z7810,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z4284,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,Z5375,Z1763,Z1763⟩,⟨(R u108 Z2466 108),Z7166,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u72 Z288 72),Z3525,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1173,Z4556,Z1173,Z1173⟩,⟨(R u37 Z1959 37),Z5525,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2738 101),(R (R Z7424 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z511,Z3724,Z511,Z511⟩,⟨(R u27 Z1397 27),Z5063,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2158 108),Z5815,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2942 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z715,Z4056,Z715,Z715⟩,⟨Z1549,Z5163,Z1549,Z1549⟩,⟨Z2325,Z6947,Z2325,Z2325⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,(R Z4352 u86 86),Z1021,Z1021⟩,⟨Z1818,Z5415,Z1818,Z1818⟩,⟨Z2537,(R (R Z7197 u16 16) u80 80),Z2537,Z2537⟩⟩,⟨⟨(R u72 Z386 72),Z3577,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4624,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1997 101),Z5596,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2796,(R (R Z7444 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z589 u44 44),Z3776,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1429 91),Z5086,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2201 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2976 121),Z7679,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z764,Z4122,Z764,Z764⟩,⟨(R u91 Z1584 91),Z5205,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2368,Z7006,Z2368,Z2368⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1096 21),Z4424,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1867 u116 116),(R Z5448 u86 86),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2587,Z7266,Z2587,Z2587⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u25 25),Z4688,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z5688,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨Z2843,(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R Z642 u5 5),Z3823,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,Z5107,Z1503,Z1503⟩,⟨(R u108 Z2261 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7763 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4162,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1630 u16 16),Z5266,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2398,(R (R Z7049 u52 52) u116 116),Z2398,Z2398⟩,Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3277,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4244,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5345,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2435,(R (R Z7124 u52 52) u116 116),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z184 72),Z3491,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨(R u101 Z1904 101),(R Z5487 u86 86),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7384 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z492,Z3690,Z492,Z492⟩,⟨(R u27 Z1374 27),Z5005,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),Z5771,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 (R Z2911 u116 116) 120),Z7509,(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨Z690,Z3873,Z690,Z690⟩,⟨Z1527,Z5146,Z1527,Z1527⟩,⟨(R u37 Z2291 37),(R (R Z6932 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3160,(R (R Z7833 u52 52) u116 116),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3307 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4304,Z989,Z989⟩,⟨Z1775,Z5383,Z1775,Z1775⟩,⟨Z2475,(R (R Z7173 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3547,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1194,Z4572,Z1194,Z1194⟩,⟨(R u37 Z1969 37),Z5550,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2758,(R (R Z7429 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z531 27),Z3746,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5067,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2162,Z5850,Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z7646,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4072,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z5172,Z1553,Z1553⟩,⟨Z2335,Z6953,Z2335,Z2335⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z4372,Z1032,Z1032⟩,⟨Z1831,(R Z5424 u86 86),Z1831,Z1831⟩,⟨Z2558,(R (R Z7201 u16 16) u80 80),Z2558,Z2558⟩⟩,⟨⟨(R u72 Z395 72),Z3591,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1233 72),Z4644,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2011,Z5607,Z2011,Z2011⟩,⟨Z2819,(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R u108 Z595 108),Z3786,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1455 21),(R Z5090 u86 86),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2222 u123 123),(R (R Z6787 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2980 121),Z7685,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z770,(R Z4131 u86 86),Z770,Z770⟩,⟨(R u91 Z1591 91),(R Z5215 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2377,(R (R Z7023 u52 52) u116 116),Z2377,Z2377⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1100 21),Z4444,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1885 37),(R Z5457 u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2591 u116 116),Z7282,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3635,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z4708,Z1345,Z1345⟩,⟨(R u57 Z2083 57),Z5716,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2858,(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z648,Z3833,Z648,Z648⟩,⟨Z1507,Z5113,Z1507,Z1507⟩,⟨(R u108 Z2265 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3111 57),(R (R Z7772 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z894,Z4184,Z894,Z894⟩,⟨Z1636,Z5300,Z1636,Z1636⟩,⟨Z2404,(R (R Z7070 u16 16) u80 80),Z2404,Z2404⟩,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,Z4200,Z906,Z906⟩,⟨(R Z1656 u80 80),(R Z5318 u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2418,(R (R Z7076 u16 16) u80 80),Z2418,Z2418⟩⟩,⟨⟨Z161,Z3437,Z161,Z161⟩,⟨(R u21 Z1105 21),Z4468,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1892 101),(R Z5470 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2613,(R (R Z7296 u16 16) u80 80),Z2613,Z2613⟩⟩,⟨⟨Z471,Z3644,Z471,Z471⟩,⟨Z1352,Z4732,Z1352,Z1352⟩,⟨(R u121 Z2106 121),Z5735,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2894 120),(R (R Z7480 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z669,Z3841,Z669,Z669⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨(R u108 Z2270 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),(R (R Z7787 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),(R Z4256 u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1734 u38 38),Z5357,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2456 u44 44),(R (R Z7141 u52 52) u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3512,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1158,Z4536,Z1158,Z1158⟩,⟨(R u101 Z1936 101),(R Z5496 u86 86),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7401 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z501,Z3708,Z501,Z501⟩,⟨(R u91 Z1387 91),Z5040,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2148,Z5786,Z2148,Z2148⟩,⟨(R u57 Z2924 57),Z7528,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z702,Z3880,Z702,Z702⟩,⟨Z1536,Z5151,Z1536,Z1536⟩,⟨(R u101 Z2310 101),(R (R Z6938 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,(R (R Z7844 u52 52) u116 116),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R Z4324 u86 86),Z1006,Z1006⟩,⟨Z1799,Z5398,Z1799,Z1799⟩,⟨(R u57 Z2493 57),(R (R Z7188 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3566,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1199,Z4592,Z1199,Z1199⟩,⟨(R u37 Z1974 37),Z5570,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7435 u16 16) u80 80),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3756,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z5076,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2188,(R (R Z6716 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u57 Z2953 57),Z7661,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,Z4092,Z724,Z724⟩,⟨(R u27 Z1564 27),Z5181,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2348,Z6979,Z2348,Z2348⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3376,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u116 116),Z4392,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1849 108),(R Z5432 u86 86),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2567 u52 52),(R (R Z7211 u52 52) u116 116),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3602,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1244 72),Z4664,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5640,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R Z7456 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3811,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5096 u86 86),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2254 108),Z6795,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7723 u52 52) u116 116),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z775 u80 80),Z4142,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,(R Z5221 u86 86),Z1603,Z1603⟩,⟨Z2382,(R (R Z7032 u52 52) u116 116),Z2382,Z2382⟩,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3265,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z918,Z4216,Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5322 u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2427,(R (R Z7080 u16 16) u80 80),Z2427,Z2427⟩⟩,⟨⟨(R Z166 u8 8),Z3446,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1109,Z4484,Z1109,Z1109⟩,⟨(R u101 Z1896 101),(R Z5474 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7304 u16 16) u80 80),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,⟨(R Z1356 u89 89),(R Z4963 u86 86),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2122,Z5751,Z2122,Z2122⟩,⟨(R u120 Z2901 120),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z677,Z3860,Z677,Z677⟩,⟨Z1516,Z5135,Z1516,Z1516⟩,⟨(R u108 Z2274 108),(R (R Z6902 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3142 121),(R (R Z7804 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3299 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),Z4272,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1760,Z5370,Z1760,Z1760⟩,⟨(R u108 Z2462 108),(R (R Z7159 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3519,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z4548,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1940 101),(R Z5507 u86 86),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2729 101),(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z508,Z3718,Z508,Z508⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨(R u108 Z2155 108),Z5800,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2933 121),Z7552,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z706,Z3885,Z706,Z706⟩,⟨Z1545,Z5158,Z1545,Z1545⟩,⟨(R u101 Z2317 101),(R (R Z6943 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,(R (R Z7849 u52 52) u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u52 52),(R Z4340 u86 86),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨(R u121 Z2525 121),(R (R Z7193 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 Z382 72),Z3572,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1203,Z4612,Z1203,Z1203⟩,⟨(R u101 Z1988 101),Z5584,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 Z2790 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z586 u16 16),Z3762,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1426 91),Z5081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2197 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2973 121),(R (R Z7674 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z744,Z4112,Z744,Z744⟩,⟨(R u27 Z1571 27),Z5192,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2354 u38 38),(R (R Z6997 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4412,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1857,(R Z5443 u86 86),Z1857,Z1857⟩,⟨Z2584,(R (R Z7244 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z411 1),Z3615,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z4672,Z1307,Z1307⟩,⟨(R u120 (R u72 Z2053 72) 120),Z5661,(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,⟨(R u120 Z2839 120),(R (R Z7460 u16 16) u80 80),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z628,Z3817,Z628,Z628⟩,⟨Z1500,Z5103,Z1500,Z1500⟩,⟨(R u108 Z2258 108),Z6830,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3090 108),(R (R Z7737 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4152,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1627 u16 16),Z5233,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2392,Z7039,Z2392,Z2392⟩,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3271,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z930 u86 86),Z4228,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5333,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2432,Z7112,Z2432,Z2432⟩⟩,⟨⟨Z176,Z3465,Z176,Z176⟩,⟨Z1113,Z4508,Z1113,Z1113⟩,⟨(R u101 Z1901 101),(R Z5480 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7339 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z486,Z3668,Z486,Z486⟩,⟨(R u27 Z1365 27),Z4977,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),Z5759,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7488 u16 16) u80 80),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨Z681,Z3864,Z681,Z681⟩,⟨Z1520,Z5141,Z1520,Z1520⟩,⟨(R u37 Z2281 37),Z6916,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3150 121),(R (R Z7812 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z3304 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z980 91),Z4288,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z5379,Z1765,Z1765⟩,⟨(R u108 Z2467 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z298 u86 86),Z3539,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1180,Z4560,Z1180,Z1180⟩,⟨(R u37 Z1960 37),Z5526,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2740 101),(R (R Z7425 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,⟨(R u27 Z1398 27),Z5064,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2159 108),Z5816,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7639 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z716,Z4060,Z716,Z716⟩,⟨(R Z1550 u86 86),Z5164,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2329,Z6948,Z2329,Z2329⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1026,(R Z4360 u86 86),Z1026,Z1026⟩,⟨Z1819,Z5416,Z1819,Z1819⟩,⟨Z2541,(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u72 Z389 72),Z3578,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4628,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),Z5602,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2804 u86 86),(R (R Z7445 u16 16) u80 80),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3780,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),Z5087,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2203 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2977 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z765,Z4126,Z765,Z765⟩,⟨(R u91 Z1585 91),(R Z5212 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2371,Z7010,Z2371,Z2371⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3390,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1097 21),Z4428,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1878 37),(R Z5451 u86 86),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2588 u116 116),(R (R Z7268 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u25 25),Z4692,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u57 Z2067 57),Z5690,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2845,(R (R Z7465 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z643 u5 5),Z3824,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,Z5108,Z1504,Z1504⟩,⟨(R u108 Z2262 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3105,(R (R Z7764 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4164,Z883,Z883⟩,⟨(R Z1631 u16 16),Z5274,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2399,Z7057,Z2399,Z2399⟩,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3280,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z934 u86 86),Z4246,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨Z2437,Z7126,Z2437,Z2437⟩⟩,⟨⟨(R u72 Z185 72),Z3495,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1150 21),Z4524,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1932 101),(R Z5488 u86 86),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2646 u123 123),(R (R Z7388 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z495,Z3691,Z495,Z495⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5010,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2143 u44 44),Z5772,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2915 57),Z7513,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z691,Z3874,Z691,Z691⟩,⟨Z1529,Z5147,Z1529,Z1529⟩,⟨(R u37 Z2296 37),(R (R Z6934 u16 16) u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3166,Z7836,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z3308 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z4308,Z992,Z992⟩,⟨Z1782,Z5384,Z1782,Z1782⟩,⟨(R u108 Z2478 108),Z7177,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3550,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4580,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1970 37),Z5557,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2771,(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3747,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z5071,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2163,Z5851,Z2163,Z2163⟩,⟨(R u57 Z2949 57),(R (R Z7648 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z720 u80 80),Z4076,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1554 27),Z5175,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2336,(R (R Z6955 u52 52) u116 116),Z2336,Z2336⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1036,Z4376,Z1036,Z1036⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5425 u86 86),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2560,Z7203,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z398 72),Z3593,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u120 Z1234 120),Z4648,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2016,Z5616,Z2016,Z2016⟩,⟨Z2824,(R (R Z7450 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u108 Z600 108),Z3787,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1470 u25 25),(R Z5091 u86 86),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2250 108),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2981 121),(R (R Z7693 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4132 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5216 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2378,Z7024,Z2378,Z2378⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1101 21),Z4448,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5461 u86 86),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2592,(R (R Z7283 u52 52) u116 116),Z2592,Z2592⟩⟩,⟨⟨(R Z455 u89 89),Z3637,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1347,Z4722,Z1347,Z1347⟩,⟨(R u121 Z2093 121),Z5718,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2887 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z660,Z3835,Z660,Z660⟩,⟨Z1508,Z5114,Z1508,Z1508⟩,⟨(R u108 Z2266 108),Z6873,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3112 57),Z7774,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z896,Z4188,Z896,Z896⟩,⟨Z1645,Z5310,Z1645,Z1645⟩,⟨Z2406,(R (R Z7071 u16 16) u80 80),Z2406,Z2406⟩,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3262 u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z4204,Z908,Z908⟩,⟨(R Z1657 u80 80),(R Z5319 u86 86),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2420,(R (R Z7077 u16 16) u80 80),Z2420,Z2420⟩⟩,⟨⟨(R Z162 u8 8),Z3439,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1106,Z4472,Z1106,Z1106⟩,⟨(R u101 Z1893 101),(R Z5471 u86 86),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2615 u52 52) u59 59),(R (R Z7298 u16 16) u80 80),(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,⟨Z1353,(R Z4906 u86 86),Z1353,Z1353⟩,⟨(R u121 Z2109 121),Z5736,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2895 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z670,Z3854,Z670,Z670⟩,⟨Z1513,Z5129,Z1513,Z1513⟩,⟨(R u108 Z2271 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3136 121),Z7789,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z4260,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),Z5360,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7143,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3514,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1160 21),Z4542,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1937 101),(R Z5497 u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2712 37),(R (R Z7403 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z504,Z3713,Z504,Z504⟩,⟨(R u91 Z1388 91),Z5041,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2150,Z5787,Z2150,Z2150⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7535 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z703,Z3881,Z703,Z703⟩,⟨Z1538,Z5154,Z1538,Z1538⟩,⟨(R u101 Z2311 101),(R (R Z6940 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3175,(R (R Z7845 u52 52) u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1011 u52 52),(R Z4328 u86 86),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1811,Z5400,Z1811,Z1811⟩,⟨(R u121 Z2516 121),(R (R Z7190 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z335 72),Z3568,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1200 u85 85),Z4596,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1985 101),Z5571,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2780 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3758,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),Z5077,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6727 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2954 57),Z7662,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z738,Z4096,Z738,Z738⟩,⟨(R u27 Z1565 27),Z5182,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2350 u38 38),Z6983,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3378,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z4396,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1851,(R Z5436 u86 86),Z1851,Z1851⟩,⟨Z2573,(R (R Z7234 u52 52) u116 116),Z2573,Z2573⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3603,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u120 Z1245 120),Z4666,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5642,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2833 120),(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3813,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1496 u89 89),(R Z5099 u86 86),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2255 108),Z6800,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7727 u52 52) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z830,Z4144,Z830,Z830⟩,⟨Z1606,Z5223,Z1606,Z1606⟩,⟨Z2385,(R (R Z7033 u52 52) u116 116),Z2385,Z2385⟩,(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3267,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z4220,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5324 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2429,(R (R Z7081 u16 16) u80 80),Z2429,Z2429⟩⟩,⟨⟨(R Z167 u8 8),Z3449,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1110,Z4488,Z1110,Z1110⟩,⟨(R u101 Z1897 101),(R Z5475 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2632,(R (R Z7305 u16 16) u80 80),Z2632,Z2632⟩⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,⟨(R Z1357 u89 89),(R Z4964 u86 86),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2134,Z5752,Z2134,Z2134⟩,⟨(R u120 Z2905 120),(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z678,Z3861,Z678,Z678⟩,⟨Z1517,Z5136,Z1517,Z1517⟩,⟨(R u108 Z2275 108),Z6906,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3143 121),Z7805,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4276,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1761,Z5371,Z1761,Z1761⟩,⟨Z2463,(R (R Z7163 u52 52) u116 116),Z2463,Z2463⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3521,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1167,Z4550,Z1167,Z1167⟩,⟨(R u101 Z1941 101),(R Z5508 u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2732 101),(R (R Z7409 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z509,Z3719,Z509,Z509⟩,⟨(R u27 Z1395 27),(R Z5058 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2156 108),Z5801,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2939 121),Z7554,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z707,Z3886,Z707,Z707⟩,⟨(R Z1547 u86 86),Z5159,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u101 Z2320 101),(R (R Z6944 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3331,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,(R Z4344 u86 86),Z1016,Z1016⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨(R u121 Z2529 121),(R (R Z7194 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z383 72),Z3574,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1206,Z4616,Z1206,Z1206⟩,⟨(R u101 Z1995 101),Z5585,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2791 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3763,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z5082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2198 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2974 121),Z7675,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4116,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1572 27),(R Z5193 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2365,Z6998,Z2365,Z2365⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4416,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1859 108),(R Z5445 u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2585,(R (R Z7253 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z417 1),Z3616,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1319,Z4676,Z1319,Z1319⟩,⟨(R u120 Z2054 120),Z5662,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2840 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z639 u5 5),Z3818,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,Z5105,Z1501,Z1501⟩,⟨(R u108 Z2259 108),(R (R Z6835 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3094 108),(R (R Z7755 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4156,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,Z5251,Z1628,Z1628⟩,⟨Z2394,Z7042,Z2394,Z2394⟩,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3274,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u86 86),Z4232,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5338,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2433,(R (R Z7114 u52 52) u116 116),Z2433,Z2433⟩⟩,⟨⟨(R u72 Z178 72),Z3488,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1114,Z4512,Z1114,Z1114⟩,⟨(R u101 Z1902 101),(R Z5481 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7358 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z488,Z3670,Z488,Z488⟩,⟨(R u27 Z1371 27),Z4984,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2139 u44 44),Z5760,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2909 120),Z7501,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z688,Z3866,Z688,Z688⟩,⟨Z1521,Z5142,Z1521,Z1521⟩,⟨(R u37 Z2284 37),(R (R Z6917 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3155,(R (R Z7813 u52 52) u116 116),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3305 120),Z35,Z35⟩,⟨(R u91 Z982 91),Z4292,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1771,Z5380,Z1771,Z1771⟩,⟨(R u108 Z2472 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z300,Z3545,Z300,Z300⟩,⟨Z1184,Z4564,Z1184,Z1184⟩,⟨(R u37 Z1961 37),Z5529,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2748 u85 85),(R (R Z7426 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z518 27),Z3742,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z5065,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2160,Z5840,Z2160,Z2160⟩,⟨Z2946,Z7640,Z2946,Z2946⟩⟩,⟨⟨Z717,(R Z4064 u86 86),Z717,Z717⟩,⟨(R Z1551 u86 86),Z5165,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2330,Z6949,Z2330,Z2330⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R Z4364 u86 86),Z1027,Z1027⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨Z2547,(R (R Z7199 u16 16) u80 80),Z2547,Z2547⟩⟩,⟨⟨(R u72 Z391 72),Z3579,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4632,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1999 101),Z5605,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2806,(R (R Z7447 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3783,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1446,(R Z5088 u86 86),Z1446,Z1446⟩,⟨(R u108 Z2205 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2978 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z766,Z4128,Z766,Z766⟩,⟨(R u91 Z1586 91),(R Z5213 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2374,(R (R Z7012 u52 52) u116 116),Z2374,Z2374⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3403,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1098 21),Z4432,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1879 37),(R Z5452 u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2589 u116 116),Z7278,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3632,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1331 u25 25),Z4700,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u57 Z2070 57),Z5710,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2847,(R (R Z7466 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z644 u5 5),Z3825,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1505,Z5109,Z1505,Z1505⟩,⟨(R u108 Z2263 108),(R (R Z6859 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3106 57),(R (R Z7765 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z887,Z4168,Z887,Z887⟩,⟨(R Z1632 u16 16),Z5276,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2401,Z7062,Z2401,Z2401⟩,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z935 u86 86),Z4248,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1726,Z5353,Z1726,Z1726⟩,⟨Z2438,Z7131,Z2438,Z2438⟩⟩,⟨⟨(R u72 Z186 72),Z3496,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1151 21),Z4526,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1933 101),(R Z5491 u86 86),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2700,(R (R Z7392 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z497,Z3692,Z497,Z497⟩,⟨(R u91 Z1379 91),Z5011,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2144 108),Z5773,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2916 57),Z7516,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z694 u16 16),Z3875,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1530,Z5148,Z1530,Z1530⟩,⟨Z2299,(R (R Z6935 u16 16) u80 80),Z2299,Z2299⟩,⟨Z3167,(R (R Z7837 u52 52) u116 116),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3309,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,Z4312,Z995,Z995⟩,⟨Z1787,Z5388,Z1787,Z1787⟩,⟨(R Z2485 u80 80),Z7180,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3551,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z4584,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1971 37),Z5558,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7431 u16 16) u80 80),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3750,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),Z5072,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2168,Z5852,Z2168,Z2168⟩,⟨(R u57 Z2950 57),Z7649,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4080,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1558 27),Z5176,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2341,Z6956,Z2341,Z2341⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u116 116),Z4380,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5428 u86 86),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2561,Z7204,Z2561,Z2561⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3595,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1235 72),Z4652,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5633,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R (R Z7451 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z605,Z3789,Z605,Z605⟩,⟨Z1477,(R Z5092 u86 86),Z1477,Z1477⟩,⟨(R u108 Z2251 108),(R (R Z6790 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2982 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4134,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5217 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2379,Z7026,Z2379,Z2379⟩,Z3209⟩⟩,⟨⟨⟨Z139,Z3433,Z139,Z139⟩,⟨(R u21 Z1102 21),Z4452,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1889 101),(R Z5462 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2593 u116 116),(R (R Z7287 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨Z1349,Z4724,Z1349,Z1349⟩,⟨(R u121 Z2096 121),Z5723,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2888 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z665,Z3837,Z665,Z665⟩,⟨Z1509,Z5115,Z1509,Z1509⟩,⟨(R u108 Z2267 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3116 57),(R (R Z7783 u52 52) u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z898,Z4192,Z898,Z898⟩,⟨Z1647,(R Z5314 u86 86),Z1647,Z1647⟩,⟨Z2407,(R (R Z7072 u16 16) u80 80),Z2407,Z2407⟩,Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33722 ok33722)
