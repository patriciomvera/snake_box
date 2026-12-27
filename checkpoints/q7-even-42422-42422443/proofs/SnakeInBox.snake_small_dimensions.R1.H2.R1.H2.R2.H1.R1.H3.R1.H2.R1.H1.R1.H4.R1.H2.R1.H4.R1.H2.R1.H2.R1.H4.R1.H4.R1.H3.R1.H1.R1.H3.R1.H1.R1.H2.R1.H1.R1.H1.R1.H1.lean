import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293443) (lf 8560280130087163756576) (lf 286725)) (node (lf 15235063971) (lf 963880284506996808) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 12013633548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598382910851810972958756) (lf 87970325725196) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 918828891447050372) (lf 3375425) (lf 1044931877553176624) (lf 918828891447050372)) (node (lf 128105521160357) (lf 9371657643955939688476) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448781) (lf 135805524607044) (lf 5436448781) (lf 5436448781)) (node (lf 8255299691) (lf 1044912086343942156) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 1071984262045827140) (lf 7822230220957683957892)) (node (lf 864788446912544936) (lf 138548935098396) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108003719927611542) (lf 792718200033984520) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 8117459183229922230286) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 13087506460) (lf 88521223348365) (lf 88521223348365)) (node (lf 9150449853405299277976) (lf 136352327729216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701915) (lf 1071965570347876360) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020102025499227619436) (lf 738675005847797786) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597579) (lf 3211535) (lf 120957285662756) (lf 1597579)) (node (lf 99517413499043) (lf 1117009268907638868) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 1071934784022142990) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808365639) (lf 738667310608580620) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1006739465) (lf 3162443) (lf 15838576708) (lf 1006739465)) (node (lf 3288703013) (lf 9297933718055750565916) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 1153057309863182440) (lf 6375989319) (lf 6375989319)) (node (lf 110016824868412175078228012) (lf 9445804899425009385484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 48930482233365) (lf 3539321) (lf 999920069864292432) (lf 48930482233365)) (node (lf 11363716797751741530132) (lf 9150539910550412492830) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 66526426767385) (lf 990879885126008840) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549861) (lf 84672327663636) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 878300894658461736) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 9150593983432754987092) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 1153042459476590600) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023726687) (lf 129752707727386) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 1044925280483409956) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 1144037463741677664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15570903238) (lf 98417297195044) (lf 15570903238) (lf 15570903238)) (node (lf 66527500755045) (lf 9395798028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088329) (lf 3408215) (lf 14764703832) (lf 5436088329)) (node (lf 129753983254668) (lf 7379562406379015110684) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107603027) (lf 1071933684510195720) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538450182222) (lf 8781370833098833657870) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 32437673631771) (lf 878296495538143256) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 9298167911833444024360) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 11811553288) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943320) (lf 8117306064141126238228) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1318945) (lf 13087637548) (lf 1318945) (lf 1318945)) (node (lf 11806208975238511067168) (lf 98415686025224) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 70925010313305) (lf 639588118806249484) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105473) (lf 738678304382681120) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751537159) (lf 3375413) (lf 130853695766576) (lf 2751537159)) (node (lf 22542605918217) (lf 1144050657881211000) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925325) (lf 1466448) (lf 1925325) (lf 1925325)) (node (lf 136904835915945) (lf 891789697402585100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801187861) (lf 3391845) (lf 140753327095916) (lf 46732801187861)) (node (lf 1071953480082833550) (lf 117658213859356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 1152999578522468360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 9530015758) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 756690503801831452) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 139649520484396) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715324264476) (lf 15838576648) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8523833403) (lf 81369766592532) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954585) (lf 1008913531397734458) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 135802974158856) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913040483) (lf 8559955859918876213260) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969569) (lf 122056528871456) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 8707908125872637149216) (lf 548899)) (node (lf 29139809902627) (lf 13422911560) (lf 29139809902627) (lf 29139809902627)) (node (lf 127008023109831) (lf 135799081926668) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474425509) (lf 720652912099065868) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 3154370575) (lf 3547567) (lf 999895880608448560) (lf 3154370575)) (node (lf 1044931881915957412) (lf 8264898035527627112476) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7315628109) (lf 127555362160720) (lf 7315628109) (lf 7315628109)) (node (lf 15906726115) (lf 8191345237617185357836) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3359091) (lf 1044943972181082182) (lf 5838675991)) (node (lf 105564995961000) (lf 9372080982320913285148) (lf 105564995961000) (lf 105564995961000)) (node (lf 48934106603593) (lf 84668301131784) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131093) (lf 1044913185855504398) (lf 8121131093) (lf 8121131093))) (node (node (lf 720662262378037388) (lf 1135014318951071772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104751532957909018) (lf 116561655005256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 127550328799240) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067180253) (lf 96767358402586) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1008923977362178134) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852101) (lf 12013748250) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643271) (lf 8781388846397831544844) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288457225) (lf 3293515) (lf 13288276038) (lf 3288457225)) (node (lf 7315234853) (lf 9150368772665060474908) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 720652908340805640) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 84671925010446) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252196339615170568) (lf 3391869) (lf 1071978764487606352) (lf 84628054252196339615170568)) (node (lf 828761849185206420) (lf 9298167906335885885470) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869907) (lf 1071944679626637320) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 87970862596116) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357582479) (lf 954870334661230632) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 9298185957018279116896) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918370892693662) (lf 1153043558988234760) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358985967) (lf 1062934181703090202) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1071946878650351652) (lf 1006706695)) (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 647245) (lf 1112497971423395888) (lf 647245) (lf 647245)) (node (lf 66527500754985) (lf 120955675049996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3178845) (lf 17180917848) (lf 1812111379)) (node (lf 7449485359) (lf 8412616103305648078876) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 738668406630367240) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 7305649321597894688782) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404369013426366930962) (lf 900827138058944536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466519) (lf 139649252048936) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 96762929217544) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 792714904183635988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6509830175) (lf 13087653934) (lf 6509830175) (lf 6509830175)) (node (lf 96718788228421268019740704) (lf 98416222961672) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010280529) (lf 8707502790911056789516) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023808609) (lf 96767761055776) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4899282953) (lf 3506485) (lf 96762929381424) (lf 4899282953)) (node (lf 57727112224777) (lf 109961363914776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925327) (lf 2023512) (lf 1925327) (lf 1925327)) (node (lf 128108474212521) (lf 8560181039900245147660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840616371454885892) (lf 3408231) (lf 1044943972181000260) (lf 83418980840616371454885892)) (node (lf 35737416622125) (lf 123155772080156) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 792714901499052040) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 120955809267726) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069837) (lf 878297595318222876) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 109963645616186) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 5369266184) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 8117459186528457113620) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454621) (lf 1144021520219095098) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 135804584968200) (lf 1630403) (lf 1630403)) (node (lf 8634112179769926238370) (lf 6493947545257412608012) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751809) (lf 140748226822176) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 7305703376888051138596) (lf 1204357)) (node (lf 55528894341157) (lf 1135017070347386952) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 1112516660705427468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079461) (lf 8707583855704349605900) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593105864873598982) (lf 3260741) (lf 8781650074967428808752) (lf 9961593105864873598982)) (node (lf 3959808045) (lf 9150341751067296202780) (lf 3959808045) (lf 3959808045)) (node (lf 14832738445) (lf 140749501890640) (lf 14832738445) (lf 14832738445)) (node (lf 1126030764565946594) (lf 9445723834631716569100) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429659287) (lf 3539315) (lf 8781641079862801956934) (lf 14429659287)) (node (lf 1482931) (lf 8264916051025648255006) (lf 1482931) (lf 1482931)) (node (lf 66526963769431) (lf 1071941381091704840) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 990869989521817614) (lf 8389566517) (lf 8389566517))) (node (node (lf 990879889489035404) (lf 878300893987373086) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998078618) (lf 9298167929425630068808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 122052099637256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527069) (lf 8191147086930162090010) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 999889283538518052) (lf 2483101701)) (node (lf 99517413499013) (lf 1144031966183538774) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 10737836064) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 792710505600253964) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219407) (lf 3244369) (lf 130855172161606) (lf 5436219407)) (node (lf 59926403915789) (lf 7379535384781250838556) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 76970377445384) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598572) (lf 6493974567954688507918) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715631349909) (lf 3359103) (lf 1153049056546455632) (lf 101715631349909)) (node (lf 516153) (lf 94569274638376) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 891802890870751240) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8560009907512451268628) (lf 974951) (lf 974951))) (node (node (lf 122608365609119) (lf 11275427880) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 139653010145376) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 5682236762817187397644) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824415) (lf 1071941381092147226) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764852231) (lf 3506473) (lf 11811717168) (lf 4764852231)) (node (lf 15503532199) (lf 1117019164512288870) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 135801497911344) (lf 745551) (lf 745551)) (node (lf 57731139051561) (lf 130851279847436) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403111059) (lf 3342685) (lf 130856648556636) (lf 10403111059)) (node (lf 131403519221927) (lf 9371846795140289593372) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972369477) (lf 891790796242665480) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203773255855) (lf 8560027918612425900046) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120407194837147) (lf 10201096216) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 8265096202707324796972) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 1071953475719790600) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 9932832788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509830173) (lf 954870335466537012) (lf 6509830173) (lf 6509830173)) (node (lf 141300197744801) (lf 87968916439048) (lf 141300197744801) (lf 141300197744801)) (node (lf 106390194929469984315408416) (lf 6493920523659648335884) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 70926889590849) (lf 8560081971703559094304) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1171595) (lf 3424567) (lf 891809488611885104) (lf 1171595)) (node (lf 89464347826474012186542088) (lf 6346391615862070296604) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925339) (lf 16577708126) (lf 1925339) (lf 1925339)) (node (lf 1049465172316979368) (lf 76971720179724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525703317) (lf 3195245) (lf 120952453726276) (lf 117108525703317)) (node (lf 4362477615) (lf 8486529180390187106332) (lf 4362477615) (lf 4362477615)) (node (lf 52232775721031) (lf 81369229328392) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 130851414065166) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 900827138327379996) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 9150539925943575281722) (lf 12416622745) (lf 12416622745)) (node (lf 139103053652125) (lf 127550328700936) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846250171) (lf 1044916484390387732) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453079196) (lf 1008913531800387648) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943860034904130) (lf 140749501890568) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 55531981545509) (lf 693631313797922828) (lf 55531981545509) (lf 55531981545509)) (node (lf 1157564759124410560) (lf 1044923081460056096) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 8191147092427720228900) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 1112485874513608718) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008066820260004) (lf 90169349013516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 927828394254614662) (lf 3211591) (lf 720964) (lf 927828394254614662)) (node (lf 1342130966965370924) (lf 7822194192156302082076) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 1112516666074136668) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590604) (lf 9445732841830971326476) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 127550328864848) (lf 7895918115861830975622)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 10737680392) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980582645) (lf 8781641049076476379150) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 13087522846) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592303) (lf 136352864600136) (lf 4362592303) (lf 4362592303)) (node (lf 123710025162911) (lf 999920069864292360) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606910172) (lf 10335485978) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630618117) (lf 3277083) (lf 8117459195324550135844) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1117015862219309152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 98417028759584) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076843046387410583718) (lf 8560081960708442816524) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604685) (lf 3391829) (lf 15570108496) (lf 3288604685)) (node (lf 130303739076749) (lf 102265050841116) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 990868890009567240) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413527748780) (lf 8117288046444081840142) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101165338640532) (lf 3309953) (lf 1071984262045827160) (lf 101165338640532)) (node (lf 93696104730989123072213014) (lf 8265042157312772997160) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 999889283538255880) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 90169885884436) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592719) (lf 1144021519011135528) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 136354877866086) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329689) (lf 78074720927756) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445881521099734106302) (lf 8781641055673546145818) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 120958090969136) (lf 13355835527)) (node (lf 15503581351) (lf 17046790270) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063703106) (lf 1466436) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 136904835916005) (lf 76971720081420) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 29138736029715) (lf 3318163) (lf 130856782774366) (lf 29138736029715)) (node (lf 131403384938639) (lf 9150539909450900865052) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 999877188910170120) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696787118) (lf 792711605111881742) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8043618171440365453450) (lf 1144021517937393688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 9371954890327439704108) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715726983244) (lf 720904) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 129752305074196) (lf 2056315) (lf 2056315))) (node (node (lf 88521357631641) (lf 1135014320561684532) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 98418102239240) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474209) (lf 666609716033650700) (lf 141302345474209) (lf 141302345474209)) (node (lf 14167680482238152835136) (lf 108862389141536) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 9887797121271134789636) (lf 3391803) (lf 8781541988576371720240) (lf 9887797121271134789636)) (node (lf 128104447402149) (lf 8412426952121298173980) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 12013142084) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1062926485121794060) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 129749620555844) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 9371972895929856196636) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 1044916484389896200) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 1044913185855406094) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397517) (lf 1008892087766876188) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 136351925076026) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 108857557303304) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889607277) (lf 720660608680460314) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 792710503654096908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 64328745918533) (lf 8707556834106585333772) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162371) (lf 1044923081460154400) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 8707854082677108604960) (lf 155655)) (node (lf 15235080355) (lf 1008916280780783688) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 16577036300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678058756990325784612) (lf 720652910756888588) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 918828892453707914) (lf 3408193) (lf 1062946276331094064) (lf 918828892453707914)) (node (lf 128105521225897) (lf 6346436651858344083484) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241755205) (lf 135805658841156) (lf 6241755205) (lf 6241755205)) (node (lf 909419) (lf 1062926485121859596) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309060) (lf 3309935) (lf 1071986461069115460) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 139648446742556) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553853078) (lf 10334978056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 8191246159524894654478) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682645) (lf 1116978478823964700) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 5906235400) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020102025499227619420) (lf 738675006653104154) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1335443) (lf 3244303) (lf 122056797306916) (lf 1335443)) (node (lf 125906229436579) (lf 1135023663659057236) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 12013699092) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 8191093036038052151308) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288457229) (lf 3195211) (lf 15972810820) (lf 3288457229)) (node (lf 3288702989) (lf 9371720694350722990108) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 639588113840177160) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944442740780) (lf 5903624714399380570126) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 48929945329673) (lf 3187075) (lf 1044956066809086032) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 9298113863140357341214) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 999887084514967560) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549845) (lf 693635711039127572) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615247) (lf 878307491728326696) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 9298185950421209350228) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 1044957166320730120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726655) (lf 130852219371546) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 1071946878650286116) (lf 11074117765)) (node (lf 1368103) (lf 15301959780) (lf 1368103) (lf 1368103)) (node (lf 15570903238) (lf 135800692539428) (lf 15570903238) (lf 15570903238)) (node (lf 57731273498697) (lf 108861046964236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436219401) (lf 3490135) (lf 15570108504) (lf 5436219401)) (node (lf 1062946280693858444) (lf 105563585773596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102157552558725185994768402) (lf 1152998479010824200) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13503516619794991923246) (lf 6493992582353198022670) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50029859676187) (lf 878304192119652376) (lf 50029859676187) (lf 50029859676187)) (node (lf 2023609) (lf 125355600674856) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 96761587040264) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 8781388850795878055956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214846493) (lf 1144021519279570988) (lf 2214846493) (lf 2214846493)) (node (lf 11806492703664705568816) (lf 135799081369608) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 53332555800609) (lf 8117206980551277395980) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023841401) (lf 738678305724858400) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4899020807) (lf 3391797) (lf 140749300564016) (lf 4899020807)) (node (lf 26940786647049) (lf 1144052856904466556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679499) (lf 974928) (lf 1679499) (lf 1679499)) (node (lf 128108608430249) (lf 891789697939456012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83417800140907063963435012) (lf 3457381) (lf 140753461313646) (lf 83417800140907063963435012)) (node (lf 1071961176731410574) (lf 9150548916650155622428) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134155184283858) (lf 693635708220506120) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 108861181181966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521691) (lf 878294296783290396) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 139649654702126) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218715) (lf 15972810760) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114833147) (lf 990873288056537108) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454623) (lf 13087752250) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 12013142024) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 8707529812508821061644) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969537) (lf 127554087092256) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 8781713116566119088160) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 13423370312) (lf 29140078338083) (lf 29140078338083)) (node (lf 7896134315035445444742) (lf 135799081992204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681061) (lf 8117288045344570212364) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5301854223) (lf 3178821) (lf 1071953475720118320) (lf 5301854223)) (node (lf 1044936279962468516) (lf 8412471988117571960860) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6241755149) (lf 135805256138832) (lf 6241755149) (lf 6241755149)) (node (lf 16846266603) (lf 8560280119092047478796) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838659603) (lf 3391859) (lf 1071965570347958342) (lf 5838659603)) (node (lf 105564995944616) (lf 7822176178857304195102) (lf 105564995944616) (lf 105564995944616)) (node (lf 66526426882133) (lf 990876586591076360) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 1062927584633421838) (lf 8121131061) (lf 8121131061))) (node (node (lf 990879889489084564) (lf 1144021518205829148) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138001528610971) (lf 117661166649416) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 129749620490248) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 792718202181648410) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3293461) (lf 140748495257636) (lf 1089541)) (node (lf 99517145063557) (lf 14362894422) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 16577151002) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777095) (lf 96766418878476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435940873) (lf 3342667) (lf 120959567364166) (lf 5435940873)) (node (lf 7315234829) (lf 9297942725255005323292) (lf 7315234829) (lf 7315234829)) (node (lf 7449731087) (lf 738667307118723080) (lf 7449731087) (lf 7449731087)) (node (lf 130307497500845) (lf 693632413309550606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 1153043558988234832) (lf 84628054252200188107210760)) (node (lf 1098979476296319140) (lf 136350046027806) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 1153009474127265800) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 720657308803399700) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326807) (lf 963877533915988008) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 9298194964217533874272) (lf 12953575583) (lf 12953575583)) (node (lf 9371950412022486253726) (lf 1062977062656868360) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887647) (lf 8781541976481743814682) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8191345250811324891172) (lf 1543577607)) (node (lf 11342766243) (lf 1144039662764933220) (lf 11342766243) (lf 11342766243)) (node (lf 745549) (lf 98418102501424) (lf 745549) (lf 745549)) (node (lf 57731273269289) (lf 122055186694156) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10134659219) (lf 3195229) (lf 122060555403356) (lf 10134659219)) (node (lf 7449468943) (lf 109961632350236) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 792711602964119560) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 738668409583337486) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404369013426501148690) (lf 954870333587488792) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564839) (lf 7822320301741961707564) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 990888681219162120) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 8117360107336654782484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214830105) (lf 1144021519413788718) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664302850080) (lf 84665818103816) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 53332287299617) (lf 8781289767206029213708) (lf 53332287299617) (lf 53332287299617)) (node (lf 70927023808577) (lf 792721499911225376) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 1044931877553078320) (lf 40134926082057)) (node (lf 57727649128457) (lf 116558433779736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695883) (lf 14765416540) (lf 1695883) (lf 1695883)) (node (lf 136904835670185) (lf 8707754992490189996044) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190675) (lf 3424615) (lf 1062958370958917700) (lf 99516071190675)) (node (lf 3288719405) (lf 9150593952646429409308) (lf 3288719405) (lf 3288719405)) (node (lf 134155184283796) (lf 9932275720) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007251) (lf 122055320911886) (lf 2007251) (lf 2007251))) (node (node (lf 18143888187405) (lf 878300893853155356) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 9298059835337991585850) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218701) (lf 5906137096) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816747) (lf 8781541973183208931348) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454617) (lf 900827140743299136) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 127555362160648) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 87966299488288) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 792723699739787300) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1144024269602144328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1112518859728715788) (lf 1646665) (lf 1646665)) (node (lf 1099008067021611234) (lf 8781370831999322030092) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 113811198697607) (lf 3293509) (lf 8781713125362212110384) (lf 113811198697607)) (node (lf 3959791651) (lf 9297915703657241051164) (lf 3959791651) (lf 3959791651)) (node (lf 15906480269) (lf 120958292295768) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 8560289126291302236172) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3252619) (lf 8781650087062056714310) (lf 14429642899)) (node (lf 1532083) (lf 9371720695450234617886) (lf 1532083) (lf 1532083)) (node (lf 53332287348761) (lf 1153006175592333320) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852564565) (lf 999877188910776334) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 137451504287898) (lf 125357748158536) (lf 137451504287898) (lf 137451504287898)) (node (lf 105785658228184424395685918) (lf 127550328864776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345131228) (lf 8781442897289941483546) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 1062939679261229092) (lf 4630585349)) (node (lf 125906229502117) (lf 1026943873429831776) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 12013797408) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 792710506137124876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214699017) (lf 3260753) (lf 720976) (lf 2214699017)) (node (lf 97318390243469) (lf 7822257242551085383708) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 891789696731021320) (lf 16040845519) (lf 16040845519)) (node (lf 1067481769849749676) (lf 87970459942926) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 828750302635278484) (lf 3383707) (lf 999920069864292440) (lf 828750302635278484)) (node (lf 466983) (lf 7822257249148155150376) (lf 466983) (lf 466983)) (node (lf 104576584825608357357961242) (lf 90165322481672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974935) (lf 8707583860102396117012) (lf 974935) (lf 974935))) (node (node (lf 105014032031887) (lf 11274838056) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9298276029010826690656) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329693) (lf 5903597691702104670220) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824383) (lf 990876586591584282) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 108863462883376) (lf 4764917767)) (node (lf 11745419427) (lf 16644137080) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 990890336124108848) (lf 876623) (lf 876623)) (node (lf 66527500509225) (lf 140746884644876) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 3162463) (lf 140752253354076) (lf 14161240211)) (node (lf 105015240155279) (lf 8265096193911231774748) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995624981) (lf 78070694395912) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144045712696983758) (lf 8707601871202370748430) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6862900449933387776138) (lf 13087473688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 8265105209906579554348) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 557064) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284664) (lf 120956211920916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346521) (lf 1008913530995081268) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 135800423710728) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490653) (lf 81373255860236) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889394241) (lf 8707655924293503942688) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1269899) (lf 3506487) (lf 891809489148756016) (lf 1269899)) (node (lf 89464347826477860678582280) (lf 6862900449926877265948) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794187) (lf 16577790056) (lf 1794187) (lf 1794187)) (node (lf 9150634525732254580904) (lf 990868890010124300) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190661) (lf 3244397) (lf 127550328799300) (lf 99516071190661)) (node (lf 3288703017) (lf 125354795368476) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151126) (lf 81369766199304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 140747018862606) (lf 2023603) (lf 2023603))) (node (node (lf 10478164982626875818004) (lf 954848892238331932) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711622837) (lf 117660227125306) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 129749620391944) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 9445732846229017837588) (lf 16846119099) (lf 16846119099))) (node (node (lf 1008911880453079192) (lf 1026927930309902400) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926090784102505085681668) (lf 1112467182681440268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971973) (lf 693631314334793740) (lf 59930430971973) (lf 59930430971973)) (node (lf 1157564759124213952) (lf 1062937480237973536) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 11006410788) (lf 1335431)) (node (lf 95119098552483) (lf 1026937276360065108) (lf 95119098552483) (lf 95119098552483)) (node (lf 40136939708425) (lf 12013649934) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008067021611172) (lf 738667309266403340) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 927837190347636870) (lf 3227975) (lf 14764703812) (lf 927837190347636870)) (node (lf 1342130966965354530) (lf 8412490002516081475612) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 1112516666208354398) (lf 6376005711) (lf 6376005711)) (node (lf 13429788191944845590572) (lf 8707908114877520871436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253401) (lf 3449251) (lf 129749620555856) (lf 1253401)) (node (lf 31339638464533) (lf 109961766567966) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 87965493886984) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114405) (lf 9445723835731228196878) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915351) (lf 1116999920575774750) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592287) (lf 138551887888456) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 1044956066809085960) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139548161054703836) (lf 120956614574106) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3293467) (lf 90165859713060) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1117015865977405536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745161) (lf 135800424103968) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 8707655913298387664908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436088333) (lf 3490133) (lf 15838576720) (lf 5436088333)) (node (lf 96768634421388) (lf 9150422815860589019164) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510223433) (lf 999876089398525960) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 8191075022739054264334) (lf 1957999) (lf 1957999))) (node (node (lf 101165808427158) (lf 878287699444989976) (lf 1153049056546455640) (lf 101165808427158)) (node (lf 1515699) (lf 109962437656616) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1044925280483049480) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 738671707312914452) (lf 2023639) (lf 2023639))) (node (node (lf 7010483411371519295630) (lf 878300894926897196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9371810785588751483038) (lf 138555109113976) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010329681) (lf 639588117464072204) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 8781713113267584204826) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 122057602613296) (lf 13355901063)) (node (lf 15503515783) (lf 17046683715) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 2023492) (lf 1695949) (lf 1695949)) (node (lf 128108608659657) (lf 990868890010025996) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 29139004497941) (lf 3440993) (lf 140752387571806) (lf 29139004497941)) (node (lf 131404458745999) (lf 9298113862040845713436) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995510293) (lf 1044913185854963720) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712428351662) (lf 8117360104038119899150) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 8043618172539877081226) (lf 711654512359882780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 125355869110316) (lf 3825639465) (lf 3825639465)) (node (lf 105180088500219139439820828) (lf 14764703752) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523849851) (lf 130851816718356) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910173) (lf 1144021519816441908) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194036617376) (lf 1466376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140752589668572) (lf 666609716570521612) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002361) (lf 10738073632) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 112711552835717) (lf 3440955) (lf 9445624775231123537968) (lf 112711552835717)) (node (lf 128104984289447) (lf 86871887822876) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448837) (lf 12013207620) (lf 5436448837) (lf 5436448837)) (node (lf 7449976939) (lf 1071933684510752780) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 1062971565098647620) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 126454307012636) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 1062930883167813640) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 1062927584633323534) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 1008913529384468508) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 9298276008120105762874) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 990900775847247880) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727732019293) (lf 8560009910810986151962) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 319523) (lf 1144021520621748288) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 806241099718197260) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 8781343810401557757964) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195139) (lf 1071944679627030560) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 8781641058972081029152) (lf 286739)) (node (lf 1017911383462019235) (lf 1026930679290298440) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023060679) (lf 1112497969007476748) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304034852) (lf 7305631306099873546252) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046286980775231620) (lf 3440961) (lf 1071953475720052784) (lf 7527046286980775231620)) (node (lf 828759099802173604) (lf 6420223628153316507676) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315497029) (lf 108863664291910) (lf 7315497029) (lf 7315497029)) (node (lf 876643) (lf 1071933684510818316) (lf 876643) (lf 876643))) (node (node (lf 1237015) (lf 3342703) (lf 108857557385286) (lf 1237015)) (node (lf 97318457409704) (lf 9298275991627431346204) (lf 97318457409704) (lf 97318457409704)) (node (lf 9076798001593970114710) (lf 891797393312530440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 78071231807502) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682637) (lf 1116999920441557020) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341787) (lf 139650862661696) (lf 4228341787) (lf 4228341787)) (node (lf 53332690001951) (lf 120952453726216) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768237) (lf 8117306067439661121562) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3178773) (lf 127554355527716) (lf 1597587)) (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 98416223518740) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214755541699262988326) (lf 8560027917512914272268) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435940877) (lf 3244363) (lf 17180917828) (lf 5435940877)) (node (lf 7315267629) (lf 8412499009715336232988) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 666609712007053320) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639781) (lf 81373390077966) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 84628054144109948558278664) (lf 3219847) (lf 1153042459476590672) (lf 84628054144109948558278664)) (node (lf 101716973625493) (lf 8412724190796216795166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1044923081459761160) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 8781343814799604269076) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 900827139132686376) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 138552693194836) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194654) (lf 1062971565098647560) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 140747824168986) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 1153011673150914596) (lf 11074183301)) (node (lf 3154452519) (lf 15302418532) (lf 3154452519) (lf 3154452519)) (node (lf 15570903238) (lf 12013928496) (lf 15570903238) (lf 15570903238)) (node (lf 57731273498665) (lf 9395896332) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219425) (lf 3211609) (lf 15838576728) (lf 5436219425)) (node (lf 1433647) (lf 7896107269240841109532) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 666610811518697480) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538449985582) (lf 90169483231246) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738707987) (lf 878307490654584856) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564851) (lf 126455112319016) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 891809487940616200) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950812216) (lf 96766955749396) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 35736342749209) (lf 878307492130979886) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705568800) (lf 78068748238856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313297) (lf 8190993956846249820172) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 8707601881097975398432) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2751668233) (lf 3424565) (lf 891809487940780080) (lf 2751668233)) (node (lf 57727649128485) (lf 7822320290746845429784) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695939) (lf 2023504) (lf 1695939) (lf 1695939)) (node (lf 136904835899593) (lf 8117459182130410602508) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980732527781374738436) (lf 3539301) (lf 108857020432452) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 9371909845535072895004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960574963860) (lf 720657306387382280) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023669) (lf 9530114062) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 878296495806578716) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705081) (lf 9371846808334429126708) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 17180917768) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 999880487445495828) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677893785) (lf 1116999922454822970) (lf 106113677893785) (lf 106113677893785)) (node (lf 565315) (lf 120958292295688) (lf 565315) (lf 565315)) (node (lf 15772475619) (lf 9445399575458545303564) (lf 15772475619) (lf 15772475619)) (node (lf 141304358772929) (lf 129753110380576) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 96768029491236) (lf 1106053)) (node (lf 29140078370853) (lf 1117002668079775816) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 1112511163147206668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081112293) (lf 8191075021639542636556) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5301985295) (lf 3195205) (lf 8191345257408394657840) (lf 5301985295)) (node (lf 1044936280432255142) (lf 8486258964412544385052) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7315496973) (lf 129754385449040) (lf 7315496973) (lf 7315496973)) (node (lf 16040943843) (lf 8707854071681992327180) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838725143) (lf 3473779) (lf 1071965570348023878) (lf 5838725143)) (node (lf 434227) (lf 8264898036627138740254) (lf 434227) (lf 434227)) (node (lf 48934106603545) (lf 999883785980035080) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566565) (lf 1071934784022380558) (lf 8389566565) (lf 8389566565))) (node (node (lf 990879889489084556) (lf 878294296917508126) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 104466155454618) (lf 123158724870216) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664186958) (lf 130849266335752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 792718202718519322) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3326229) (lf 891802890871013412) (lf 872488965)) (node (lf 125906229469349) (lf 1117010364661170262) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 1112516661644951578) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 792710504794947596) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604687) (lf 3178833) (lf 122059079008326) (lf 3288604687)) (node (lf 26941055082509) (lf 7379508363183486566428) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 792710503452475400) (lf 14966972615) (lf 14966972615)) (node (lf 139104127393965) (lf 693632413846421518) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 1062977062656868432) (lf 84628054252200188107194376)) (node (lf 1098979476296319124) (lf 138549069316126) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087635) (lf 792723697592205320) (lf 6376087635) (lf 6376087635)) (node (lf 991351) (lf 720657310145576980) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 1008898684836642856) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 136354475212896) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1153049056546455560) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 84668301574170) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 8781641061171104284708) (lf 2617319431)) (node (lf 11745435815) (lf 15436177510) (lf 11745435815) (lf 11745435815)) (node (lf 876621) (lf 135801497845808) (lf 876621) (lf 876621)) (node (lf 66527500738633) (lf 127552744914956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3244381) (lf 127558113624156) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 9150485866255372320796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 9529573384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452495) (lf 738668410120208398) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87421711769747) (lf 963877532842246168) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 8412616112101741101100) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 999895880608120840) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 9932668948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 35736342732825) (lf 878304193998700596) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 84670381506568) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010214945) (lf 9445372553860781031436) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023611969) (lf 792721500716531744) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 1062946276330995760) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582308) (lf 139648178307096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794243) (lf 16577691740) (lf 1794243) (lf 1794243)) (node (lf 1117020816129425608) (lf 8781541968785162420236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516339626131) (lf 3309929) (lf 1071965570347876420) (lf 99516339626131)) (node (lf 35737416622121) (lf 9298167905236374257692) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 81368424022024) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 127552879132686) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521685) (lf 878304192388087836) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526453) (lf 8265096210403906191418) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 120952453627912) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 81369766690836) (lf 17114816731) (lf 17114816731))) (node (node (lf 864779649745649816) (lf 954870336271843392) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 135805256138760) (lf 1859779) (lf 1859779)) (node (lf 57731139264581) (lf 693631312992616460) (lf 57731139264581) (lf 57731139264581)) (node (lf 141303956119745) (lf 990879885126303776) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 792723700276658212) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 963886881576763476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1153057303689166860) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070778040484) (lf 9445453618654073847820) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 113811198828687) (lf 3342661) (lf 13288128580) (lf 113811198828687)) (node (lf 1342104577880981538) (lf 6420241642551826022428) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 129757137707148) (lf 135804584968280) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792478821) (lf 8707863078881247084556) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546503) (lf 3375481) (lf 120952453791824) (lf 10671546503)) (node (lf 1466531) (lf 102265185058846) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 738678302235164680) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564533) (lf 1044913185855569934) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 954870333990141982) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 9298185943824139583560) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 129749620555784) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606975724) (lf 10335322138) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1409392645) (lf 3162395) (lf 1071946878650187812) (lf 1409392645)) (node (lf 125906229436549) (lf 15033524320) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333810761) (lf 10738393120) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266394310) (lf 8117360102938608271372) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288440841) (lf 3293521) (lf 14764703824) (lf 3288440841)) (node (lf 130304007577765) (lf 8264979100320919928860) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972559) (lf 76971182751752) (lf 14966972559) (lf 14966972559)) (node (lf 1135037413930401964) (lf 720654010268516366) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87971199107220) (lf 3408255) (lf 1153042459476590680) (lf 87971199107220)) (node (lf 466967) (lf 102265856147496) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 90165859352584) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 8781370836397368541204) (lf 2040055) (lf 2040055))) (node (node (lf 122606218076303) (lf 13087604776) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 126459138850916) (lf 12819226783) (lf 12819226783)) (node (lf 53332690051105) (lf 6051171644292049518604) (lf 53332690051105) (lf 53332690051105)) (node (lf 140203773386943) (lf 999883785980543002) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 11811815472) (lf 10134610055)) (node (lf 15503515811) (lf 16644595832) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 1112510066051481648) (lf 876611) (lf 876611)) (node (lf 13282128667113555558440) (lf 891789696731480076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 127558247841886) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 8412670146501176623132) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133264076869) (lf 78071231266824) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144045712696983726) (lf 96766553096206) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043492070650799079562) (lf 1116999920173121560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361316282518) (lf 9371909854331165917228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 13288128520) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 122055723565076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6509830169) (lf 13087703092) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695665) (lf 98417296834568) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 666609715228344332) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926620958785) (lf 8781442900588476366880) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1155085) (lf 3522871) (lf 8117459201921619902512) (lf 1155085)) (node (lf 89464347826477860678565896) (lf 7895918118056491204636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1925259) (lf 15839158380) (lf 1925259) (lf 1925259)) (node (lf 1117020816129196200) (lf 999876089399083020) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 117110136316053) (lf 3260781) (lf 129749620490308) (lf 117110136316053)) (node (lf 4362477613) (lf 9150611967044938924060) (lf 4362477613) (lf 4362477613)) (node (lf 103367511405016791359471638) (lf 990873288056143880) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056419) (lf 891790796243107854) (lf 2056419) (lf 2056419))) (node (node (lf 10478164982626875768844) (lf 954870333855924252) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953526441) (lf 123157785346106) (lf 12953526441) (lf 12953526441)) (node (lf 8265136760400524181660) (lf 130849266237448) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9372081034554964132026) (lf 87971265249306) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008911880453062808) (lf 13087801408) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926681079912863791333380) (lf 806225706555179020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971941) (lf 8191048000041778364428) (lf 59930430971941) (lf 59930430971941)) (node (lf 1157564758855778496) (lf 1071944679626932256) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 11006509092) (lf 1597575)) (node (lf 99517145063587) (lf 14228676692) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933703852103) (lf 16577052686) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354310794) (lf 3260743) (lf 14898937924) (lf 927837191354310794)) (node (lf 1342130966965370914) (lf 94568469331996) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 1112518865902731368) (lf 7449747535) (lf 7449747535)) (node (lf 13429720636300764741676) (lf 8781713105571002810380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945346057) (lf 3473785) (lf 130849266401360) (lf 48929945346057)) (node (lf 11363446580124630417428) (lf 9298059819944828796958) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287234073) (lf 87966299193352) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114389) (lf 8707908115977032499214) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915343) (lf 1135014319085289502) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 139651399532616) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612375) (lf 1062970465587003400) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609204256988) (lf 122056126218266) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630683653) (lf 3326235) (lf 990882084149657636) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 1135030260728823904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15570903238) (lf 12013830180) (lf 15570903238) (lf 15570903238)) (node (lf 9076870067985174806694) (lf 8781442889593360089100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219405) (lf 3539285) (lf 15972810832) (lf 5436219405)) (node (lf 129754184655012) (lf 9297996768450533867548) (lf 129754184655012) (lf 129754184655012)) (node (lf 12396644407632502292552) (lf 1044912086343319560) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826438324327) (lf 8560009904213916385294) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101165808427156) (lf 878288798956634136) (lf 8781650099156684619868) (lf 101165808427156)) (node (lf 1564857) (lf 9371846801737359360040) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1071946878649925640) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 738671708118220820) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 954870334929666092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 7305550241306580729868) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881518900173848766) (lf 6493992592248802672672) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 127555160834096) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 17047249022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 13289021510) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 1044912086343778316) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46731190542357) (lf 3490145) (lf 129757942218856) (lf 46731190542357)) (node (lf 855780697969049742) (lf 9371900838335818137628) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135043605) (lf 1062927584632881160) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372022478413690945710) (lf 8560081961807954444302) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 878288799225069596) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 126455380754476) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726917660) (lf 14898937864) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389615675) (lf 140747421515796) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954589) (lf 878307492936286266) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 2023432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564941984) (lf 8117234002149041668108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002337) (lf 10738139168) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 774704907278172292) (lf 3522875) (lf 96762929479728) (lf 774704907278172292)) (node (lf 101716705222821) (lf 9150296715071022415900) (lf 101716705222821) (lf 101716705222821)) (node (lf 6241787981) (lf 16576610372) (lf 6241787981) (lf 6241787981)) (node (lf 893035) (lf 990868890010189836) (lf 893035) (lf 893035))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 1071978764487606340) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 9150620974244193681436) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951430) (lf 1071938082556772360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 1071934784022282254) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 1035935127148740636) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622825) (lf 109964048269376) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976408625308) (lf 999907975236206600) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492573) (lf 6493992588950267789338) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 811043) (lf 954873081494143048) (lf 811043) (lf 811043)) (node (lf 56630687899719) (lf 792710508217499660) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328208785445) (lf 6051252709085342334988) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227907) (lf 990879885126467616) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 8781650066171335786528) (lf 548883)) (node (lf 1351717) (lf 1035937878545055816) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 98415686582284) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307766132963) (lf 720652911562194956) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1171471) (lf 3522881) (lf 990888681219489840) (lf 1171471)) (node (lf 8560118009301034123428) (lf 7822176177757792567324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167947789) (lf 135802974240838) (lf 5167947789) (lf 5167947789)) (node (lf 16040960235) (lf 1152998479011446796) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3482023) (lf 999907975236288582) (lf 2080579607)) (node (lf 105564995961004) (lf 9372062967922403770396) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348821) (lf 84667764260872) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131109) (lf 990869989521752078) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572181645) (lf 1134992877333479452) (lf 121506572181645) (lf 121506572181645)) (node (lf 8254873627) (lf 8265096218100487585864) (lf 8254873627) (lf 8254873627)) (node (lf 69825498701855) (lf 122052099571720) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 8781388854094412939290) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597603) (lf 3227925) (lf 129753378816036) (lf 1597603)) (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 990890334245060628) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777123) (lf 8707601870102859120652) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214715401) (lf 3260747) (lf 13288210502) (lf 2214715401)) (node (lf 3020201997) (lf 95667980976156) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 693631310173929480) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590605) (lf 8781316789903305113614) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 1044957166320730192) (lf 84628054252200188107210772)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376104027) (lf 1062937480237678600) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 6051252713483388846100) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326811) (lf 954855489308098600) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 9298167937122211463254) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161129118) (lf 1071978764487606280) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 990876586591420442) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3227941) (lf 990882084149723172) (lf 1105927)) (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 1900745) (lf 98418102403120) (lf 1900745) (lf 1900745)) (node (lf 66527500755017) (lf 9395961868) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3490139) (lf 15972810840) (lf 1204243)) (node (lf 3288719375) (lf 8265042150715703230492) (lf 3288719375) (lf 3288719375)) (node (lf 14698602707) (lf 720654007852449800) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538181550126) (lf 738668408778031118) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10404368998033204142098) (lf 900803497686532120) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466535) (lf 136350717116456) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 96762392346632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 792714903646765076) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4362346527) (lf 963877534318641198) (lf 4362346527) (lf 4362346527)) (node (lf 11806492703664705503264) (lf 78073311641608) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332555735073) (lf 8559928838321111941132) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841345) (lf 8781388857392947822624) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4899151881) (lf 3473717) (lf 96762392510512) (lf 4899151881)) (node (lf 31338833158153) (lf 8265042148516679974936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 1466456) (lf 1794255) (lf 1794255)) (node (lf 136904835899561) (lf 8191246158425383026700) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840614172431630340) (lf 3359079) (lf 108857557303364) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 8412724189696705167388) (lf 1450033) (lf 1450033)) (node (lf 134154714497172) (lf 738671705165299720) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056437) (lf 9530179598) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069845) (lf 783712106397941788) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 8486403096093294919738) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218709) (lf 108856349327368) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 891794095449096212) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863938201) (lf 1135014320964337722) (lf 123705863938201) (lf 123705863938201)) (node (lf 581699) (lf 122057803939848) (lf 581699) (lf 581699)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 130852622024736) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 792723698934480932) (lf 1138821)) (node (lf 55528894308389) (lf 1117002671837872200) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 1044933529236733964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 8560009903114404757516) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 43433863536647) (lf 3227973) (lf 8781641067768174051376) (lf 43433863536647)) (node (lf 1044936280432255140) (lf 92369446043676) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15906611405) (lf 130849266335795) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 8781641047976964751372) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3506547) (lf 8560280150977884684358) (lf 10671562903)) (node (lf 483379) (lf 7895981169550786134046) (lf 483379) (lf 483379)) (node (lf 53332287348809) (lf 1062934181702746120) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566549) (lf 1152999578523009038) (lf 8389566549) (lf 8389566549))) (node (node (lf 990878240020267148) (lf 878297595452440606) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 137451705688242) (lf 9150593976835685220424) (lf 137451705688242) (lf 137451705688242)) (node (lf 105784551419033653416149022) (lf 120952453791752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 8117360110635189665818) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 990882084149559332) (lf 1409359877)) (node (lf 125905424130181) (lf 1117010368419266646) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745221) (lf 1112485875721568288) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608413863) (lf 7305703363693911605260) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088335) (lf 3211601) (lf 127556637229126) (lf 5436088335)) (node (lf 59926672416805) (lf 98966515908636) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 9395339272) (lf 16040714439) (lf 16040714439)) (node (lf 1135037413930598604) (lf 6051252710184853962766) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520954929301) (lf 3539325) (lf 1071984262045827152) (lf 88520954929301)) (node (lf 1098977826827436180) (lf 139648580960286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8255168603) (lf 11006148616) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 8117288049742616723476) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 138553498501216) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051161) (lf 1071986461069115400) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358756543) (lf 990876586591518746) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 8781650068370359042084) (lf 4764803079)) (node (lf 11342766215) (lf 15436636262) (lf 11342766215) (lf 11342766215)) (node (lf 647235) (lf 98418102566960) (lf 647235) (lf 647235)) (node (lf 66527500738601) (lf 129751768203276) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 3277149) (lf 129757136912476) (lf 14161191059)) (node (lf 97318524477583) (lf 9298059818845317169180) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 78069889089544) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 8117306060842591354894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 1008913529116033048) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 109962706092076) (lf 2023615) (lf 2023615)) (node (lf 68725718605853) (lf 1062946276330831880) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 9932767252) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4362346525) (lf 900827139937992756) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744817) (lf 87964353036296) (lf 141300197744817) (lf 141300197744817)) (node (lf 106390194929471084095537184) (lf 5903624713299868942348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889590881) (lf 792721501253402656) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1155211) (lf 3408183) (lf 1071953475719954480) (lf 1155211)) (node (lf 89464347790445215167578120) (lf 6198817663272125448220) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1925315) (lf 14899634270) (lf 1925315) (lf 1925315)) (node (lf 1117020816129425576) (lf 9445624755439914237964) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 99516339658901) (lf 3178861) (lf 5906235460) (lf 99516339658901)) (node (lf 3288719401) (lf 9371954881531346681884) (lf 3288719401) (lf 3288719401)) (node (lf 52232775721043) (lf 891794094777597960) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056439) (lf 129751902421006) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 900805692213452828) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 116560715481146) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 122052099473416) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816699) (lf 990873288056635412) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008894837821505688) (lf 963877535526600768) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 55531042054213) (lf 130849266098184) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 7305604284502109274124) (lf 59930162520133) (lf 59930162520133)) (node (lf 1157564759124410592) (lf 999887084515262496) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 8117360116132747804708) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1008922874092453972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 806241099852414990) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099005867797004452) (lf 6493992581253686394892) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 783713206178758790) (lf 3162439) (lf 655428) (lf 783713206178758790)) (node (lf 1342130966160048162) (lf 6862963500321660567580) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695823) (lf 135805256138840) (lf 1695823) (lf 1695823)) (node (lf 68726792429613) (lf 8781650055176219508748) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 3408249) (lf 122052099637328) (lf 14429708439)) (node (lf 1466515) (lf 9297996769550045495326) (lf 1466515) (lf 1466515)) (node (lf 53332287332377) (lf 792721498568917000) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852433461) (lf 1152999578523074574) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165851) (lf 1008913529518686238) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 126457259802696) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862871) (lf 130849266401288) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975708) (lf 10335420442) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483134469) (lf 3244315) (lf 891802891542118436) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 15033983072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852041) (lf 16577200160) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394278) (lf 8191147079233580695564) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435924489) (lf 3293523) (lf 14898937936) (lf 5435924489)) (node (lf 130304007577741) (lf 8412553052910864777244) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714383) (lf 76971719622664) (lf 16040714383) (lf 16040714383)) (node (lf 9298226494919463764140) (lf 720654011610693646) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 828750302635278484) (lf 3441023) (lf 1153043558988234840) (lf 828750302635278484)) (node (lf 516135) (lf 9297996775047603634216) (lf 516135) (lf 516135)) (node (lf 14832853203) (lf 990882084149297160) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 6493992585651732906004) (lf 2089207) (lf 2089207))) (node (node (lf 122606218043535) (lf 1116985075893731368) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 136354743648356) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 6493893502061884063756) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106334) (lf 8560280126788628873242) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11811881008) (lf 11208351879)) (node (lf 11745419399) (lf 16913031292) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 1112516663121346608) (lf 876635) (lf 876635)) (node (lf 13282196222757233557544) (lf 76971183210508) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1220629) (lf 3277151) (lf 129757271130206) (lf 1220629)) (node (lf 131403519221903) (lf 116558702215196) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076821) (lf 990869989521211400) (lf 51133264076821) (lf 51133264076821)) (node (lf 1076488969238724782) (lf 7305703364793423233038) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8043618172539944263818) (lf 1135014318682636312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515577) (lf 123156845821996) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 655368) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 127553281785876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6510092321) (lf 1116999922052169780) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695649) (lf 135800692178952) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 7305577262904345001996) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238421467232) (lf 10737975328) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 3020136461) (lf 3359035) (lf 8560181059691454447664) (lf 3020136461)) (node (lf 97318121824421) (lf 8264852999531353325596) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478226382986) (lf 135802974158916) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1117020815994978472) (lf 1044912086343876620) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117110136348821) (lf 3309933) (lf 127550328864836) (lf 117110136348821)) (node (lf 4362477609) (lf 9298185919634883772444) (lf 4362477609) (lf 4362477609)) (node (lf 122609976631495) (lf 999880487445102600) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 78070694838286) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397525) (lf 963877533110681628) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526425) (lf 9298167921729048674362) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344028) (lf 108857020432392) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 720660607338283034) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1116999922857476160) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1112477078286237708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 8559982881516640485388) (lf 57731139018789) (lf 57731139018789)) (node (lf 1157563659344150720) (lf 999887084515360800) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1335435) (lf 3326221) (lf 11006574628) (lf 1335435)) (node (lf 125905424130211) (lf 1117009265149542484) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729796874311) (lf 135799216144398) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 738667310071709708) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574514024582) (lf 3293511) (lf 15570108484) (lf 7600842271574514024582)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 1112519965414375528) (lf 5436465167) (lf 5436465167)) (node (lf 13429788191944845393964) (lf 9445795892225754628108) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 18143619751945) (lf 3506553) (lf 140746079010896) (lf 18143619751945)) (node (lf 11363716797751741530148) (lf 8265096195010743402526) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526963769369) (lf 87966836064264) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114357) (lf 6493947549655459119124) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798350) (lf 1144021518340046878) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 8412724220483030745172) (lf 4228341807) (lf 4228341807)) (node (lf 122610245099679) (lf 1071977664975962120) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 127553684439066) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 999889283538616356) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646790) (lf 98417297096740) (lf 1646790) (lf 1646790)) (node (lf 1908841) (lf 9445525676248111906828) (lf 1908841) (lf 1908841))) (node (node (lf 3288604681) (lf 3359063) (lf 17180917840) (lf 3288604681)) (node (lf 129754184654988) (lf 9371783744745506291740) (lf 129754184654988) (lf 129754184654988)) (node (lf 5839167571) (lf 1062926485121237000) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 8707583856803861233678) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 878294296514854936) (lf 9445732885811436437596) (lf 1269787)) (node (lf 1515687) (lf 8265096200508301541416) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 1153011673150554120) (lf 16846151899) (lf 16846151899)) (node (lf 70926621024345) (lf 738671708655091732) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862469153) (lf 139654889193596) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332555800657) (lf 639588118269378572) (lf 53332555800657) (lf 53332555800657)) (node (lf 9408965512754617893054) (lf 90170691190816) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 891803995751956615) (lf 3440943) (lf 129754184122416) (lf 891803995751956615)) (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 655411) (lf 1794253) (lf 1794253)) (node (lf 136904835915977) (lf 1062926485121695756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801155093) (lf 3514795) (lf 130857722298476) (lf 46732801155093)) (node (lf 1071961176731410598) (lf 8265105201110486532124) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 102762974726248130400632900) (lf 1071934784021839880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 8707655914397899292686) (lf 958563) (lf 958563))) (node (node (lf 18143888236565) (lf 756690508633669660) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639541) (lf 136350985551916) (lf 8120639541) (lf 8120639541)) (node (lf 105181121517887267174711324) (lf 15570108424) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8523833435) (lf 81369229721620) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677910169) (lf 954870335869190202) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 12013043720) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140752589668512) (lf 8191020978444014092300) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002305) (lf 120957017227296) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 918820095354028164) (lf 3350935) (lf 990888681219424304) (lf 918820095354028164)) (node (lf 128104984289445) (lf 9297870667660967264284) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315529805) (lf 135805256138820) (lf 7315529805) (lf 7315529805)) (node (lf 7449960547) (lf 999876089399148556) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230218758660702340) (lf 3260783) (lf 1153043558988234820) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 136349911810076) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951382) (lf 738675003700232200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 891790796914212878) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230797) (lf 10470121500) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 123158187999296) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1044943972181000200) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 90170288537626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11208532131) (lf 954873085252239432) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848834) (lf 1112485874379390988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 107598678076773038304280612) (lf 6493974566855176880140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260675) (lf 999887084515426336) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p30455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140639d850091d7246c4755275898a1c02939c2c5052d49c691e84991aae49be05f8fda9217242c371526d803608ea935c019013149a603788c4a4cf02d46aa45c38b86156a932c8f1124a22ba8cec10f2339498e0d69261849a0b7a8ffc73b23fd497e39d81170a01209e489882691b7246446d4835906a4976491888aa48f12440378185248e48ca90cc535243147f639d91fca4b706bc913511380e20272885c23d064a0d52883c8b92216129c88348b9893a126c889482f905e22e291ed23d214d49660c18574a4af39840518efea44f175c91352558f6a169a929c7190f3549463b4838ea49f0fb4380524982f2492403f524d876e0b7a925d18511dd492622f8154a48f020c02182bca48b21fc40f48cb924a232a921c0712466003404c52418a6a169a91fc5350f56174c2d3523d8186355291dc5d50922061429a85a70aea15e43d892398e461e5291bc0cd0f3948d6066854102a948ce24880712463061403f522f8e761cdc2d0522d868e1bf431b522b88c2116c914c62b0dad1d2e3a587009073240441c52278f56169a912c3d107ae0d52911c45d08c6458618b8315005144ae8b0869ea24b16fc6c85121835e168a2d7d1210b5e16dc2df913e8b5f448489285af225544862dc85c90b82448247bc1a9035a0d522d4c8d911ed16962d484670b49488623484710b45487e08984fea37b1cdc1d991bc8f771cdc3dd521d862203bc1b8832c871b0c4c1c6521ba31e03ea90cc5d50af122ae4558458a42f480c457438d87620e324b3c3ad07b91d4e39a875289d71cd42754811922620424adc95b0112259a908c2dd04b21b4a8edc47308d6169c90885a09263476c4985215924a23c28b7c73522dd484e1bf916ea42301cc03883ab022e06ea1c4c30f02820e22907c30f071148361a0833d0375482e4998930a41314c40ce8146a40f07a41f052058192051a901c925111948060a39163102913ae33584eaa3ff045c8fec4c50a0147ee40f887f1129208e44d8913104547e646989231159221e4438889125d219648d8864a3ef037c1904877926621da791c1691e4547d677c80a521e547ce12886389107220c1e051eb875247aa195c72106ea0c44116832aa3e33cac6ea81611e4547be3038700a3db473419051b78e6a0df48db51eb849a0bf416e51e98e6a199c3a851e78e6a46da8f2c3b70dad296651a87c914b122fe396870922ba1d1c8ed88be90d701a46ab4809901221aa190c30d0641478e39b87630f6d478649588b8a3bf02ac6e14129a3aa04a28eec31106da1c9419651db92662452139c3690e5a09ca427c907109d47664428919923624628ebc7210f2d4756403891e865f0c4419751d38ec61e52139c2730e8e474642789071239473e188836d065947364318916998f02ec6634f219e4205a47a951cb8e4a1e5a8e4c725238f1d8c3cb51c59012221a8e1c5e30c2520c648d8830a3831cd438d91bf067e1d42484c7350e3e0dcc3a8482f925620ba405c80b12121b8a8dfc5e30c71218e4958862a37b1dbc3dd486d901621b419c51bb910a213648d884c91cf24cc473516ba2d645728dcc831123622128dbc7190ea146d637c8354998f029466351ad91020f02419c07100de46648d64807900e20ca8d9c3130e6e1dbc38051af86220caa8d6c07100de46b48d980bd235d46ce038806f199646c60528caca333466405080ab015238c28d7c0b1194546b6038806f19a646ae65a80a31a8d0f8e1f180a10156387a8d4c933117d469e3b187b885c732d4658841519650b86170834b05c546360ff825c9d972244414c901105136d626284e68f3b14ec0aa432986220ca23ccc79d0dce1e625dec3130ed20e4a4dbc73b0222131427f49ad8e6a1c6c8c649a786260e3230dc7230f3518564d689b70a2a269a1f1cdb5016e3b2a09ec6150dd2186a09ac13d068204d21f0c3e3067a0f825ddc33d06960a2a5c0cb8117761f1c5de51a586f60a328d1c13b027246860c0919f80de010403f519d86ee466e0ef813a91db0f541e783549007200c4765199a332030c05b8db6a3333b6405a8dbea32f01bc15c8493008602028cac8f32327244c447519186960f72462c4910082061c03f475786f21d5a42fc88d124a2312166c2cd0672217c48d8870881b0fa420644eb86fa1d5a272c4e50dd613aa8c7c6e70dee138a147c2b301010a26144833f051d46361be8754a3170dfc3ab518980e2026a8c3c71b0e9d46164918852a3070f9424285f300660fd28c0c4850be61a7240dc81b22ff2404467517d87ca12142fd803f07e9216e401885aa2f71a1c23b5179807e0f941fa821922ef224c424c8d9109145d629e870090ab249442a51738a8211da8b8c68305920a5a8b7c7190ea545b601f82650bee08528b5c6e3118245a6495890a912f248c44b51678cfa1a728b2c33910c224cc436515b87721d8c8ad5163924620d28b0c8f711b22072423c913108d457e2fa869c91bb237c46e515d897e13ca8adc7370b361f743dd51598e7209441aa515787661dbc1c85155896e027a10fc21f045e00a28a9c111027145461bb81e5026d453e39b86cf229b096431e514b977219145a346438c862e628a4c2510c6d08461ac830d04220c7a8a3c11109fd4516141827b06a9450e02d8410a2830d641e142278bc2188a10dc21b044e00a23a0c72d0e81) (ReplayFast.packedGroup 6 0xf9484b492b8962016404c492984fe0c2a492c3e710e1248e93c90549237125c889809905ae016485e84a3214d244e3778b1c922300d489048bf8a1622fa487c4b3244d243625b925a921712cc92a428f80de0a3a113c731044d189639886248c471cc431143f387ca0fca1fbc3e507ed0fe61f283f887e30f941f843f587ca0fd2279c73309e5241e399915c8e8b1cb43a247438e5a1d0a3a3c72d0e8d13d639984f48f4f1cbc3d347a58e5e1e921ffc3e707fd100e1f384028c871904321431d861a0c7218fc30d063d0c8e186832288030f9c20048fb872e4502478c17711e1237e18992509113222488348b9896a491a444c499117121fe259923e90fb222443e484191122102437c91b10dd201643f880490bb21fc42e484b90fe212a41ec87f107920b643f882c9143249445047fb924a1fea299c8df0a65230e46f88c29177237c45d483f91be20fa471c90711c52386495890a91b324ac49448d39256238243cc92b10f1210e4998842918f236449c47fd92261ff244dc913113521c649188708ff3248c3fc48b7924623ea454c92311a51b8e48886e2914f243c37148a5921a1b8a299c8c70a65130e45b84c288b3229c22c48a3914a1162450c8a308b121ce454845890e3228422c433990e60ce2437c87106711ffe437833880171ffc00547fb8ff6002a402c80500152006400800a8ffb1ff400547f98ff2002a916c3e5086617cc019921f890a4a52909c17900fe117c0aa52018e6a484a8f9c73923e547a6264921ea34f1cdc8d351c186fa47a232cc659238146fe39c91be8f3b01cc3ce51878e6a461a3abc7350ead055e039815682a701cc0a9415980e605620adc07302b5460e219918288230fa4208409780e2025a8aac07122a9027e038809ea2870fa48a147b78e6e1eda1c9c31307251efe39b87be8f731cdc3dc415580e60552266c3eb0999020e0378082810b01bc042407d80de01f23aac7350ea91d4639a87508e9f1cd43a747bd8e6e1ef206ac31701a90cb6188832c8c731ce431c514d8e72453231ec7390c7918d639c863484231c5410851498e72452231bc7390c6d18ee39c863a881f0fa4207440b87d2102a2f4c3ed0bd1081618a8204813301c404c408180de020203fc06f00fd451e39d914689fb1cec27e45058e76141227fc73b09fd140e39d8502813712dc04d46f38de648b24d6c6671359207e85d881f1c8a01bc24881852462020c84b802b0086355c14f83e5090a40742fd867d252a240621890b2903f207c853905521763194630848d118a01c402c84b12312026416282cf05ae064c0d181af11ee42f47cb90b707a619f41558531240224040fa81311aae3d3c0169120920316b42ec90bf0f421b142c888ff11af240446b512182ca4482900c15d03063d3c01a91218192480403c425d8c660972462d28b1dc9223e1aa8131064a03e2446c4af08ed14e629c9284903f415485d88c51c8a4a2c77290bb118a39141f38d57009e00b484b841b103e05744478f4f21662234478c071246d22364628e45091a0f9c7cb82ab0cfa22342ea90b70a6213c422c84011146249444c488d87ce44842008899124a23c444688a30d3e0fcc22c87770a4a133c2bb512189da13c485b84b50a6a4482946c45b08ce15d2447c15d091a319463081651f2e4aac2ec90bf21664a9426c929111f9207e6ab804f118a391401690970836207c24683e707f64a34489888f11360fcc200843f216613c428390b70baa2b1a946c48d25194aae03881a30f3a07c400c80d1079a0f4c04b92a9859e0d52481c8d91205207e4628e45091a0f9c0c18f4f055601e440f887f112a0fcc26c90b2a54f109485952a580e2068c3ce80190132025c25b84b5058a42f485b867b25471e8436252a189da13c485b929f896a14d42ea9120841301b410480e2918b0f9c462529d8baa42da94dc045047548c6037849124614a6633d86c4a52f02ac6a048c5a12e01bc4628491030a12147a7807f0106355c01e8043053e106c80e85fb0cfa4a561fa9293a32a1a72948d20307e54a3e20a8d52a51b20641558078902721fc409528b814a4a260508d56a2d30ce4371916910dd09061408354847309040098238813701c402b82d901354a1e1b6837701f14a1629b8700a20f441c25084a322514a0e29f92529a3b02d468e48758672222443a52538fe6494c3fa528186ea0f6a93fc6770cea178c31e527d8e921fda93dc43f0ce1491e0388541036a491a93bd2771c0237ac0b18e48a4ef49dc0b0816f1f3549de7ef81691ee9205e492881698d731ac6368354a4e308a4144526b87d611da92ed09b0efa429291ac0732469455e1899156a49327c44fd87c913ed233e46789011121491e9358154a46f068c91b523d8eda1eea429d25d10a5462e07f818e87230c4c1d8839096d71cd48c54b1d8dea1a3c31c86dc871f0c4c1c7409da47a128c25284a109320b9c24b92711dca42dc85d90bd00e206bc6ab927d24f639149238099013a49dc85a8019001a0b6c85f87992492269c3be8f97212e10fc20d8b1d02822daa93ed23d0932125c93884a51dca128485b84a3217a42ec173845308a2112493d8e45248e42d41529277217e1df434f88f51202233c2ae85c1216549de0d79276a4f7126493cc0b51aad48ee91f923aa4ef01c404c80550bae1eac92d85a50a7a)) (q (ReplayFast.packedGroup 6 0x1bdc0fec6e703f7139c2bd40e9830a1244041407b8012391485d8c5f18c603a435d92b50912425c1f292e508b601ec772923f125602648899055214e006400680471aae0b1420d921300663e5c33e82a50a562284438820b113223bc4458299052e1004201918107ea0fcc1c381fd03f612fc31185f911d129c6020807c8ef720d4963407b80f6355a105c489230a216c4778873258a1dea03dd0bb0cfa4b9484b92b50912002472292e3015241548a0820b00f6010c96b8a7125a64074044885d25d307e414b5141a12e00cc1f290bb256a122407480091c8a01f410582b3203a17ec974914107f14ba62448893111616a443886a10a4e4b0c85b52e5a5ca355a973c88b0a5621c2972d0bb0cfa425c1f292b509120024722803325c64b94008804100863d3c80e85fb258e222c43885250a5605547cb52e58012391495a90bb0912425c33e807f25c700cc1f2815d02f206047cb8f4f0a56032426d88ab10e220b444580e500ce0fca970c62b217145ce2599172a58b12243be869ea507243c1ec85d70f564a0a95ad0b5001239146ab80e9103e3b94024854f216e061424890bb24d201fc7a79097002200ac02183e5090a1e7480e8f97245b14c4064922ca47702a482a522d8cfa07e440288aa903f12dc921454f896648ea074c0091c8a48b477280e902ba425c40f90b525ae0a7c3bf892b214e0f9c85d8489217a19ec438854f11de222c34f92c50aae41548b880011aae106c1f940e9a17642f433d881f216a48b477280091c8a24ac85383e7256a03a484b877f25c241542448c6118ca22844558871113223f441e885d11de1a7c34e877d0bf642fc80e804300fe116c22f8099059245c400c804700aa015c6ab86c5000a0554912841b1f2e07c420081470bae162c85b52e1a176122496292d590e223ba962d2c521751dfe29585271f2e22e485b40e9a56a48b477280091c8a24ac85383e72176207c85a8489217a19ec0e0817903023e5c7a7852b019222ac438882d107a23bc44588c9028e1a7c34e877f212e00f426d85fb01ca03a42ad83f3020e14741ae831f083621a4403812aa56b207c85a80091c8a48b477290bb217a19ec14f9097256a020c03e845b001a026295ac00925aa391240fc0091c8a48b477290bb217a19ec2488185103e48cc9218d57256a00ac02184b1212e407485383e50bf6106c90f52b9a5720a5a2a7c489230a216c477854f10e54b7e34e9195258d48b685e922d25bb41540548d56a45b42ec95f84890cf60024722820b245a4b7496b522da45a355a96ed0970566407416592db83f217ec14b924b0d394b168c092c521714ae642e88aaa45b42ec33d92bf0012391410584892572425c1f28033245a42e496288ef11e621c48c985250a563e5c0aa92ab00223d3c03e92d9a58e0acc2fd901ca58b002472290bb09121a7c34e877d0bf642fc80e83d9056624a295cd0bb0cf64afc0048e45041612240bc81811f2e3d3c295802f0192425c1f284db115621c441688ef1192039434f92b902361df496281f28417082c6ab52d583024b5401e8f4e84170024722829f25ae425c024803304154b5e0ae808300fa117c008804102aa3d3c0b38f9684170024722829f212e0f9485d848925a620b496a808300fa117c0088041008605547a7901d1f2e136c06480e90416201296ac3e5217612240048e4502f206047cb8f4f0a56136c438888b11924b1c34b855ea5a7425c1f288ab0a4a14ac7cb817902aa004403e52bfa16a355c054881ea56b0a7c15780852567010c80e5291894e12ac85b81af1dc949ce1f9914189aa42ca304c2010c1123a647088e8924b05dc955492385960a5a004d141216a42ec24692891dca0aac004845108a6125c49181af034642dc7cb84a102d2429c02c92b503463e5c0c9881d102a216c8b18147000a49cc8c44923a522002685d92891dca0aac8a090b5091a00240c981a31f2e05a449188152569248e8a090b502d242ec246867d256d002685d9141216a4a24004477ba57e42fa004cee50012248a3b9c4b5096242dc853852712490026246923f217a0aac00492cb1e9e4acc03c815d02d23e5c06692ab02a614a6233877322260b4c1c740098cf6317c631881d248a16a4481885b0d3e1a743bd877f25a60b1436286c30bc20a5c14c8009074622ac29486e30a5621f490752d3812e444c02c84b5214e42dc1f3852711554b4626a83f2a5871df496185d7217d4b3e0ff8028a59b0f6418452cb82e200d403c52c98a82243a963c4db07f14b161ec90bea5871ddc3be90bf07b24b063d587f2a57316b495c52bf8a4a149c48790b68a9f153c34f488f808a223a95ec9030d854ade8b1852b256e051a95dc52710e14ae62ad84d721654ade0038870829314ac0648148a56b01e4959c039212d4ac630f8402a55f1b0c481889ea55b3d3c0bb8f96a55703340aa52958f3e13b42d25141a282125c94a92891dca06bc85b84a7094242f4853805912464a9616b9188a52b4504948d2891dca246c4914b1d963a0fca942d25503e945768ae90b2a4f302d482a525b85ae444a92ac12f02620d52928c4af0815491e316866e8c13182431385e8a47f0b5c91bc4b72225489e0ab8f96a2bb011c02c90a7254210942005141a4f2207a890c4b100b2027a883c3f907e617cc58ec413217224e6315840c9267) (ReplayFast.packedGroup 6 0x24ac85e81af03464a4434190b71f2e14c445552ad8fb61e5a13dc07b02ba355c016848700f220648c98815112e00246308c65009e106c1fa85eb25163b9448d90bd0946100c30f90b904f6489e22d84690d6509ee913828304f64a0e47b8099222601541698354a44f0c2c18283cd03b60f4c1679107813201541aa4b23898a13fa03dcd571646407403d81811e9e00bc0bc8f970192061485a852b0012124c14f82a103f241540409097001a0f9424184db16ce429c8838ee5096224ac9528193217a4504341929110721162883c07b030a42d40c08f4f053e2c8c80e909709b6120c1f281f9005e05e47cb80c90012124c02484ab100a42f444a868711e60fe25b3c3e5009e106c402889507e52c8e03d9197001123d634386b28957061485a848309561a0c971407b91ea01ec72248f59aae391493c82991dca0a7c47a891ba47e0b5c0ed830691eb42f414c8ee51aae391484b848700720a7c6308c650d0623d485a891b214e016449584b12312076c0d681a9059e0d5458ec27d0615246e0048c6118ca128c027841b12362264200840309da187430f90b904fe183c3378305061608e438f82cf05a6076c1e981e506aa01548e780ed0231246e1f2920311420fcc29584db255923d685e868305323b947229097090e00e41f2829f02ba0024247818302f63d3c7cb80c9123642e447a892b032606bc94890b7121f14c4455883d028d23d66ab9097086642f41f290a7009e23d434586890726243a48dc48f04fe183c35c830b04721e448e7490f894618fc30f84410c6a100c5b3889905261fea47ac4a3053e112485c861f0806226490183f511e717ac359486b8a4e156a3bdc4fb0231113e2fb8419089d153e44b888a8a3b17dc21983f4889f0fd430f888b112e100a224c60f0d650a669458e44811f163c46b889c81171c8c3cb407b854e4072004c54f216a01ec24b84510892002472290bb0a3a425c0458ee51236064c94881af034642f485b8f970942429c02c92a5011e3d3c14c8041057a01f214ccc6518c2022c772807b12364a4485e809b035a42ec2248451092e153c85a80091c8a147484b819303463e5c0d790b70942429c02c808f1e9e49548c492a520aa0a9416288f708a6010c1928103099e0a6447788f3230a464c14b8001220d0a6685d807b0892114424b854f216a425c0458ee51236064c94890bd03463e5c0d790b70942429c02c808f1e9e4a9482a82a50136114c6308c65258a460485f92d92171023e01e84db257e023c41b85f323262c72047c77b257d022e96e90bb0012391428e92b300f612a485b808b034e3e5c25590bd212e153c85a8453089e1124961808d203a00fc2fd81f905321a8404788ef11e61fe44239193018e032410c83f91e9e0c6426780410201023602182b300f9022e03d84a9216e12ac85e80091c8a147484b854f216a114c22490bb2566022c7a7919f0082117c03e890f217e1df40468299203a0acc96e42998bf607e4350924b052d022e85d80091c8a1474959807b095242dc25590bd212e153c85a845308a2112426d808b20aa0b1c43585fb203a010c03f845f121e42fc3be92c511de23d48c2917f0532157c1c18167244d022e2a790b5212e136c06b807b095242dc25590bd21764b0c941879901161394591491b923601ea435c03d25bd14760048e4502f23e5c0c08f4f019205742a790b500f61144224886b0326450441b9163104e464c4649097007a136c28e486b80f621ac772891b923624ac04e905490d7002472281791f2e06047a780c902ba153c85a807b08a2112484b803d09b621ac8a0883722c6209c8c988c90a3b03941f9855b0a3a42ca474c805112921ae045807a90431eac2d0454fa12e42ec0048e450922061403f8043203a17ec0068083053e49a47a7807b0a9e4a4485e8d570066125c229844f08920af40fc92a51dca12a402490b7034e48647cb877701921a842d488008a9f01ec24b80091c8a490c77284ab095242f42a790b680f742ec0048e4510423b944749097090a0f9403d81af216e068c7cb85310cfa4acc45588a31096464c95a901d007e17ec0fc83f510d6085295ac8e9001239144108ee500f6064c0d18f97035e42dc29892b5216a425c1f290bb090a19f422c8839257e3d3c020807d233e116c43985a91146464c45088fd1156217446b92b3035206b46308c65056641549629181217e42e496b814725b2015c04d9189217a0b1412c91710d861a7c2ab855500020fcc2c7841307fa103485352d9835206b447b922524aa0c943a6828107014b5e6308c65018e00144479171013642f295fc0c902ce051a95ad0bb001239144108ee511d2425c03d81af216e068c7cb8531032612449199269010600ac0218f4f053e4074499c5fb019212141f2867d03f2116445588a31072212c8c98147043203841fc48e980f6208477281af216e068c7cb8531001239140c990bb030a450485a8489107219f449984589043355c0048e4500f6064c95f88e92176122433e909707ca22ac41e91411146464c4508899104201240199183012242e405482c50596415485e92b508b6118491586d7214e1874969c41b08054ad685d8489001239148d0808325b23d3a959c29f05524acc03e514182ba05e40c08f97240a3d3a474c52b0a4e3e5c0d390b6841706940ac838f11be))) (q (q (ReplayFast.packedGroup 6 0x3d3c14f9233002600346ab92c322da407462f8c63082610fc258892b2312064c0d781a3042642cc16290b71f2e000c025804d09b2048c29887fb105620ec44980e707ee0c6c38a85f10986052c1c2838722d1130e27784c28ff70024005802d22da40740fc8d572542415413192c300de3184632884910b608548b882970bd642f433c926a84270024005802d22da4074249808303f246847a7829f2542415413192c3032606bc0d190b71f2e032429888010ff61ff4424880f106e084c03680db028d45b624982b90086021285cc02d1aae002400592a120aa42e4135916d25be2cea8b6c009001600b495090551aae42e49618493088a48ec77284b100b2020c8cb9189212e0a7c80e82c503f245b44228849230a224c14b844d0a3948ee0168d570012002c950923aa58700240168493001600ac018808505724072952c68711194a8624982b701054a7638f92e2a52303e439580faa50b17642bc5279896e4a92939c4a30c3e0ffa564c6a9061525be8fd83f492c31a2c491c6890e01227607c80fb0e5646ba227c23704761844196429989e21002081c68303f2248a016ce451aae040c14c844f005a49e240ec5390e021a2c23b477380e212dc343860f25ad00b60058c6118ca1dcc85a848b005a429c49592c3035a06a40d191451f2e05a44b0806912dd00b63b990b5091631946309141217a00b41f384a3103a222c84b841b24e51dce6328c610012450485e800b113a12c402c92e512564624205901d032606b40d781a903464a4416282cf09da1a0c0fc82a706aa42dc7cb829707a614c442c883911ae1dcc2c78f4f0b5a4a1244ec009091e31946309141217a01c4016800b214e0f9c02784a3254e425c24390b32542100444c889d1136480c46b83f507e617ac26784d91e9e23c47cb8ac925e219e423888a30aea14c494e52f1891e3184632892507da11dc29292ee95930024247800b08ce12d42ba90b70b5a1764298858d0f4242fa227c2990206355c722844f159249e2976c5eb07e92b2697690b52172002c0048c6118ca429c027842725e242f434384b7247e0b5c04d81a311ee1b5c84b8f9707a646fc0b4830715920ad42fb901ca5e30f9c005877f0916128c30f840311324bbe34188a0889f39146ab8103053249e422792ed896201644959189081a102c95281af03520b3c3ebc6370df613fa227cd5721724b7c0168009214e013c84b84870fae407428e888b112e113c85e8687096e48fc16b81af0dae42dc30e84a10805113e251844e8faf429c004848f21721f5c85e8687096e0b5c04d868525d746fc36b47d787ce0024247800b0946187c34184031132227c90188a1118e0fcc29284cf0aea15ec2d685d50bb21ddc85990b7217e1e8439f87d6a4531a1c2579228a5cb183c24782b504fe1ae433b82390f221e3c971c3730ea54b7e21d90b2a5bb008c11d529ba5360cb296cc4ed0801040e7228d57087e111c84b83e5090e0a64961927881fb040c00880fca5af182449252c380b212c40048c6118ca4a944959189217a06b40d781a903460b1416792910d06451485b8f9711ee14c41e988730616216c14f82b5052e07e480e526b8c5617a449252058a861c028a0d23f05ae026c0d681a911ee45141e98308924b123c35788e98f221e2429c926b0e0123860d18924918b0ebc46f481d80161dfc245868310e11dce0b292048d0b1a1c15a86b28093120c02444d389624622255c4d907e511563c58700852b123c13dc78f0d5d01ee2fb83f48093136c1f9400b801600240249197203a355c0c08f4f005e061485a81791f2e14ac064807b02ba1a4c6308c5f18c631940fc827b214e12c402c892b2312064c0d782c5228242dc41d883722c6212442d88c9052a0a5c1c28387089a115434186850ffa42f4025804d01364a9447b905506ae098c3ff82150426236438a88e109a6157c2ad85b30f0109ee0058009232e40740fc8d5703023d3c0178185216a05e47cb80c9212e120c26d8b668093002c0c290b503023d3c772909709b6120c6ab8049005e05e47cb80c9095642f491d80090d0e0f9424982b7232e1acc80e85eb03f223a41fc400b84f6355c722800b053212c402c8773217a4a9493c4773805a1a0c93c84b100b24624162807b02ba002415a901d125607e40c981af03460a5c85b8f9710b246142988839102a051c03c80c909163d3c0c190b485332314722400b84f6355c722802d00f6057400590bd05323b9484b848700f220648c992790012318463282b5247e0b5c80e81db035a06a4184851d228a42e2005cd571c8a49e40ae807b1aae39149458ee5214e128c341804f07ce09ec0168009056a40740fc800b00f2207440a877310b61fe4438829b052e05141628f970346444a005c1f900f6355c9458ee5214e128c341804f07ce00b4245800b216a0b140c1817b052e3d3c7cb915d90ae03243fe400b9aae429c02783e7005a0574225848b216a060c0bd8f4f1f2e03243fd800b113220e40a3819322ba025a3b9c07b103a205442d87f905361dcc24590b5030605ec7a792b581923e5a3b9c77310e242d40a2817b1f2d4ace3fb87f525131d8c3df524587661dbc3df427b9aae391484b827b24f147be30691ee9237178c31b48a58bfe238c452427b80f605746ab802d090e01e492283e504f6429c9448ee51236) (ReplayFast.packedGroup 6 0x4be61dc87bea5ef171425e454d8a9a1a6297ac5fb20554bce2668960a5e315d42be85250eee4bbe43888ef0d3d0a3e021828ea44311a491085a107721ee2972c84f10cd45ce8b992aaa5c70ec446f52e1835e07ca96fc4710d654b5e29d8574a5ab11c42ba52c380aa23b295ec74323b20f0a95ac5d310414ac60608002a46b06149504821896620828aec45922fe156285ec177034e4aaa491c7350cdd206635c86b30eca248a3fec2a703f201e43fe8818a17712d40d78098a17312d48ae50b7835e07c285ac78f0bb215e423886aea15b1bec34850a787b20c2a47cc8711159212e154847f0cfa17d434e8215109623e284bc3870cf6460282ac8ad097940763c785729aaf127c6ab421583f208527edc89b11613e5e34382d7096e026c97586b29e9f02dc0014ee5a4f2015c180490f8192243a6abc499093612747ec90b120a63b8c8568901835e48fa40fc8b109790c0691f82d711ee0f4c13e83009003030465742099c9a058e05b8d5e814f0294031c0ab195d000e6ab90971202000c7ed8063103e029c24890b502c63e5c22f815d02da3d3c06681590706425c0198493217611e433e90b920aa200480e81f90bf60aa41044801903e018c0ae808c814f018c0ae881f233e029a3b7c6870db1029e053876f09620fa403180031fb63d3c0b690b502be3e5c0ae881f00fe14ec40f806f08ee018c0ae80110f3a05640d988008edf000c7ed80631e9e057c7cb816d216a14ec84b803302ba207c853841b1dca00440218159203a0e0c05f80830ede4152772c06302ba01fc40f439f836a48d20c3c7292179018e6ab9097103e000c7ed806309223b941cf90b480c7061c40f919f00c542ce95e88729dcb207c24890b508be061c77280630a56149c7cb90b7036a4aaa722c2af0cf64b547224187903e018c0c390b502fa3e5c29580031fb6355c84b839f873e42ca8bbd1770429319601480ed047d170e1528c64873f00cc24184d50862170c46783f2859b0e7c16652a989464bba953c54f07e94a9643581b7836e0262937c5e30e0149ae25a809887f300fc2fd83f8a4c719f443851819136228a10cc3f9099e086285ec233235d20de33e88a0904f1eac36948118cfa0a9414b480d892205fc03f45b58906136c02488cf0b69112e1af8742853b064c0a340e38be6487a031cf4f212e00f440f80031fb6355c14e90b500c612440088043203a112c05f905501c605fc29d815901060e0c3b7c29f056e42ec24285fb0cfa07e4104c29b023f214c1fa40e39aae000c7ed844b1dca3d3c84b8f9701c6013c853892b032642cc016c0c9007a00b2071cf4f0192355c0018fdb0896207c14e80630086407400a800d216a1244772811f212e00f41f2806f041220dc42b876f216e12d429a918908ee0b1433c81f9052e1fe4406882500da083407142098192204441382090ff9112e6ab8901212d00b6016896f104a112c8b1814689e712141f9429d9aae425c7a7829d1202012214ecd5700063f6c05f9055212e3d3c26d84831dca047c01e88931122216c414917f01ca16d40638005019242dc7cb84b5036a1504889925b02b60b1485e83830d060a72031cee51aae3d3c84b803d07ca207c0018fdb216a12448c084b100b202fc03f8081231241540bf829f056e0acc7cb90bb203a032424285fb03f213cc42b91930ffa018c1fa523b8af215d439187650e01460640f90b50922355c7a79097007a0f940018fdb214e013c20d80bf00fe020482a817f056e0acc7cb90bb203a032424281f90bf6201444a83f48edf03243b7517387620562024c03d009145a615b8080a2bb06d42a08099222611dc00c82d31002056a772cd57014f000c7ed80a71dc942e6001926e8b8713542e14e458bf63912765c1170a05391633d869c90bf13c4291c3f310be148a632c67d2301318e2988c61894e21c2435c09910d6462262fc371065925be26c802d1d960fca49cc96f00f120b641688d0918326943278a0e837306dc0dc835490d70ed495444c98992140241dc193013116d62da886a905703340ac481f9c8a000c7ed80b31aad203e23b815910031dc41c747fb89ee133210cc0c7000a040418c82188eff088c014476f832e17c6298814689e70b1416b90bd09df1a0c14b44c3896e02621fbc05500ae0d521c3c4a325610e1625f84f309c24784460431b82b6052e1d9876f071d039e00d823c809b0fa4952402d89b200b2025c05d06a900b609080e480171a1c039917280130dc409d40038012002c01692a122da039c85a804d051248ec77292330006012c00690a7042612c449592632311039e005802d0012355c95080e70826052c853923b1dca12c402c892b231210340d6909704b210cc97082de842712bc49c414ba54e355a073c00b005a00242498d572586039c853923b1dca1dfc49591a10326068c7a790971f2e136c24192bf106a0fca073c00b005a00242498d57258645b480e83e7009e48ec7728213234201fc7a78011001a425c26d8099090607e42338b6702aa4ad2026c009001600b495090b924763b94919800d0006012c85384b11256462420681ad0c5618bc16f404b8012002c016916d203a124c04181f9212e0f948d08f4f053e48cc0088d5725864a8482a804f254e084c40f879d217a3e5c8ae917080070024016800b0926020c84b83e52342)) (q (ReplayFast.packedGroup 6 0x217a9eac52718c1038e1f280e2a7a7109c1c353d183be4d7a36dc4ad096618d236ac6db08d21b528e6d3c1239a112a9e7c49301094b3e06681528da30fa402e92ce8533128414c46cb8d961b4423b47838eba1e0a9e6c07300de49da096c58502594f2e03780711c92029477440f58e5603d462f4a2381de288a8edc47308d6476c0ef85a6a7931c1c32793c786d21d0a092c06502494f1635d87a4a7470e8c9d1521188ea11ac038921105c14f0e08b81be910f1c44190478186ca1c143ae83c5110e1e029e0c70b063d4efe1b693bd8e4a46ba9ddc7e906f245ba9dccef3014a394a9d6c0b727594ede0448eb2a76b03bc09b53b381de06229b4c2a91c21018e0318db89e1f1c2c9b44ce199c2373405b8f0ea76315b43cc4eab816e3aaa9d7cdb9016e33329d6d28b19994eae1db87bca75301dc6dc53a78eb61e9a9d2c3af0db146e68dc81249f6b1d843d3419983323ed252cca5914a54e8e3b085870f4d4e7638f939ca7430eac1ef539f86e60cb29cec3730ea93c4e1b9871f235d285e23a8463056a1ad24c3c987147a155c50b4a2380e601bc51141978dee1ee20cac1951d6e065c7894195833a06547ff4a238312079c0c780ef08e6118c1b8832d26161cac2b94987930e154c2aa8a22930f25cc2a88986a737464c451539980de01c49cc8cb71ce202ac6e05399a73202dc0528cd4a7333c149cbc0a11b054e561f483eb2411259e1bc87e312cd484e0d18179242601fc00c845b01311ebe3d781b10b4d45c60fc9170a72712c402c892b0816064c276858ea48712d40d7924286530dc41945391818a3fca363c059116a1b1c48184570d814cf623e933ca20713b420850eba1d6440c9c7c2d709a54e3605b90f491f323e425e52d9a5b216aa948d29109c603ea936c00d24d94abe48186c4920b128c957937490bb1b0c42e8904a717178c31a5389823616b40f9538781a206840aa538580b2084a9c1c6110c161c02363c4b1116a22b448188a90b2216340c984ed013e1044162861d0d8d4e060ee892aa1fb127424d90fca5bf117c96f537f893a11ec024921725ed21d618783a110e918962f08624a5a310c496848a58cf61a04452537d8d0e123c981923d08ed4dee3078493057223d2047c425009e13c40478400a6f300cc216932aa6ef121c01c83f2a6eb013c201537387e64dc64678558a6df0ea416f536d813207cc02a805724494dae08b84fea03b183c3584907834624aa1c8c1af12550b3629a85d320390a6e166829a866b0d741c8412d821a241a092c12d066a04929b4c35f0e89012e02d804aa5af05fc96b53678046004c07f536584da47468e8874689c312fc2705361875606f41a083de84e7193c139511ba2364d946c584291ae5446e88d936121f14d96218843721e922361f4888ca6c70164258840aa6c310b42148d94a6bf0ddc1ef52098222140278ec34d067a04ea073c00d01cd0ec60ac815507620e3a77dc02304793b4e06492089da3159c39187929d8f166c1dc87bc8beb17d47638ed10be63b4a2fac5f50bee17ec78e45f59df617d477c486f8e5a0dac083886e9d573aac0508d06a1bb0ad49834f0b8556437266ecf0b016e33729aec62b0dae0b7402c84ff08212d5e5ab84bb169d49f63c6927c9eb33d6426c90c4a6b710dc218842521c944169ad9105085a439a9adc41b084243ba1c2c5850709307e009807e8d4710c421290e88d371a6c22686a297e7307c5f980b11811307e05180bd183d305e06180ab182d46c69a5935b1ad146ae24285f308560fd28ccc6070a71332e8cc8ccb236246aa841c63108213b7e39c87370db939e676f8e3b1b9202c473c4edfa6ba420c0528edea6bb02f40518f0a9c4b38942fd8e9a8dc71b8c73b847b1cb91b8e243848121e5024640486e280a301442528090a6b710cc21390e4a36302c48d85359893616dc25e5347807a4caa9a2d3472689112e385844aa6af192457d535590ee249a9a9c47108ce4d4639c87370da54d3e02d840ca69b011407c4423a6964d3421184271b054d369a59105087635da9a5c41f087210d46bc53498cbe1d525b4cb691596050458d5347a68e2d1c3288bb6a68f194c3268b42a68b2cec5c9864f17314d0e33d849d10e14d063d586d8a67f064c2768592a67b149c24d88a08afb014420145778aee117c2be414f8ed2053a2b0d17f0ac142e60da90b9003a0262971c15925c6055299dc8a9111544ae1bd828a891b12348958078a67305ec3ce52bf8a564afa2afc8cf0abd234641e88d0a66f04c41e981f4a66b0fcc467855aa66712f4998c837115d4cbe19f8138a65b124c8cf420b84160552995c47b07e54ca633e829aa64f013c2005325806610c42555169892645a2991c7bd0f6e0cf435cc6e70ea51ac635884610d714c8620a841b1b054c7e12c8636a63b0d4431c452180d6194c2908272a2c315040ab42538052458412983548ecb1d943b38476a6370e943d253198c82089a665d1991946332c05e8cd2a62f003400d823ea62b0b6c0d69112a62712440c28574a6231c2c3a344d380b2134a987c70f06c647da986c5150e894c2e392921c8723037c093414f829e0e42984c49b097a47e42c653078d0e1ad2982c7630f754c0e29a9301896611da97fc4b70dad425e1f39096a5fb16c425e4e4f816e393a32ac6551006227a97dc2b30109) (ReplayFast.packedGroup 6 0x510e223840c8d3f19f4152869ea883031468c543f8b62348aa1ec62b0821232e33d869e8d2b115c90188cb07e21a542ac543b804608fa415c17d105550e62cc85dea86f0fa421e46dd8c3a1e7c36e54358242148a4b7c0c902be25baa19c52b262150c62df852b2837506c25e542f8cf60aba8b3c8ad26b11a6e44985a90d35204633e9167243e23bc0009185102145de2fd9176a85b0eac1ed542b8bf6507a46ac83711a90abe01f85fb055e487a8b5c311062a08f2291c03d09b2148a03dc03f00f5014e029916aa8530b14a115427a23222b2a12d17d1126216ca11c67d05524ba22e1c5f30cfa0a942e18001243d508690b917ca83f19ec90f541da6b2485c98a45c38b86492c40845bd893616f425e5409896250229efc4b5036a4f7c0ad5167854a459a6bbd105261a35da977c67b25dd39162988e44a23b0abc33e911c9c8b0f94722541ba62222b2120c27904815056068815aa23b4474a0a54198c5a463288ed24b25d136366c68431223921e66c38431222d1ffe90788790ffd505e29d8156817f32d470380bf1c6150562fd82af0d393e964958fa509a5504ea099415083210cc6bb5415a212106c6c45413885a10ac20a8d7ea8230b4c88983ab060d1dfe11a877ea5bb004496e540f84fa0c9411c481b890e00e40b4940f103601e20dbc055036d503e29581690ab9503639b873b035e16aa941c45f08e21ad2435d28306a2015c435540b80b224ac0d4886aa8131ce439d80590821309e15a860f04fe248c11c8311184d501e7ef81711e51501626284e2a80712743cec5c9097907f60d188f10a7605ec3ce81570032034ca00838f11be07f2a00c2d3035a025a9ffc52b0a4e343241ac049106a4afa89ec49d093644f26c0c49d093236026d4c5b10b8a36a29fec3d900c1309e9138c27059e0b4c8838c9387a60a0c1854c27a312444c1828055035a4512612cc2709b613546124c27984e1364649411585ae4f5c9498687096e1b6408a83070df20f643dd53fb809247ec94853f983f245da277c1f909dd2076247881ca2f3116c8bc53f7893a12f29fac4a3264d4fce3418c62a233126c6c1c53110e110be6c18431085e36226c1d1190866360a630c5270d0631829f8c04f070d4fbe24e849922214fb625a81b501314fa60bd81a30f3a4f7e00c8098a40b151490253d7896a06bc88953d18a0216aa9e0c729235d4dd637386f50c2d4bfe02c892b26b61042883c8f7220d045616b84b70d0e4bfc93c86d9060a0c1c889811507720dd48ac535b8e76045c1aa49238e72248a9a4c66906154d1e3b187df0f2d22de45b88aca547129c951534387a60c2a990c7210c2d4c5626c9346a14b044c8525177807e45da3fec0370ff92d9e0198b6692df00f44b747818fa21e02047c4a1011d4c4623f9342a16b123c85a52f7893a4bda016c15f005947361af91cc930f05744c347af8bae1eba968c03325a144169ad9104a61b105c99046a388761a8a97fc2d725fd4bd6384930c8a3b00c428e477b80b61dea224c2b508914b1e01e92c6a5970eac9e8412d8a0e04b22bec35f27811296252857c9f6b0e8c7da5083895e420a964c71d26910fe624283f8a5370d7c9885293896e4c52948c48b2595496e0d392c88293059c0a4521f890a4a4c1fa51e98fce48028f2c11123f918263468608a3831cec8f44c218e3647025f7cbef184145e623486b4a1c723f436250e1a53608e21c3c419070d436e90b83f4a1a70ea417250c98a4e163a85fc2a72571429608884f92521418e3948612991f47943694bef991e02ac5f7502b893210849ba4fe9a42e12f22dac16d0b693e961da82de9ebb183c11d4ef386fe1d4a729c8af0979359626b855a908f10548be40619aca4f7c7f493e91ca601847d2817927ae3bcc0d192130022003418cc15508ce0262030d0a500c211ec85f40c7908e215a030c06120c6030c85f4061a192436c4498849214a00cc18c902b018e438403085fb055201a410a40c7a7d2394c9ef8fe9214a124c91a91a1018d0c669f48e5327be3fa48528043011a48c40c080c7a1a6136c7ae4061a192436c44988491116133c9f48e5327be3fa4852803307ca07e42fd82a9042a45e403083190ff2031c0648f5d0082060408050dba7d2394c9ef8fe9214a00cc001842d01860fd483190e31eba136c8698491246a0a3c86d50e3a7d2394c9ef8fe9214a0604996808d21b74bd487050c9a14a00cc86d83f30862432286dd3e91ca6429401983e51116000c21680c320c64fbc81590db21a6496c0ae92a121c217ec154867d243d436e061906327da3bcc9f48e5327be3fa485283e52466490c91a800d21b6438493c85312686438a92dd3ed1de6000c0619063112245fc44593df1fd242941f2852b0ab612e42d8887121b61a0c25a81af24b6438a9f7d3e91ca6000c0619063112245fc44593df1fd242941f28043232e023491890e102ba434c33e852b10e212e42ad53ed815642fa9f5c4a721654fa605b90bea7cf03ac01453e58ac611da9f1d14506154f8694e8676a49f0fac92753df818242fa41dc04710754f7600880150f3a06cc40753db85721ada1cfc17d073d212e018884aa7b30f9c29384a110e1425e36b86d507721a3c2cd87ba884f109c84b484b84d2212a85ec54121794b5e24892d6a2ef45dc1fa53d7800602ac6b2485f8246)))) (q (q (q (ReplayFast.packedGroup 6 0x423c62a8f8f18a64fbc33d8143030201f414f921f0bf6405c44783af16d1163e7c6908b210e41cc295849d0cf650cca2b88ad113223f425e93270d8a16b494a4559806611ec1f284b70ab200340218041063242ec04c918903260b14408849b0b1e16dc3d78f1f17863cda3d7d3250a46224c27684f110b6512ca1190108b1f3e3480a87af1e91156623d855920b6126c45385b728d248cc909809b252612dc1f28c551f1e314c2989107121a148c7a5818124aa170c0c988d50b1d148e0918522921b12dc27684f128b641d2453d233210e149c2d8849b114d1566919847b035e0e4421f8c4f16324b4426a85bf1122464c8bf88b118a2468422f890d0ab1314623d84e5170e175c2acc4bd08a212642ac877d20f52c66919921301364a4c25b847b18aa3e3c6299075220e126433e8d4f028700cc1f284e51e961364091932501922c64445889110e220a40a180e4989f12dc0db8391035e48cc909809b252611ec1f29087189e31447c6907306aa14ac24c867d1146464c0248f491a9f060492a85c29a9b030c82f4d1387ca40648488f9122fa17ec33d888b243e50cc14f80e92119341602488cf01390a7614e892a8633003400881a302f20c62408d42520311ebe29882a912651a7e33e921e8b87026400c80f906da07b204ec52b09b6059c2ad4001a8a20abc23d83e5013a1a7ca3680011aa235242e1800d008642ec69688111a99170e90992331a0250c46a54001813a1a7c23d8001001a010c02090bb27f2170c9ac88af240645f498a8ce68b87365ca178d3480031a7c04e847b07ca484c91985c300024bbc97e9469115a3424a198d968003484ca3684b5035e0e4485d93d7008e015c162847b07ca0b7c1db80010a4a14ac3d78d111a1234146898d4f2805170e91992130d3e027423d83e51b3e363c685867b1b2a170c6cc4d95a4661a7c04e946d08f60f9425a81af072242ec0db93d71af6011c02b82df067a0edc1d48d4f097a16b40f985a708be468a6a7c8af115a20dc44b852525b12fa66868be91a1f11ec1f292fd28d222b47c6943321152fa68448f91212216fca198be89a1b421c846913d1f1e423c2db853128352fa624e90548d3f027423d8daf28da365434f800d008242ec67d941d1b491a7e23d83e5242648cc6878d9d0a561a7a5f3d21726551a7e2df868311f1027625b809d1a9e1a7c0068043231234b416294248d3f352490992331a02352c29585bf0d3e01646a28499114f11ec1f293328d3f42eca348d4c813b12dc23d8d61013a003402190bb013246240d182c50d3e38ea408d42126b11a7e23d83e50cfa447469a8cff0b87509c9ac409d88f60f9491985c3008e016404e869f114e363c6bd93591fb60a6234fd213102211ec1f2869f1b224ffc729469fa7ae0b1423d867d054a0004292852b121a342468985bf258a499425e4001854a19f423d83e5106e21c495c88af11de222c00084bd24461a7a408d2331ab5170e919921308f60f9485d85c3093620449ff93309023363ca358d0a8b8712dc8c482c5013206a40c990bb2466484c04d92931a1a2fa45f38d990b8638ec1528835220e09044088cf70bd6060444783251df54cc699892fc9ca720dc2df8e52a8db127424d8d810722369a977d2ef093a369a9fccd39285e369a977c47b07ca369c6868d990cf60b242959433054a4ae444588ad25de000425e92238aa24caa40fc5ad103d38fe39d87370b4938ee88e8d388b87170c6d14cbf85921a0c0fc92b897eb11ec304c5f705424fe2157c2af085a10a465b42afa8a20abc3048499093638bc1c88e368c130abc6568e331c7651443048e3717ea51a471a4bf5855e38cca288e3b195a182471b847b26b238ec3048e3708f60f944579203264a37444788de90a6220da304c47b0c1238d42df8fe925a118260d784b5253e175429a84ed0b4e1e7c3048e3d17ea4c9c1c88e2e97eb227c4819299058a4f5a304c1af096a175429a85a7253e13b40198bff08f62fd448587b11c7e172425e88af115a480c44b917d26f2460c99283f5264e385c2678e391ba217ac717818300b213dc27d862b224215d416c860897eb06bc43f4bc38cfa14c43a5d39b22f90abe06182ae8c13182434a8bf5008a488a34ac35504821d2c33742afa8a232fc65b869519722f0c655867d055d1a5623d83e50b7e1354a348cbb217601646598499097a22bc45692030d2a4c5465290bd10e214ac653546989aa16fc23d83e526b222bc34a933c978732dc5e08bc308f651a400c804700aa015c02c8cb3093251b444c889b240622c498a9359097a329465d85c9030612d429a8cc30f5e223aa36c299080232ec276929ea8d332dc23d83e528d232944788ca7217632eca35c49b26b214c4998546988f64c548c988b126b242ec65d52fd89364bf2a33c7df234d4ce60d19338a8cb22c49ac54639fd20122a30c0f5065a1c942bb545f87520f72a28d4510005465624283f5232a1a82a2ec04f0531516e02c944aa8b3196c20854578cf6128c450545589064b4205fd451017d514e1d687bca89f19ec2fd82a9243d229e2d88527266514ce29988a6a89b513ca265451a89a5104a27c0c11f915136a208d40a86b13c4a1a45618ac222423b8c7710725512e2059449882218ac22354478c661042a20c0c328813ff626d84d91ff9511680080491e61) (ReplayFast.packedGroup 6 0x4ce20cbc2c505561a4c03a84310582065a218d17d10a613ba0cbcd4f281212c4649819728150c7669f80b7208902460018091082e0aac05b8091007219f418e4417885610a42168d92863b038c6af42b186d24d920cbcc41016e2f52048c091032e353c1588f490a46104c9c2852e8563148c1c884168123065c3be87c11a9e00e4158827f0556024418e843f08620b5c25b923f25261be418481a90cf20f4c8ca85eb0c5910c60cb82ab01220c7421f877d0a921f0434984310bb6369c2d98799172110c60cb82ab05621df43e08d4f007234742f58d94863b1df46a783911256134c0d182d71b4e16cc40d8d11016e3ec2048c2ab056200e435d8091283d0ac60cb877d0f82353c01c82b1063a10c425b86f90b7219e42fd919488631df434d8d3c863b1df401c848707ca19eca0f88cb0bf6123447785a902ba05a49ea88b51a724bdc45c8f828563065c158831d207602dc69a431d8efa00e424385c109aa13cc03b8560832f0c742098d4f032e4e142914197863a104c3e08d4f090e0f940cb84170a4614bc3d084b11256134c02c8d0d081a19ec253819303460b14276861d2546204447f843111ae16ec2c9452f9b1a10a42168d968a474c348828d77085235e220bc879085210b46c84197872244140cb8416863b1f046a780390556148c13f831d05ae12dc91f92930df2134c18481a90cf20f4c21f862d0bd6487a18ec2ab00720c7434f4091800619ec6a787c10bd63474243849d016e02446ae843f0f42410426988b5058a4aba18ec31d202914b605b8d62863b353c29182ab0bd61f0468e88b7087e222400180918cf617bc2fc85eb04fe081c3e08039090e0f9405b8d5d0f4241042dd88af116a22b440b92031142240c463852f00f213cc29688a70d821874339873d253a4c8c3ec8b65167a0d8418680e101220c7245bcd4f090e134c16288b7202b3d3c6b148b7800619ec24e80b71aba410445b92a29a3b09fc85d8391001a006c21f93e104791be616b93d725264d4437c86d88a470aac6a78693007201d429182d70b7217ec8be889310920b0468e83048df3450437c87ba8b7316e405b8d37988631048a045b997ae2f548a044aba806485c25545238556410c82a87c11a9e00e4243867b283e17ec83a9015111234e469b903d207634cc81b85b91f5a13c447885231e7934de24383e50b7602dc25e8d351a6e22bc456920318c612ac67f88f119cd41d601c941f0bf619ec3e08d4f090e0f941c8892b09a634e40d181ad058a0bec25387a10f7a4a8c5c288fd1206485441b88b5119614c43e984bd1f05410e155904320ab19f401c921f0bf634f26d3d129016e369a821c2ab20862d3a80ac19720292d3e21f8b4ea08700e4a0f85fb0f82353c1c8892b035a1ef469c87a116c134e681f80b71a7141062dd84bc832f17540cb50159a6e02dc81e4d3da08602dc69e4fada02a121c1f28fad016e51747c188990a62515a80ac0b7207d3eb605b9036832f42ec94f81af0a6a12d49eb80550a02169c16981969f4b121c94891fb258d220e43188829e93129c7a44f938efa232a316c6710cee248c31687530dda0d527c8c72918bd3e3e16292a29e931df433d848707ca16cc29393d522ba23bc1f78f489f1b4b9c0244beb97da2fac1aa44fb809613ec2084f4b8a321d1a7a4c67b0d313cbe39b86d49e5b17ec2f990249e3f1a7422984bc8027008c00981009df7149c6ae469b8bf61a6c8be4e53a60a1b62722c7350e6e1fd271dc1f5021e07c22a6c67b27ee15349884daf89aa136c7b64d178cf600e424383e527f6135479e84f3111621c49ea852b207e42f47c14213895e18ac109934f1a2e45126d2d20502b512a625492ba9b3b237c0a587f29a9f4a2c6a74d958cfa46526a7cf4f199935362fd917d1126212442d94290612347612f8214842712bc31582130cea4d3c02e874d06aa345e16a87ad0da9344e33b86750bc61862687c25704a5343602c840a882f363c20b8d7a98ab3cb426a8f2e914f1cbc39886c08003000c00080b71a82229c0014c538166351a628cb191115313e0bd941697d3060c2bb4b198942360a486c0b91a39242e1f682010051235618880fe8d0317ec2f990408a5f1a042978870914b1c8430c4559893a1562417c0b70176345a33fc67f11491386093882f09c123461b68354914f02f400044319f5a10c468348118a624faa3d7c059096210343a5c4d304b23e9218cc319242500060008002895700f425546c38246059c07243af819e138a157c5d50a6a242a0a1c6cf0cdd0006a2882af000210b42148d49082a10a4216847b075e050c36180430632446c684946d1b2e36447228d348d8710b4214841502860ebc209847b07ca484c88d8d791a1251b46cb8d9100b212c4269840d0a6219ec162861d2165163e04e88d1257d156633d86c2875f10542158429085a104c6c993851af1050e1c88d7880035144157847b07ca00040198d4d018615640a1800d00860c6485d8d1309360ebc2c780e91a1e34322c7c29f0b1e3e4ca158f7c8b1f19f424d847b07ca360c8b343af87ca3e3484590150a6219ec3a541439a9a030c2ac847b07ca484c9198be92466484c6a680c30ab211ec1f284b5035e0e4485d81b727ae006402b82c50b1e050c96885bf232622c425e849d093241e20a1c3e508f60b142c7843f0066)) (q (ReplayFast.packedGroup 6 0x346ae84b523120b14a128d2e870f31046974053800604848cb828f08b611e422f84910d8216241c38053082a108468d43879e563ccc6728c931e61014e02990031fe6349c2a7900880a70f9c53283871a4a346c5e88bcf0be6014c0248893111616a42a643878cf60f9c1c38ff10c3e34344828899084e0b1499e8c54870f0f9c64994451116225ca198c6127ea3dec276838694cb40046908c931fd916263608f2902420acc021827f0d221b04147849108f2000c1f38a651a42346c5e9841500924dfc4458d2b18c216240db8d2294cb000c09086c114ca3f5c210828f0922117c23c845b011a01244459193112e22c49fa92fd09da062c1c3c3871fc1299609086c1051e12447ef46c182420a3c248845f08f2116c8cb80030d82030425183e719da33ec67a84150cf6171c25e88af115a4cf444b943319ee338c1c393ed09da011c20046c180060304947812100060304251828f092211e46a98d5b0bdb171ca31454f8092153c686458984fe29921c3c1b5070e4f7a26ec37128c10e1e0a585aa80a71a0c30f803d082a11ec25183e7115e22d445692032552240c44b932b07ea4c5426086c1070e49cc26e85ed0ebe16240294a6592520c1416788ec8b9712d495244cb817602dc68d4121800629a42658cdd07f604d421f80c1082a11ec6528cb70b960484a1a84ab09b2299c65d8cc314ca174c2724a698996337420a83fb1952373c09a843f1c12048c53444cb8176132a244c47f25ee49942444c5188423144a2e4d118f1e1ac2686c04f27a5337666e8d0d1fd602dc7014d0d99ba02cc0608e5699bb35a468d80bb1961195620d85f70c3e09a432a93f0998f391ca2e8e4a884f013c2518426891312247c94c93a306153c9f84c91892201c4406853b02fe4f7262ac52b1fde3154889426d86d209b262ac1b51eed217634181f9217d16f623f85bc89df1a0c42e84ee98a3226ca3241118222140a621c5df176106de25a81b6988300fca154bf1807e513a378c6f10c2d2fae1f6845d08de1ad499086b2823f00fc08f84ee97ab11ec2418e728d6f127424d8e9682cb05947cd45658aca1ada5c8c3d90bb207d20b7c16b02de3d4a5b2d3c1277a1ac25a7c3f31ffa315259ec4d91fb92cee48186c096370e3c0ad48ff8dde46d243cc2ab10f123560ad818e91a32e645cb86491675231e24792589173340c0b28cea916f3e840b490ce914f20a496e4879854e409a414c27d04ee0d52072c049112245fc41484db106a032404e819327120392429c12309b22992426d201277607d240dc7630e321e5a408cda91b3216ec6d047d98a5e1f644084817854e3f123ecc0a50fb120462978cdc8fb302846c546f9a53a1d4c38d823c8d3f0eb436c468185a21a0234dc31711a91a461888315046d1a0616a83548bdf01541d585ee8ce7451418246719fbe3f649ec8fe08bdf248c2f7462da2de1d4c38e857a8c5301148b5801b00aa442a2fcd4251f8d17be11e85c1862223422dcc1f9265114be00180bb0122132e05b8d18892b06d4681443180ae506220bc7e725390c7690192ec832f02dc6634163814a3322048cd4f0122134c2918162812302440b180c7882e10ba048cd4f05a60b5c167816308261a4c03a809104fe14bc1ec8929018e000c2168523096250245ed940a818f01c41a083430e9a49fc2588391125601640d181968123353c16281630d2600e4048825f055610c40638c410639031e2fd9423018e0852218c2f90d2610b418e86930dda1bf45ea86190bf62d6a18ec41305060b3c2dc892b0a4502466a782d3059e058c20986930556024429184b1072250244958d0d035213fc37586ff1a261d348834091858a058c0488487063a19f496d431d9a7e10b48224163863a353c0b1923f0352068c16b93d709a64a4c04d852f07b24b34155843104fa19f40018039016e038c5f544318072121c1f2867d1a9a10c43408f83206e40fc62883f4886300e405b80e31a750c766a7816305560b5c269809b247e1a4c01c843107b24b3413f8283063a125405b8d4d17a912566a68d368863353c0b184b705ae4f5c94980910df21a3c3dd86d50e7210c48a0431d887e16e20b1c1632029065e1f4874d256617640f08495070208841188233064a00a433780d50c521bdc265869108ed058e0b18197063a09fc966852e863b065c155869300ea0c741ec82c1060d16e60d681a911ee456437286f10e6a1864336431d812200e4a15831c82c70aac0b141978556065c0b1c0030cf600e40718162891b44c405b8dac88632fc405b8c90832f065c13f82071a9e0b3c155809105ce123429783d9000618fc16281c10072507c05b84310bd61cd43a6843f16fa2cec338836104ea453442686fd110a23dc1e4839b1635164e9f4845b03f914be0488060891b065c13f8d4f058a0aac04884b1281201841ec848d28163d3c5ed448d8e9a000c218c039090e1274a0f85eb0cde18742ac88fd1206485445a88cb097a1ddc2d687f6832f0b1415584311a9e14bc17d82f9032e0b4c16782ab01220c742dc8c41188634cc81b84a30b82164c24683548b27310c3a685928b830b4c16784b50bae4b84883843f06fe49fa2dcc0910a5e0bec17c81970c7e070417380b7087e2df459d8361079646ec13a4593887e49fa297c19705562d3a246c0b72076345c7d6903d01a2) (ReplayFast.packedGroup 6 0x4c526b0c4b52819357615a901c8993120c96341138226132261ccbcf1871323660d8c8c99bb12bc9ae480f80e6203a499c03d12651b1e25386c698e301cc85c4c65808a31925b1c47124751096212945c8973000c25c90a0905b135c5b1882d0d852d8e23e85bf1ac912e66b08e4f1ac22d8c06080ab1fca3bbc6388d5d21be1a0c25c888b19b935764809279060200342d89233219d12e663884b91ac202ac77780c11b5931c66b08b6301563bbc0608fe518e23e8423d83e519ba222c6c190df093a1a0c6ae4d839152240491f82d7096e0c040c9849b0a62360c2c886790f3e1b62713c535262536b67f28c711f4211ec1f28d5da23221c4180852b2486433a66ed0c51ac24de4a2a8f5924d2433a638cd6118e203047f24c719ac20c640558eee9047161418044a5904612925b1d05f000600040588eee965f2d8c0448b2e98df026c9499106903b12cc9a043bb8f6a0f341dd46078c0e2072467c3f5119e1572100c2010c623372180cd5d000636b41808f3088f30604046430180063ccc86b847921b2026c22d800318e231bc84e80011c4e19cc86a884b0182408c1808fe08ce749e402a82d7282219ca713c67d0066000c2168c7118de0a7c07190d522823caa23cc0031eee435c23c829f1e9e392c84e842d00023104159902288f3000c7138f7721ae19ec001849d08f2124484e90cb07ca10b40608fe106323e747c68f5514e306045384f7780063cce2498e269dd749e402c8f969b5b35740018dad1c4f02dc7254dad9c4e36b482d8d5d000645a415b800d0082020c7aa909d07ca11ec2168f3321b212747bb8eeb0d0603047f08319030a3e747c690ca9eef35747a4c0ab00053cce00192791e6302ac7754f2b81823f8277dd27901364b0a713d0d71b5a416c6ae800318e231bc05580b701823bac7258fe1051e408c42582a921aa450486c909d1c4b10b46204dad9aba36a606180029b4f0ae43594da18da6323c91e4d97877e0182234c4690d5d365626792f09b271df40304d91807a03926c6c31106de23da6c5d29d01f135de3cf858c9a9b0ed416f4b8397022e0c5dfc7cb177d2e0e3e18b82977f1f445df4d3f85fa0dd4a2f4d3d9c4a17cc2fb8e268d931b2412c889a9a771e3c9424d39859a1ee269bc5d7258132fe29e853f08e212cc3d593070d661b4c3c5926e859b123c166483f84aa179c31c4321854232fa0b9c32102e620fc4344d3586f21c6c3f687529a571f448e64d27863e4b941384d1d86ba037c19142ada0a20ab480d4d1b82d230aa68bd0511c82028c7704d1387c632aa67dcb0315fe1f245744cf788f65072676ce491ba6059c6f54ce599ca44d42d8911e99cb16cc2dd911499c716bc89b91170b8a44ca66ec6890bd121fe1a8932e904314d441091ff10fd0ed68c483b5013131d6247878f260d3176258940a98ab010c97d4c458e3a1d4a614c4652311306e60d80b717b5308e02c84b10819306e6008c1b01562f6a60dcbcf0dda31d46228c5908f62f6c2168c551846306c6144c55979e0c640bc92a1182d306e8cb8c3d01920d1c1a2833b069207e460d8c6b09b620d45b3819312563172622cbcf246a31140618bda8ddb010493481810dd91bfe5fd80c317811bb637686ff06220c5c2718100986713fca254bf1856a09fc307823897ab1d4c337460984ca18225e9c49323412f46019803d17911bf6343848f26051a461518c00862b1bf4376831506220acc02186910c2608fa5e7cbdb018230ca348c2b3008609fc348410b82164c9a59ec48f00992cee16b84b70d0e1b5a591c54127bd29a632f841094cb122c24390f09033123c40c87910d612076306881c886f10e421b8e8092df10b44b7443594ca10a421a8d7094cb35ac2158d9292df10e421b90f6920b3bec6ad489f964615ea44dc5e50c6d1b0605d8cb280a70e7c0298d188bdb16fc25e40538bda014c020916924d20e7c25183e700061084360889f20123fcc8018d0d08f61a0c44c889b2406228445893790a9612f244fcfe319263f5a360c5ed00a601048b4839f1fca000c210839f0d823f5c5f88fbe8d83000c23f84210bda014c0209269073e0f9c1fd86bb011a0a3c159817d08b63f7c44f85eb1fae3dd401986c107e9227e13f807125ba49b44859189229a49ea2f6c39f0bda3462360d433111519c695393268bdb0e7c0018589816e38021cfc58900a64ac4001804122d2358425183e7251e11fc2f685c7097a22b4a198d0318c20e7c6ae45eda4d2356a2dec0bb195d1626001854f81764ac4657454d8c1a46621c3cb3b113d04862438bd480a70e1c68c83871e520e1c7eb805302420e1c2a6854f0b12062c04184931fc916260298683000611ec09083870a9a153c21083fb1fca3f7c24980490102222c00693ed0ce1014e090800300a60e1c2a68fbf03f211ec2a78491010605fc7ba80c9167a2d9a2a7c2b71fc915361c380530006153468a82a91a361054620454d80060e1c0298fbf08422fc47eb442788fa4cf445792fc870f000c21392b119d6000c20a847b094617b41c392b11ab50e1e0018387083a108420a8d6a870f000c1c3847b084f03046a94387a56233ac9588d53070e4ac40908491084e020c15b8d60884f0484958817f1a0625bc6ac4387a562048402980031aa60e1c457920322fa4c5469a4387892216f41c3829f0102))) (q (q (ReplayFast.packedGroup 6 0x7ac9cc86150c9e194451c8a1f141a141c2028a2c9183260c327895e840b23041024bb58f8601825c9cb93176a191c5db464d8c9a2ee2102c3710c7e0a2c1948371235e1ba478993c10c7e2d0c31c83e9268a101c1028c7091830ca4079837127823c4c075831111820a5c5038b4295fb2bf43228a909eab2ad455d87c9157d281e12a8f5491830d2c460915908470fa431f8443084628143218a0691830fa431f8441084623045024f898c9e26d25a1cb4322962eda7acc37106220fa40258c709eab096c63847d98fb247d2407c3a71eaa46744074f559eaa4872407cf59074e203c95589a6901f119c236845f101d2b961d3838e94eb29d45728adf0b162bba572c5870b0a2b9253aca7714ea160c5404f8381423ba27bdc057059e025a7bccee7015635627acc371074e0cb47aac6e7071d3d1671a80b11b853b5602b8096880b10142804ecb816a356a715c77f2781350672390990a5e12e243fc37106220d5443f824f049631c607993e6852f093c14b4c338ec2482c164931a96cf11fca0d46c3805e135c361409da0a22d9c82c80031a8210b47658fc91ef238ac04e804918663d14806818122da00047aa409d9eb20c045b39059000616c46a08ecb1f9222448bf80ab1daa0c640008f8917a602747a24c339a82000c2168b6720b23b2c7e4804922fa3ddc7a24b6780062d9c94b8ed496cf3de47158ecb1f9248c4021900d01d20a7c00a800d16ce414c0c283e51eb20c046a0892b09a612c418c81a9058a3e2429880030002126c23d842d18e214dc0fc92b90d0630cc8304f799e9e35027bbd1a1092612e27acd0511a823b2c7e4800316ce02ac82983911da93d560558ed498c3149c2d88c609e6710a40014ecba5623502663c68f08ed31c6247807112de11dc03086790b7623e2630c171090200d420a84db26692d9e6a0800308f631c405b80ab1c563b540008319232e2f4c7c4900d1e8a0324630905909b607e45b34c619a82000c05b8c611c5531c6a26800298c349a47a28d4120ae000c0608d6501563f244458ed5112e490c212830092c3323c98248a1890e0fd244dcd4f1c991d3e3a791870e321aba22cc00308b221ce7208495816e354a22cc00308b24d2c24a852f113621cc8d5888b112e029c6578db91a1a39444808cc690e714bc0198cae8d3321cc47c88710b52222c34c855107e1226e001852f10023802262ce01015e36e224ad0950a5e390a22cd09f0a5e3932172c22516a90a5e125802883ef1dac3db414d87ca120c6304147849a0b92016c071096e45ea002c07117ba2f6c0a384b9092645a415b800d002a49e46a98d6307ca1a0c0018ecb08f60014292802d029a014c6aa84b11256134c9b18c23076a11dc167811726b6226c141830b11da0de433b860d12c213dc2628905037a50e496b414d80063b2c0a384b922d2354c1f2800d24f2358c341847b000a48d485d8904805b000c7658147097245a46a983e5001a49e46b1868308f6001421f802d246a0e44482402d828e12e4249843f0962104c0018ecb22d2354c1f2800d24f2358c341847b000a010467582b701063464016890518e2062a016c92b032612c46488d03005a35620a3c14d1aaa051c6a9414d800611fc765867d1256134c1628d5307ca00140a684291ab105360c9847f1d9619f4a128d2f011a0a3c0a6815d092222b46ad8905256e12520a3c147232622c4242867d07ce000c7658415000a053469782a9007e17ec90f414d9d96023414784911ab612f429585c71a0605e468c4147890a19f41f380031d96105442380051a5e023414784911ab601242958ceb02fa340a002c8711116000c0028d55028e34bc14784911aa6356c20a88f90b7e35620a3cd55028e12e400188471aa5051e0019169001a010493c8ceb1aa6358c20a8053009248d46ad400588b220e4439885b10e2222c03883e900b224ac26982c51aa600140a38d2f055212e48b4804119d635946ac414789a60b146a9805924f2358c438888b114223f4046828f232e124425c8d5b0ab21874611841311f201242e38ceb03023462002c19325d20a5c697800503ee0234021802902ba05340a38d029d97127424c8d63271e35526c8c1671b213ab60588ccc8333118496a4195832a3de40cc8eac8b3316647654f318df61bd42a34f2b8dce3caa5a1cf31168619045a24f318c9e19245da4f2b8dea1862351c66123e5179ea0990f70d4635c2102c2550bce0812407c9a7071e03342a2880e9c330d2c19e8284905b0324295802f10593396298808e977f0b6c8aa4b858cfa4e6a5c1c48522ed2d669aa920e96ab0dbc9de4b5386220dbc1aa465b876e4a221e5c65b12350f1e3ed91e286630f2c19883c696271c2c8f6844a96230f0c8ec844a8b5f15fc2d78ce4961f2c3c5a98b110b162d62587cb55161e160c5894b558b0a161c5aa4b8197062e045df8b8490f312e443c82a91c3134ee131826b2049163e241858e97071e7c5c1496f891e34ea21ac96f08690e7e0e0839e99ef10a467b443184f210c258cc3e716310276241809c919711fc4654d0589063412486c0bd121920be05e882e9ddf11f497e4e4f83b650b262ed40918b91e061cb87809c970f9c9544e278baa389a6d6c2a122e1080630582009b0703348b94315a32e0c5268ec7171a3929962408a64855f06c41574d658852) (ReplayFast.packedGroup 6 0x194407580ef0892203c1b88985001207ac1e681df07b22bac53e8a23030e38ac54f8a35037617045838e3f0b0e062a51acabb04ae0a445544a238622017c33a844901de194400483cd0c4626149cc80f30476088437785c11eb2261e503882b8cde110a377c923192d188e13f8c97105108ee11d8c690b81062e67d9136831323ac31140ef82660794077818b03120ca4248828e82671bbc4078371143e11d422f882b02ae077c09946ef901e0dc437780ef23364b3a377c371026e0dc419687290e3e1b9c37586e50652112433a8413101e0c440f583cd03be07941ec8c4f105245843dd86ef228e0a7c53a8cfb227e3a647b993fb21fd25c61b885c110fe343c18244498892111c33a44dd82ba13743ec48b79b9602bc70946efa59e054c96e8328847707fc11d462f9806346c636444992e2057433a880f06e218bc39493c10cca183c1968449069e1bbc39b8231130e1e6c3f792cb26be4b3c0468c0318b6024445b498786e225c431793c10e52112411886ef0c1e057407a85770f2a25fe1ec813a89131174236857488930dc44b8862f0e520cb49e082230912112433a830507523d6421f49718912057440780f506e20c4413f8b55065246bc5a980f30dca15dc03e8b5b228918be24483710622248c317866f0e3e3c4c870929d03fe23b2317cb450913057433a80f506e20bfc00481eb079a061c4b884890aee111c9dd89230c5d25c61e6867506e202348d78f130dca18bc223448986e2061c00483cd07b20bfc94e84890cea017c6018e4d0c5f1704337862f087d1226004880f0cea104c17d83cd03be0f64244897102d230ac68185c11ef63aaa4b8c009079a077c1b88c6b1ab63dec7c147d999da3c840b2c17102c9122614f815d189e055c967916108ce117c238923d0652444c23a86d9056a353c3ec800300c212e42448e508fb3370c7478e891d221e845974475811a467c194444988e6118c039806f00e2057407a84490af649dc0f589871a9e3922224c37101ea19d423a847308c601cc03793bd16a605742ba927707b21e6422484468ceb1f64511897f0fb2288c239846300e601bc02f80f506e219d4239846300e601bc2ba927707b228d400180610b8a4f2a33ac1eb279a2d0c2bd93bd23d219d24adc24504da0da438491d0898b384c0298e048413082400141978006065c262445988b212e2463d09b1c8205c47a647d98fb21ca438f86e500be0c4400483cd03be17047bd88c70cef451433b48c780063bb40558d5e8fb303d41b88311235e0cb407980eb001207ac1e683d9118e1cec9ca88290b8207fc3688c712412095c37b8305056a1f643ca8be8918f0dc48d78009065a0f6494e8675243a07ac0ef83cd01d603cc02f880f01ea0c445a382b512b62fa446387890a6e4b7c639938292b746bc15a8675065a4b3c046831116ba07fc3688f7b0bce256c13b823b1c56095c182495b88ba25c451c895a96bb06ec2e08ca1193230b4608816919f52d1e1b891af00120cb41ec929d0cea0f3407580f300be2d743ec82fb05fa2da40ff82570476242c30947d980120f641b891af065a4a7433a880f243a077c96783cd01d603cc02f87d9172e1ce42e08b65140e2d1c232846f0db11f6604681bb1ef61f647264b978cea1b545a38b6516d331cc2e04b658da2179a5a3c08d168e3c2c5b285c11ef61f625b2cca11932327c645848919392d761b891af00120cb41ec929d0cea203c90e81df259e02340f583cd01d603cc02f80f517d21e5447f86d11ef6179c6a78b4796d237da33ac27f0cee19d41198b4596be0c125a1ce4d1f3e05847f14b0f8e6a1cdc3f74afba4ba12e202fc63f273a017a325cacb13022a3c503864b15f523465a388d10c8e194c5a24a538c661a1c25781bb0db1293657f9357151d28e639b93470d6a4a0c97949b187b20022326c5c10c2b0f3478e4407899a1dd4380423183d600220ddc737075a170202fc615147206ec326830504660dc45a182210462290c9a2805f04b62914638832d03760dc4193813880bf1ce40dd863f06e217041d583cd00be04dc075890b18e20fa431c405f880e017c91b863a8c9b294c51c81bb06e20bec1d48b5f16861ca4196921d01d602344d882570b8229343248b5d0c9a2bea526ca8f0c9a2cc24d8ca4d136226d43bf4a4d8c92293c5268e2a94a728e45878b5f16861ca490e8a5296bf0ea439c82590b81294e0dd808d161e0ea417d83710e520cb40758a5304ae17045af864d15fd294e5298a550efd2d1e4688bb90c962d1a587ca39161e0c125adc3ab079a4b3c93b4b5383d604ea587c615037608cc5db4a5983ca4ed251cc371027606ec13b822d05fe18541e681e516a602345ad8af30c9b01dc601461586e20c4430a8009079a456410286438c8619345cb4a2d9f12295250fc0ef22a1257e2d28a750601256e2d280030602029c9d48b0e8ca30dc409c40d5865a1bac06a46158bd64d14102c63f088d06ee1b893c11e2618545a1861501ea4efc1028463065203bc239857b06e24f04521847508d601c48d786e71e2618fc17e82ff16ca1b5c2fa8651037607ac1ec87b914b201820ddc07300e24f340dd895a8ca318fc5dd461581ea4efc1028463065203bc239857b06e24f04521847508d646bc37486eb1e2618fc188861505fa456434f91488c2b03bc07a88c1279a)) (q (ReplayFast.packedGroup 6 0x332c9eb912112d20c02118c1eb0fd60f8209dc137032a1cec0cc80ef0756024c0dd805f101e03d41b882eb030e08c4553887f12f225cc04e813b15b22aec5828b0715d615444b18c33124e1e0a09dc1bb033204dc0ca873b04621bbc5768aef0f8604ea377c0f5033204dc0ca873b10fe203c0dd80ef07560dc41758187046225e44b9839512622acc5398abf0dde3d542c38970926303d440781bb01de0eac0cc8137032a1cec1b882eb030e08c443f897912e624c43e7813a92fb14548604979956e29e457c8ad515ea2b9c2c3895f0c9925ce383871315b125c63a0864d122a2af490593a692632c2456d893115da1934582413b81de0dc409d83d100c125a62bf811114e921fe1b880ef069e0c4438f887f0ea50bae09b81950e76066402f896905d5193628a87c90c9925a604e85eb153a0a9435884b885d704dc0ca873b0332024c0dd805f101e02741758f1312d225c454e4969956e2a941488a9a85d7027407a837112d22a941758a9a92d34f04116896912e30a9425c860f054639324b4caa115322a8c54b8a95153e2a0c38787c3186624549e3495f8e121c3c582473b83ca4eca0caca1f032a1244934873a92170da497a4195833203d41b8890b26164ef48b687990fd62ba456b890b26160dc49de916d0f321fa43f5831101de0d3c91291dd026e06641d5809303760dc49de8725261645b43cd86f7233e116c110911312be065453d495f8a2a141c8a38ae29217066407783ab012606ec02f80f512160f840f581e512be4a744b48971160a14545764971a53a25c428a855114fa2c1c41587c50b0e3c6c9eb913e92bf0f840f281eb01ea257c4b4cad315b62b743e2806092bf0f840f281eb12be4a744b48b0516122aac57689310f92022489b93d71e2d25a694e896912e32bbc5da8aea92d3154489a89638f9e1f14583495f950229fc53b87c50aa244d24adc0031aa6108484a493195da29fc2c38b0892170dc418880ef069e21fe912813a905729f40448aa88e770ca4021807e8ceb19d439d80ad01623fe239dcf09018a3af22d7c003013a03142d7413786e2296409b46759fa23b7405790808c9b1d044988fb4826f203c07783ab02a60dc496780d322c206640dd9147026e0eac0f5895e8c872bac573864f151118be3218b928c47124c357419986e22d4c0cc46158c2a154c2aa8ba28c2b2e7c2ab8ba8880f0c9c07580f3062231c4485846d08de4e5420345af813a000c0588eb28987130c7a28e728333066432844438886000c2d785c1816202722d7cea502ce3aa2261cee9014602720ccc0ef02ba0eac049805f101e0dc496781990476130c2d2cd5b013a02d40618e728987468c22d91130887110c224c44919ae02c46c244498152030c78344439a963b6c055907e847708ec8d1845b22260ac604e800301863ab211dc09d047605a405a8d02847736a4657422188b6117c2d3419982ba03d49469113026749a466540ef86e2017c1ed85c10dca0cb440781df03ca4b3c0f581bb01de02745ee813324d202d4601413397ba06647a48c1c81df1cec4af40938376017c40780f506e20ea45af83db0b8207ac0ef81e50e761b9419692cf01de0b7416f80930266257c0ccc62f265a000462d413383321b4a077c37100be0ea41ed81df05ba130c16f40d583be0eac0de40878752095c2e0405f8462021c22e846301de11241b88221233a04ec1e6805f049e0ac443f405f8cea03bc043823104420dc409d83d9253a0f348ce865101e604cc06a845f08ba118c22d844900be110c11d818712e21cec39b895e847746744b481bb0b82169c39d8a750475110e18893c1235e1b942e0804b04b620aa110c6510cea04cc06a808708ba118c22d83711c5631c42d291af130e08841828b5f12e61cec491841108851696328871f0dca021c231845d18e20dc409980d51c5619d409d83cd10fe170412a866f088d03561b880eb01a911d62d78ce2880b260c3119398810f0dc44bf8086831701742579446810f185422480ef03163c4c9df895b0cea25e44b1864d010e4b2c1b891af0dd61b9432893c101d603cc23a935f0b8207ac2d29395080a451c8ed8447052e19ba2d2ca750b4a353c74c497986e2062c8d786e70dca4f04789867506220eb40dd87b9088e4514923496396021f0c581464d92b60dc40c591af0dca4efc077847508921934965834b1ef64d7c0f58ce115d21f3c580495b83163c4c077844915fd062e118818b13624a74077844912f2256c4b18aea92f3062c07a844901de26c4118896315a525ce07580f305f60ea44b8496380c21724001495b81ea1124077818b0462188c285851515be1cec1b8865101d603cc33a813b079a1704368843e8ddf2acc55d851515690ac639d82b08c4725cc28a8978856306ec4af423b9246326a0c5c18b040e194407580f301de112402f82e701ea0dc49cc823b0446061c11682b100522d4c09d919d079a0c149cc80eb01e6095c4b881bb0e7638fc53a8c948563258c4ba895b0e122d7c158824712f908ee9cc818b0ca203cc07784490cea017c07a837106221bbc31189870c2a08ea4c3c27f043a50dc6384623a4da04ec1e686228ddf4e6439e820705ce0dc417f82fb0dde256c09d8969079a17024b4c0eb01e61b444c3495b92d2258c4ad8974831719441938371031625fc3a9418ba732) (ReplayFast.packedGroup 6 0xffa203c41d089a22cc9ac440585de31621c4c3d91a6d0c562b384e285df093c001824b179e0244600824b062a30f41258bcf062a0bbc33e86ed17a217ec5ed842d243d0e161548e24865718742ac424b97b2312c60d869304950ca60f1809885e7306c64442ef855230f2175c0590962510a152cc1b19090a5e25a85d5035e490213cc2471a4d09b6298832084af02f46004253840e0af2127cc1b0005092e60b8001188d08ee11d8bfb189602dc5ec423b847602f437f423b980e02d45f14145828a4ca205cc6d70f7102a605c80a884632bfc5478653159508ae15282ab1c5908160578db6833f1dd4927419b88ba1ad430c4199875a1eea0cac76d22e9061e25a801682eb37b472d81671ba9055e0008cca817302e461780bd187504ee2f39413236104de0628e56826717ec6fe412d82ce37a2088c1df013103d648e891711c6478430186e109bd01d603a882f0376243462940f3895a110205cc0b901763132077d3691bf903ae0ce858e81532fdc5ff80c51811024e6568e3904d2385a02fc0bb017a0294758401780ae0262004c371101e017c004834b07b607ac0ef81e5002e024c09c80f50aee0934125824f06e2035c07980eb259e02a4077823b022220cc014411188ba467c2d240ef880a0a5c9ca897512ba26244bd898512ee257c2a88515021a0e12054cf1304f24e72049c009002e0944125824d06e2017c1a583db03ca077c0f583dd06a6203c07a93bd23ba1f7c3f4832b045603ac04984051eb20a5c4b4842301dd024e1a583db03be079496780a90139005e1b8805f0012203c00b809323ba03cc075809d06960f6c0ef81e5259e0f743ef834b06a602a412b921104a6119422e8099233e332a054ced5047604cc2244093802e0dc402f800906960f6c0f281df03d6203c07a857701261c7c7898967065a4b3c05481111daa08ec224411183fe0d2c1a982572422101a054c05f0139024e1b8805f00120d2c1ed81e503d603d42bb801707ba1f040ef81c1101e024c054813716ee2dec58b8b370aa61454485809d122a247c8d488dd025a173c2e8857f022104de4078b79002e203c59a837100be00241a583db03d6203c5ba880f00be0dc4004834b07ba0f6c0e081df0aae2c543e085151216245448f91a911ba04b42e885cf0afe421c1b8805f00120d2c1ed81df101e04460588b73022224ac78840a981260dc402f800906960f6c0f281eb01ea15dc00b83dd0f82077c05485570e1e1d743c1809d125a249c497891910ee210409b832d0e5204ec0ab897d161a4f24592415780be0dc4004834b07b6077c595413b87420e2209bc1c101ae3b2c0ba40a9861e024c00b837100be00241a583dd0f820f6c0ef81eb0382090c09b8bb3168228fc5948a3d0e5a1c241b483a10282194407980eb140e2eac32493c7122a2474473884310da213c0868ba7027646bc10386d104e209b408880a90afe067a09dc6eb0e5214045d483fb0c4904de1b8805f00120d2c1ed81df165a005c0498141101e017c1b8800906960f6c0ef81e503d603d42bb8553013a04dc9678d0b01863eba09bc80f00be0dc4004834b07b6077c0f281eb01ea15dc2a98329026e13748cb8fa70002110a09bc55302a6055c008801908ce117c04c807f0985024e07a8ba506e2017c004834b07b607940f580f50aee005c1ee87c103be203c0498b3f17422c7c5b68705074205043ae920f013a21ec43e82f3123224bc5a893c90f06061c30a4093802e0dc402f800906960f743e083db03ca077c40780f50aaa024c5908b71074205043ae920f1f3621f4967892f065a1c0c3c14093802e15541b8805f00120d2c1ee87c107b6077c40780f50e0a024c09b809d04d6356a09bc7c10aaa1c149e3891711b21e0c5b7409396162ccc1d081410eba2d643c1401786e2017c004834b07b6079407a8ad706e2017c004834b07b607940f580f5026e1ddc2bb801701260f743e081df0486203c4af8ae902762bfc2a8872d0a2a1d04490819506d22a3a0cac57f157229ec43a858503362b848e081531f6504ee3bb895f0f8207042a88aff0a2a1d0446d85ce826f005c049837100be00241a583db03ca077c0f583dd101e03d458087df15ae2bfc55c8a7b15d22c0c38485870c9903be4b68975131625ec4c287090c99005e1b8805f00120d2c1ee83db03ca077c0f58353101e03d438f8f1312ce1fa419681ff0aee03bc00b8407010e015c5538b0115ae29ec5748137151d005e1a5801724224632077c1ff06a6096c4198406812718fc9ce813b06e2017c004834b07b607940ef81eb01ea08c40778b5f1daa065404991dc832b190c2bb819503322a145498a6f150e154428a80891e2104ee31f837100be00241a583db03ca07ac07a8729065a4e7420280938c7e4e743258a4d286e281a004c0090c7e4e74004805f0276024a0ccc64f15ee2a9453c8ad5026f15440448136832b2b645828aa910562a442a8813785de3b6a077c0ef15fa2bd2077c0ef1516190454640ef8c92193c5784093801204dc0ca873b0332024c1b882050e5203bc9e0420580124d14102800884632304521413b8c7e4692077c63f045a29348df85e30c6e294c8e1400981de0d3c188813b244a00220ddc1bb121a20bc7e641bb9bfe32a40618e068277017c09d8231026e065439d819901de0eac04981bb07c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322c05b8c108333183c223419589621102079c60f0d5217ac07981990f1e065462c41998d26306c1a28763002a003c3dd91a70dfa31e40cac04500860bbc1358bc1179208d45f240f383321d8c39b8045045e010c00a800f001a182c30786a50d4e1aa4390938301e606541048543081e48f42618876881f1e3c3ef818f0fb20c2c2bb809c8413223422041958ec61cdc022804300221b348f1865b25f21efc922878f0fbe0c0c6d28843031e1f645268e4d04124172079c737032a03cc23b4209816a357a0ccc045045e010c305860f0d5217ac104840f0f1e1f743ef87db03324acc32d88430606234484f90cd1c9a3d5c82e823585463e920ccc0430d261b2c35382090ec61cdc11a822f0c16183c35286a90e424e0c3488198881f08243b18737046a08bc305860f0d4a1a9c35487210f760d149c1840f033108263b180430c161a9435387210d2608243da87ab0c761b2e60d8c0718f22f8c05a82ee84131a94353822f0c16183c39086cb0d9a234410446cd8fb6479c19e91a68d971cdc00a800f0de61b6c0ca84768413010c3078208878f0c2c66541998ec61cdc02280430022081c0cc83c723c64be43df92450f821e3c6d28843031e1f64468887c833301140218015001e081c0cc87c10f1e1f7c3ed86cb0d9a11dc2a1818f0fb22b34556823123991b2e10388d110f61b2c2a1818f0fb221f656691cd155921ee18186d7096e332a0ccc763001a18ec0cc887787720edc5df8303199521d61a58639191d103e0068413081e101c348c13b0c6f003c00684af0816131c026440f88260d2c3da8637027613dc207463ba60a005400787370f720654980426b85ce0cec1a39197051a02d4607826b0d222cc22f2c6390c7617943da84b30db1215e1b191b90791213e30b82b50c25210e1a587ad0c6d210690693a0905f1d8c38c87db0f2904b60b2812d1c6920ae2b7808a82df1da43cd416d905605bc0b68e489057501c700412986d604a439dc7091e951c1e083839b10d9193e1b387070c9e1cea138c36704e24b9468e45d185fa17423a9c3790ea50cd628681090669205e2b7861a901f12745b347ed844a0a123c1c44b0afa18fc10382868eeb0dd417f83da866f0ccc19b83c923b24f223afc04b08210fde1fb809e82bf47c437f8e0302be37b2093d29b23aa049a39dc51f0e8d1c7e1b683dc801304bc00446df8da6096436c416d82da374a302c83f0c720fb4014410f8d0e1b4a06ac10f01a9038e01f867d0552038a300c6010dbe1812381c47300591bfe06b8f4f11711bbe5d68baf0fa22dfa376c5d90fed15364b7854d21690e1e30f83871a191b867ca86c5812212e2239c53708e6119c30346bd86da0dd411e469d8cfa0aa434e469986be2c4a339c7850f16493a329ce1925010cb6392832c8ca31d9491c464b86960cf4146463389061ad435987770bd6233a10ac5f70429167e2cf936a844f092435f822684e71c1c1394097a672068c00c80968ab710ac07144f389b60f942ad88c9119a21c48c9867911e61322254c0030c06406c21483e509e640842df847d05ce18cc7df864b254212e469794551116194479c867d09523dfc295911910e20c0424f8d5707223b12254d0bd06320c042548ec48ca310a42df80ab1a0a3b1418c8f7e8c9706040bc864b1e7118ce31980028c9b0f9423e86988c9734147bf44f3800613cc76280ab1a5d13ce248800524d23ce401780030c963efc0749235030a0c64921901b053e12e47bf830107ca11ec216867d093614c441b88a3115e464c25e84f30b5a3652325c6250005190e2a081548c6718940578ec48c4b0304002461581823aca301c0030b6b35640a4d0990c2a18840558ee70b6a407c0608fdd06323e640a490c1246248d4074800d09720a7c93c8e25218d16d60558ee7085a023414784912182180c0a4892b1f3206d40d1817d06023f742da8f50829305240558ee6829314ac301842d07ca11f463384b100b2052425c80011a8219f493c90c709a60ed424e9433058a0b3c5b390b3111650942e2861d2306407c03092ff21860acc1ea89288c0700cc21683e508fa42a47bc84990c063e642958149097200046a0867d1f1a228c7a891932306211c1fa90c3203e17ac04685cf0302014c863462181860272301cf79016e391c18c80c11fb9052684c8033085a152430a80c30c060274854843f056e013c8b480411ea2139426d81491695185605b8e468c07426421680c3013a45a44958041032620d47a8459d898e16742a345fd8fc61ee22e8c375049a0a12149c1bb00ea38c40608cac81df1744077414981920f94024888b22c61fe414981488bdf13dc208454b876a06f2299c29526f9130602e863308190996132842b17e9047e20a847b093a00fc1f282c91b5a1a0c2778321023e215c42d88550c4217f48c988b511fa4cac25e86c50982152c2c0875f0a65179e25b86728ba30aac40b45cf85ae10c425b827f24f2444c184800d003617ba2d2cfe92305163e8c48055060a50444144577951e0bdc561456b861a0e6c8b2845289c3143408485df0bb607042a484e08ab315ac9f245558fb64c122a8c3790ea113761bc87ed1889130e1d6923c88a71c4418f444d8e3a3bca095c1090255110e38f939e880f07dc8f186b487ff13c422b844d08a610742db840711ae163435e93591fb6) (ReplayFast.packedGroup 6 0x138c4d480ff01be3d3204fc09f11b6236430f806107d6196c1db93050afe29541b287d5146e456c2cb89991456043445f88dd862a287232dc0610cb6027e04f89f4862b1c8c18a48db813e22cc03089b511b61b6a3e3ca610f8e297a46dc46f08ba199c35748d9813e1b8c82882f193ea0bc44e448d786fa45ba2b0d051077e3f5a04fc9b506ea22cc37183dd0dc6007423283a90756027c46b85611995235e371837506960a1246ac9b506ea27d2467c7cf13e123363e887d3147523064aa87d1128922ce30f86e320d635c406190f2914700746144875867e46423a8c59709f91d3e23783ed08ca0fa443a461f8c7e187c37183ed07d2293c8f98639067e0d2c3a88a2d11460f744fa461f8e9e230445980610c7e187c3a788c10c9218743718a4514aa27d439f8375119e31ec46648cf80c211bc22e84650d6a295c11487c326ea0a1c52e834b049a02e230fc46f08ca4d4430f48cd8d522704390924f1a7e1da4148c9c90522278a324c64914a9230631f875106f227d23a7c63f08de11743a788c08c8b19144da48c1914622ce3208a54914729541de863f00c20fac39e873f0f961b6c5228a5d0d521cdc3b18beb18f64e0a446c73710ff1d8c927445386b2114a43ec0df1e7521ee71680b71a8521de04082ad855a3902429c71b0c2d210e21e89a48c3f0fa41f6863518ee31fc641861f149d20ae61082368f6b295452786498c9226d23d9d10105963be23c4c46f08ba1ad417d86da8ea311bc22e91e70ea21c6c3574767887a282a379c9eb141e1f4450846e38dc61bca3a0c2b71c811bce00a91691c811b8e24a80028db7295c52a87d113e91b3600e846505f64622348c691146d1a96236802503b22352348ca570f9e2952338cd671ad610746b4465b94ba1f2c52a463b93a61f344ed463794ba16563e38a568a1f165428d850f145d16565078511140115de128863c8ac70af4040456188de11743078da68ab31cac27341fb88da1b9c0fd451f8afe1412281c7090e81133650c8a21091b0fac1f4851f0a22252c9048a14881f12d4038853f198d0ec60d3916083f7123c37b878903f50ebe18b83b081fb03f41d780f888131ecc3b74317862e034c9c1423183425052021c60f088e010a117cd0d1ccd08260508ea482e3126c82041659b3e335c93c8d4a81e705947918f62818f120c9b9404381e601141178043002a003c006860b0c1e1a9435380c702e20824118840906760d1c8f388d10db646fc23b859508151026021822f008a03cc0638171041208c430786a50d4e102420742318bae1f9c1184209845e05c40638043099a1f9c468848d041108c60c8816d0461133606380f30bb508261178043001a182c30786a904120c1466584d3231212dc31a440f8e9e234212cc6df237e1b4a104c60b0c1e4c7c12c840f237d05c606385ad01e60114021860f0d4e1aa43bb85eb02e2140c2668209016e366a104c0b71ae233e46d1849b0411140e0b88043001a183c2814171818e0114021860f0eee17ac2ac8e770b5a122c7b890f302e2136c2b084c88ab303cc3079122899b3a2c6f08e5d1d26149c24184db26e21322104c527091605c427940c781e60114021800d0c1e1ddc2f580c7099a156473b91231ee243cc893817109b6149c10445599cee362405080b31e1242ec7fc44cd818e03cc02280430056003430786a70d521334281c503197a02ec0528d252176336a281c0ab016e03046e390bb1c1d13363bb86e316ae13346cd8cbd1ae233e46d180770a4e16c424d84f2899b1b8c05b8e8b1bc2397474984db085a149c2d89372898716c4319449785ae0c1221dc7390e6a2342207c00f0d4a1a9c4469353001e1a943538637111a1d9c9c142098906157c26441998fd215420b5cdaf1b0a44544298f6e818f011407984e50086183c0638435171205ac0cc82091cb602dc6b644098e720054007860b0c1e1a9435386db08ee1d94135c53d2705082602184d71ad602dc72c41999ec23d8c2df8b8c82d703cc022804302d6066467a80b71bb9066626a8ddb016e33ca0b5c4d909b603cc0218e7d016e363a063c4e5018e05ac0cc91151eda136c5c441999712135426c8f6e82d7139487890ef1ebe135c5c440f38c1e05ac0798435018f031c6b4843b21dd03ce305822f033203cc0b588d10c1e003c35280150d4e1ce439080430412123429c84770db61e3c180800300c216ec5c6423584d63972079c0f3045e010c30786a90e421e3c2a883c684131e3c30786a50d4e1d3c307860b045e1e3c0cc8015001e1a942ac816b0412159c2b1878911a21ce402180110c16183c11a84cd091a4e0a11ac409263a140a104c6db230e23420b5c0f30086183c44d40f38f1e183c8c381990f1203cc022822f008600ac00887210bd6082424b84b7096a12c409d938b091a234437182351b6a159c4158003098605ac7348e93081e13c4740416b8aee1bfc0b593391fc515de05b8cf889872b145668ac715a21f24288913a84131e3c3079187033208bc0218015001e182c35286a70e4211dc24685390e722344104448d8d261b2a11ac60f0276119c24b8043005600442f586e304124e0c26684ed081e08d4246440f9cd232f43388e5c846b04ec11a826ba1e602dc6b84235892e22844459193112e22c411a8d8922124fd48974235816e41046d1420997da)) (q (ReplayFast.packedGroup 6 0x1ac0ae846d08ba15d47a6815d08da00943ca915b02aa455c3e78275139a03844ef47cf932203844ca4795944e03844ed475180d6057411a8061002a00944fb83330cb615862b38a210ac2275c080871581c23d322b0c06100d608d44fb83330ace2884045856d0ac21b344aa80dd1e991b363928c5e8ac3057400a80250ac203ea2b6c7250ed21e522b0c3710e4a0ccc0ae846d08ba00940ac89e5235e3e540a0899b0a1307842b08fd718aa0584720435780fe03ca035c23500c226041ab874f00d61b6c2b6833300c208d44c083570e9e01ac36d856d09bf1f5451b43338ea228ea13cc6db00c1097e1f6906280d71d3c1ab898101160184035856d105e18ea035c25f0666081c3a78235011601841f68027002a0fa494e823d14ae1c6c32c86131de6293c4ea8953136a18fc03588fc84bf4a74030874f04be1b3431b8c210666081c1ab85491302295c3e984de80d701ac1b1871104f1137e4ea8a37148a1c5422985690e8e13ac4348a1d1456282c45d84bf0a12137a3e1c027002a20ac11f433386663c4c199874f06ae260404580610e3e15b439291d30cc10cce11a806106661b6c199874f06ae2604030856d0ea728dc3a8c7d514a919863308a410f9628ea330c7d50f9a2982199c66106661b3646b89b48c7729743e68a36866719844c083570ada1b343a7808b00c220bc199863a8cc3295c366866106662752330c6cd0e1a1d3c03087d306ae15244c083e90c6e275451b89b50e8e15a42758a2b143a282c25f850909be22f4404930f12a62dac33090e68d9b1d3c1ab8981046a022c03087510db61b34522475187da15b43a888a514661f5452347518d9a28cc3e6882f14951d3e11a89f48e7f1cfc84c466189d6198450583fd149d1d1e1f583e90ea1186639486188e3f018437cc2350db51b8e38e84e28d9b0fb438d86188cb7022c3cc44dd81162bea194c06108da117400a83eb004a26242bd87d1130a113494e871d055703e42734235855608d40f181e9004a11b40aa832922ae009423681551302266413a89e286530aac11a81e9002a07ac04583eb004a0fa419487990baa159c27e80fb143a47744ea87171302254c51580e106ba1382194c2ab046a022c030832903d21174236857b09ba172652a8a5d0f86295a11ac0610b9208d432d83570d9a28dc52e856f0f8a295a1abc08b06ad1b3615585c903b611b423282350cb6169c0f28183088628dc4cc8953143a275452e80df0b0e3d9211ac2ab0b9207940ed81c1046a18fc04580610d221e640c1856f23ba049e51b899912a6295450e89d5020e0d7c28a80df024d196e045882f06f211742368c450ae60ca22e4c65b0556022c0308015004a28dc2e480f90202173422687230f2a1d8c36645c9946e196c06b82ab038208d431f8061002a00941b68009113a07bc4a9820707560f74173827f136a01946b4826f0b92214440381248d9b297434fc7c914a9196e236865b011611743cc85750d2f1c8c1f584e68cb711b422e80150af201fc4638980845708ac83682a31cbd17360308015004a03e408081eb089a1a42155c08b08ba005415583e105f6272436685cd06f24e844cc80891dc117361f085cd14ae0bfc4da806114aa1f0c52e83ad26be254c0328d528c3f009c00a83790df117361f086cd032e022c3cc83e105f62724366806108ba005403f880d2762210451b8999000617349db460188de11942cbc3a90d3d15461d683de89af1b340cb445988ba005403f4323a312065a131c59b237907ee1f0806108ba005403f9231240e1e640fd4235846a022c1f48459046a154417d89c90d9a0bfc1f683e909ae098c31a87b30646293a2a8c08b08ba0054155c0810556270211ac3e109ae0fb41f488750c72293c68b88a31a7e0c8c11a44d78116005491883578f320ca657d8a56864719143248a450e361542131c46f07da11941f4874f0dae098c1ef42aba1420aac7204175948a1a5c52b40f381e605d2045c08b1165098e19f863883f707ec1318a410f8628fa131c7c90f9e298a0fdca5f14c21f1451d409f803a1194194408b8cb611bc22e808b0d5e18343a9846f08ba022c357860d0c1e196c48586e307d60c8c04f81fb06ae47ba0fdc0610d220f848d781eb03f5027e04f86e304c50d5e2378465069e0d4c9a88c8305be0b244e443238cb61b8c1a1833b06ee0db492781fb80c21a44236845d002a00941f0920703c6055407c807f03f61f644c0408b813e097c371845d002a022c48688771381022e32d93bb0dc6196c43a809f04be1aa4491861f0d2611bc22e83ed004e0054010846507d219bc045863d0ede0ea4a2f871f06760d5c1bb86bd11d2275452283eb041e1c54300902f11ca234c40489170646035c26b8a1d0e4613a226bc0df09ae1d1c4aa408b813e097c35489230cb61b8c237845d07da00540108465004a0eb43b1871f07ba165c19d837711d2022c07f8a4513aa254c50e820f10f9243601380151eb9196e32d89f48667083c80d427582823e52137c275066609ba485c6e320a123f636d8665141523ce20e906891b702f470148cd919a297c3ea8a3e8cb7027c371865a91b3142c514465b85ee4142131cc4717be098c61f4597804e0054307823c813f236c04f87190e6a11bc22e83ed002a0fac0108465004a45bc94e920106760df449f88e91342) (ReplayFast.packedGroup 6 0x270a083c46d004a056443c87d912c9036e030827901b61a440f5895281b701840b9827900d60b9c177819f0d22046c06d81071331046e012801d02360f341e982430b921cdc1aa87470231036e06d836b04f20184396819f0d2217244cc81e902be455c4c089e302820c3c3ae83a10ffd0716666928b195d067e0f1869082e7018436d80610d22117400a81e900fe058604f8cca81b7042404589f714c20eb406d836d07ba022c4fb806102c2022c4fb810914c201844c284590d22078c04f815f1336455c4f281411d5237ac04486e10f12272206dc08b13ee01844eb871102c211644c289d70212298404589f70382018434885cd03c607ac0af899b12aa455c3ec835d01b627942a4814102e505860f48690821301843cf81090b910476237846d069e0e9c0cf410980d60184013801501ea042406e8a1d253a05844ec87170eae34d431f8a4907de0474508416180c2042406e8a1d0e1e03d40358027002a1d5c69a863f01e6282c08ec4eb0cbe08f40308a570f3e119423786d30e5e1d6c4ea8a45136a293c186835b041e1784123811d272a28ac25f880b10c20c7a08ec9d506b60c34267872f002a009407f895301be34741388f431e7e21843d1811d10d9042652b87c5146d03d64fa808b80c2165404540e187d210fa045c08b14ad037600a83eb004a113438e8c4501c20dcc155408b80c2058407a808b01ba0714084806100d60fb41f48637143a29140798747229e1c3c5058a2b149e13ac39984bf0c8a17844da929d13aa0c34107845310c2219c40588e30ef217fa084c061077a0fb41f583e918421c6c32c8ef30c6e28744da8953149e1d1c8d9870f06c21cc41238a2b13c612fc084850d061e0e5c436833910c2230c8fb84f513aa0ff447e890881eb022c06e806101ea07340e2863700d611bc23283e91d8e098c11a86590dad098e23294370cbe425a11ac0f3141507360b0806081eb01840b0808b01e907161f5871d01c20ca427140f581ba01841f683eb130218dc4e4899901c21d1c1cc8a1d14561ccc08680f5148a308438d89b51de646cc1b0824505da254c4f181c5061e1c1c8d640f580d60fbc50584eb136a4a741b0824513aa083c2b540e187d615a4371408b80c20ef404586db02ba005401280e1089a4a7408040e182ba00540128d8a8117022c06ec061077a1b6a045c08b02ba009c00a826309ca4a7407080dd0cca19ac522823d143a27544da820f0aae3d0206ec15d04c6139403583e9143a282c2ab80dd1ed103ce52283ef14390386045929d02ba098c272806b07d250dc0708f57083210ac7b340e180c21f4c50189cf13fe284c5b58359110e1d1c4a4886914020734403833481bb106c67a408b81164a7403087d1077a01ac1f480e101e6288406e88c118be1ca452383ef087e1bca079c3eb0e5613a2070c15d08da11741f580f28117057403083bd0116098c36d408b89ca287407089d480d70184045806b0c6e1d3a042c63b13e901ae32d80850e3203d439a806b02ba11b422e8015004a18b403f833b249e1da40ac8f4d0dfe390207ac0f5010a01ac0ae8015004a040422680f8811708d4042806b02ba022c236845d0e321d8c4468793067618b211ac08500d60574045846d08ba08d4226857b15f601ac0ae801501ea00940428235089a040422e846d0af6276451280e11ec6154c51f815f06ad08d611a806b02ba021407a8015004a03e426e826388da11741f5857b0e3a139a11ac06b02ba03d400a802501f2255c4ec80db1e99058652b87d3146d03d694e808580d601841b480850e9e03d40b088cd004a0574236815907d2098c84a90990b32166c51784f1060105863a780f500c2138419940f58e9e021438f80f50f2a0c44392888c81eb058426f40858e9e018404280f50e7e427a07ac06101ea08d41b884e180d605740458015004a15843cc436980d6057411a808b00c20054012836906e21d3c07a87690ada3b44080879514421c544eb43718cc249221b4c23500c20fb41f591b306d20dc446689f7119e27e21b8c06b02ba022c236845d0e4615d43cc436980d605740af9156810b018404286f884eb4624665426384c61f444f282751335098e4f382751339057e236802502b2098c0aa40f58f8e1f443e58a6281e715642bd40858c7e01ac0ae808b00c211b4012875109be0c44392856d02b222340b080850f96198407a80f30d9a159c4ac8a270a3203747b040f582ba1162042c3110e4a2234035815d046a022c030845d002a27ec3e489f102be021417289a30f320cbc62f83690a92159c1038233128a27b44f985190e761c2407a415f846a01841888725111a27ec3e489f1004a01ac0ae846d011615b40ac83eb07d203cc0af86cd0ace17544a289ed09fa0dac38480dd09c227ba0b0c08b0ada01ac11a80610f320c44392888d004a05742368159002a0dc44fd89dd0f9227c42b380fb13e2057422e919f1f2a39040a08161132607847eb437186221c94446802502ba11b40ac845d002a1f2c33089e90ace03ec1b88f9504ea46bc284899e89bf01ac0ae823500c2005401283e90f9e040407c872323ca20ac2b384df13de27c428887c918f631f443f89fa905701ac0ae8015004a0404404c72307d6138a3e7c74f0f2b01841f587cb0f2a1c8c273479581161e543cc435782ba117400a83568f2b))) (q (q (ReplayFast.packedGroup 6 0x66a0eac36f0146093404587ec8173022c52b846f08ba12e435780910172093c051809f0fe20edc35a82c707d649843d491ef24e102e605c85d1014502e622e846f017208a435a80150102022c73c8001067102e652b809f03c60b1c237845d0d5e081c051824d0116119412481eb044a02e407a837d191e075416e40b9813e0fb41f487f1229e02e2163c7350e6e1fc2124c3ed07d24534103824d03d6089417081d506fa02e20f5c45d004e0054040823f1cf20dbc0ea41e388de117435780a3049a022c1ba81e321a6000464081d483c70dd4237845d0d5e028c126808b08ca4d448f581d5991a00742328099000223dc836939121e906261038175044a02e208eca4f0c82291205cca4f13ea2954522835b13a902b636982de8147295c0568a5d015a119423786d906ee047404880a305e2117435780b90f82022c3ad89c9149e291412486bf03aa17848379093126e17cc0c440a388de119436c8a5d1392119400e91890116293c35f80a2823b02b405c846508de1b641bb87f1023a295c52e87c113921d6c52782490d7e075449b88eb14aa4c64522411d94ae02b43f787c108ca11bc36c808b03c60d141a5811d0e52272452e8377149e1d6c1ba81d5126a24dc431891914aa1e0c4ea41e38f820dd40f589cb07b60fac1f485d703c613f44c7834d138d07ae232846f0db20ddc00e9189149e295452e82490eb61afc1d281d517de24dc94081eb03c6254c43789988123199c04840ad811611bc2328a57013e0dc43f287e3015a1b5c12883ed07d218e433180e108ca00748c489c914160b2452a8a3704a20fb41f486390cc6282c28d80e1058e41f2164c3e91dfe3bdc20d8cd281c328dc25d8a0a815b295c04f83710fca2724232801d2312022c0518a37011602b425d80e1141502b6232801d23120b2c1648ed88147117400a8399210a3c3405680a301123fec73d837913310e66778845d002a02c40578089014a3f544cc8e3d06f3076c03f437787da0fa42bb437185e20dc21b9c3e90fee19ac21e4371811602721b6c34106a20a32176c4cd05da146428b8a3a85db253c176895486af0db44a6835712950db61b683570a2628621b6ca290a2e28521b5c46d07d611941f484fd0a02045c2d34369849a4dba1aec3eb07d2045c282435b8c8234aa1abc50d0a0e253a0eac6bf2635074e1ab81d303aa27c21abc94503ae253a194cd4d05c1097e8c483b524c104260008a51141e28bc12f83fd02110c8e838842920e50c3e1f583e924bd097e1f4800120ca23cc833410987d243940618d668173027c0848a62812311bc22e83ed06461c6c114830e81170fa4045863f0651022e1a482e708de1194045825f02ea0bfc17c8a4514ae1c3404886d701ea02e2048c3490116097c0ba82f908ca00748c4809113920d5c6b480e107d24414505435786ae0d6c1658cce86b70fa40558ef5084205021abcd7501563bf205cc09f0f8227d44e48a5507320d9495e40918116097c0ba80b9069209fc232801d05f2462404883570bf612a21abc3e906ad02461f481970122344c2fd8357887e148c50243399ae64e3472f425f88de117404586af097102e6237845d01161abc25c846508de0fa41f6834923e602e417c86d7003a4624045845d148a272412f828f1e5a1eca12fc2f908ca00748c4889a8173022c237845d0d5e005404080b902eb05d44e040b99d3636ac05b912c81170d24237845d07da11941f4825f0f82022c04f810913f2298c17f82fd075a1ad405c91f30c261b5c37387b8817311bc232827f0cba3cac05c425f86920fa44d68a5504be19a419c8a0a84bf0b9c1f6825f05fe0be442789f513921ca41ab425f88de117435a813d04be081c8e689d486af27541cc836516210ce68828338869b162c1804349936a01a61f4843f07d2282c03483398a4619c219ac3e90276210a199c3e9065304ec3b3432387da214a187c6b50c250c36238922082b70d240ad411d875a0472176c5150919038e21580e285b3124c9ed42c182ce20b207dc42901f50aae01c88a084f30dfc8a9427185b210c20ccc7190331098e263859e848f12bc2604245875a519a04fc777013d03960b380e48487120c7c6423588fe3c7a104c1310b8507361548932833f117c65f417389064cd20afc0570c51056e1a084fa823711845b141078ba6208207dc47b095503d61f683e90d45027e070809f01f6295204fc0f5013e042452e83ad01161c14505810705ce0f7c1f683e906ee23544a98521048a091c4e4914f149d041e07a809f07c103ee07a8379013e04242a88a5c81b70204191409f811627d406d846d08ba041c06e81e90af607a4012801503d603ec22e807f08da078c0aa809f0fb2110c4b589751276037c67582091ba5041e084846d07d611941f48107069a0eb41d58a41133e169c28288231461041e08380db06f20f72083c06b00c200541f4810708b206148b4811b028310fc5054107821229741e680db06f2041c35c85fc820f036c237845d08ca0fa408382fb0dae196435780db020e0bfc30f82c0820f041c06d929d0f85046e25c80030efa10542168d7a820f11bc22e86b501b60de4084846d004a3c4c08d814b020e07940ed815b188a11b422e8015004a0502083c10908de117435a80db1e26046c0a5846d0af21734083414181fe15cc0c7411b90f2) (ReplayFast.packedGroup 6 0x168c034939503e503860b68465003a02640e182e7080a0214030808b00d21f6c0c681f301c2052c35240e187d60fa40978505087e03842878f05272e39c20c6c465003a02640cb416d88ca007404c806903e2065a0b5c08b03860b9c202888d0e4a1c84042806100d239140e587630c361f6c00e83b902da1efc93c816b032e0074045876307721efc93c806908da009471d92e3037d05ae1738405002a00941f4819703b203fc176818f034210fc33b80e1027605ac877416d8116070c1738405111a1c94042806103961d8c30d816d03c606340da819683c7005401281d9034e462a0b6c015004a04044c0816d034e1f620e8c06913e90216034808b010a07ec0a041cb80d2022c7228672838701a4045813700c23914001809d017a02c46008e411b7219cc000416180d2022c17888c513c5055e045872513a90446176815681e303c408881579e1e1d1438489d0828f0e741cb89e8815303dc05440d5873a2454490920b238a1e9c1e482f701a904de034813702831d4c4fa41378f8201a40458719238e0212093c2f51381036e2bf835d01b5044626693950a2a236206dc9ef0b0627ea06ac0db137101a60348141003a11941da80d5038501a606a845d002a050403f808b00d21fac0b083e080d3035422e8015028201fc045806907b60f84093833b0ce60a4c03a81bb02ae04da034c069143a0354045872302221f7c446833b07b9044600e846503960444232801d028e072c8c4808b01aa05040e883dd08de005401280f903de0c440d48b5f0da6078c339835305bd078e06a845d002a050403f800104560afc4e041c388ba00540e141d1802a009494341cb81aa0ac20e1c07f1995051e34b808a824f0d0c1a783da81ab049c1ec845d002a050403f84d70116049c3f583d90fbe117400a814100fe01a42368465004a0fa40a3897b143226fc03b8e010396070c4a780d5132d051e09383d908ba00540a0807f028e260206ad1e50b424b8c06a414783a2380403b89c0824f049c03081e3028e1a7c51b41e385ce01ac177808b03c61c8c4468a5c83f71c6444641eb81160fac18a41df87d62372078c0f103bd078e0348a1c83bf1c8c0544141811601a41f58a1d0e4615bc27140a987d615bc274406980d202a2093c08b0fd601ac1f48523028104764ea820d138102b60328d1d25ca09ba010c3ed07d2008431a40a988de0fb423283e901521f0403589b5015a047417e86d723e6198c2918a0a823b18041ba83dc815b077c1b489c9099e1f0405681df0e7a0ddc045824506ea117400a81e300fe02040fd920707c2079472782e50d52070408e812683c7119400e82c504e9077e04582ff05fa2704148876915c9051e9dd808a815b022c9dd8a54815302a405689b481b7078c2c3898c815b022c03087eb0fbe11bc2328375015a036c39c825106ee198c30086d901c20f6c1ba84cf002a007423282dd0132441c0ef81db0d3631e42448c2481b70184056837501161fa422e8015028e07ac665808101b60a1415e8353068e19ca06dc3e901b507ae1e8808b0fbe119423786d3003a07aa0a3c08b00c21f7c232846f0da602b41128146844f19cc15e4225803a119412f41478116018405687e908ba00541f481970102194c06dc229087e19b2056c45d002a007423283d905fe02b2054c06108ba005400e846501520f641e789b50eea02b617e80da8153022c03087eb0fd21f7c05483d707a20cd41f483ed004218d40308465015a108c112823314ba28dc52a8a4f148a1454281891511ce089c4e48147049a441c0008c7e84670d1c146422581161a4c11282f30ce508961a98c5719160a1c05e9197182102b604583ed0e42184c056823b0ce608945f98c1917fe02946264225803a11940f5d261231102a61f483ed01161f7c01086350fd20fac0f587b508460dd43908613015a185c3c280a927060d141ed41eb803a119433a83b507b60dd419a41e38afe160c1ae89aa83ab030c6a940f5883603d20baca550a1628aa084c23303d503d620a8d4681bf00e449c40b9a01e3df480b8d051e6d02b61f68617232e184a010c46f002a008400e8465004a0fa436f86050da5028e4da82f713e9022e0458348813f02740018091817a030c657408b811611bc23280a3049a295c04f81d501be081c08483a9012208a405c80f50fc602b205cc09f0f820fb41f489d514aa473431f91f302390246051810906ea037c10381d50172295c04f87c1049a022c0ba809113aa29548e6863f0519042606f820703aa02e452b809f0f82028c1f683e9021205d404887f1229e275452a8a4f239a062631f86470ecd042606f80b914ae028c126808b08de1194114810901ea066c36980a314ae02e406f8109013e1f841db837d03120b1c349824d0116119416e800103c6038463c8e57220e01d20f1ca5706e6027a0c4ca57013e037c05c80a3049a022c237845d002a11940408229021203d40cd86d30fc20dcc0c4419b803a11941944189813e1f8407080028213027c1f683e90fe2453c0c440df81721a4c045845d002a158c1f483ed0146295c04f85d1049a022c142837d0fe2453c144863f06f6075405c86930f8211bc00e8465058605d40cd86690e4e332c04c8001061e0ab408489bb128226f406f869883ab02e40ea81e283d70fb430c41e388de0fb40ba822d0e52)) (q (ReplayFast.packedGroup 6 0xac0208eb504d23a8c23d807b0bee224c44588951092204c03681f90ff2036410b41418186050404e9279001a05168b484b88283050406d80c31fb23f5409b8fd10caa3f2a06dc0b71c02036c0618bcf028a027409582b7097103d600a8687092600b425b806f0dfa03d423986270c460a544b0810e828b18840a0c0531fcd04de7e991971f7904be39c8f2e825749e400684b70bce02042309350824f1a1c25b8b3b26a2189c07a412588fa1204705411d83720fda079c0f31ab9044615982d7096e163a086c535256904260fc82a90cfa0a6ca1140f5802a1a1c25b8071091e1c0c492405380a63f62079c4b70d0e2fc416b82b504fe1b6418187630fbe472a078c177259d0376128865d237d036e055861481ab1c9c93a40ad890a19f40fc917d1126222c42d8871028a1fe2054c4290979028e07a83228117005412a825b005102269a291bf11a102160528ed680d7016426984b1058a0cac208406988420b8a013c24d0dad009679986028043149c190401d85d2220c1084015802a18fc199401580d227d4045801d002a01840128a550f9629748ad89990736071c3b1802113aa0d640138a1d0e8e28ac0ba810d117e4a6c2bf89210f7647141db82f10781009e0f5801c804b00844ea801500d60074034808b01ba47a450e8953004a29140798a0b09d6028c4da820f01590096045801d23d2254c00a80dd143a1c6439a802113aa01ac03483ed07d6308405189b505de02b43808207023a1aa47954021802a018400e806901160c44392888d13ea29743e5841714a90056045801d0fce00540138725015200940e8802106ca1f04042839d01120f0a054c61d07da18fc3248423045a185a044c885123207440108365011600743e087430e12077a012c02703a2022c0348024810b007404587dd14b9009e00e808b0fba2974045801d004e01a405182e708ca11bc3ee80150c3a1b4c09782f0804f009c4ea81d1073a00841b2801501161f041f489e3010a0f2444289190312112a042c1cf038e26040a78998804f07441ce8021002a187400e808b0fce1f044ea836507da23ec58888850c7e108c43287210c2e081c2be4021803a022c3f38a54802b007404587e714aa074400e808b0fba1f041f683e9149e2974010839d0c7e009c4ea870b0896245448b89212416218c8e28085002a0c4c1a389e30c7a1d849e24015811600744ea87dd0e7207443e0846f07da0fac23286730e021c845228211138203c44f18161118a1b641bb8014810b074400e808b0fba29741ce87c100d21d643b487a513c61aec47d83770145009e045801d0fba008431f81d114ba0e7439c83650f8201a41f683eb07d20c4439287010eb21e1c01389151242482c8e287a507861aec8a682f0804f1d0c384918f143900560138015047a1ce404580690612092c113402581460b94093401d83a200943e0806b003a0efc1778084803b022401287c100d6021400e808b0ade11b41778c392626095c0014089804a1f04034808b0152022461c884d028102260428025803a022c1f683eb00c21e343c38089004a1c02054c1cf03ae25ea044c01d002a1014173823b000648c45e7402580d23914030401d80d2022c22e8015004a01fc04080db06221c9498580a905ca22340e9816d026e018400e816b02de051c0448a4112b2289c4dc836305ee01941e48857110a035c48c844325ea2982044c01d01b60c440458725111a005422e8025010201fc09b806102d605bc0a38109261605b403481d305ca03544a789af13c228cc17b806501120cdc13940d58116005422e8025010201fc06d8725026e018400e816b0f361d64188888d02de051c084930b02da01a40e982e5015204941b1811101aa277c50d89a90c9e0222092c943127e0bdc1b083c91102482c9d18fb5127a15fc2c1835d12990446045801508ba0094040807f01b61c9409b8061003a05ac3cd8759062222340b78147261605b403481d305ca0d8c06a92f5024a0bdc032808910ae04444f241258116036c22e8015004a020417289b481130d8c1f583e905ee01941e48857110a220406b883124160cb4221812b1f6a0d0428f8a2e803b04dc04580db06221c94446845d002a009403f930b02da01a40e9808105ca02a44f8801d128a27b44d189fb13ba0d9c0448937123220c497a812513ee044606b844281c31d8c38c92ac81b703840e840898ec20e8c3cf93a30f4e036c4c9401d80d227c4045801508ba009403f801d08ca1da40a788c50132264c4e281c901123acc0bc839281c3038451b40f186b223ec18f82e704a5038604580e10f821f343ea8a5d10362952070c1d70116005422e802500fe01840b580e10ec61f6c40b879b02ae0d640c689e3072e0f14442891914aa03c4088418d80d20ecc6ce416d86d620241ab412f849a066a070c06102d604bc070416b8d26093c0e5412f81161da40a389d513c6075c1ac83c51102482c52e8fb506d6160c51540e180c201a4929402580d227d40e1802505ce1014042806100d2072c04592530ed2278c0e1802505ce10140428a3703ae000c198888114ba482c7da85b70c05009651b808b03860b9c202808500c2072c3b1861b004a05ac50e40258116070c1738405111a1c94042806103961d8c30d846d002a1194012816d01c2168c0978191272a03fa097c46d08ca) (ReplayFast.packedGroup 6 0x4d442c74035800601441fd8053018a027402883fb00a6030405d8693183612641058035167649e40958cab0c3a011c65e841f080622649018cb108f601ea105c05100060fec02980af01823332050c0a11ded01460288002814f0b541e6830680a301440539197022a00ea0e1ce39018632f208ac2b50229029e9d68051232e36e40289197014d06462d9852701fb136c01e817280a3014401a83fb0276000c04e80c31aa6357c69780db88f61822064c0bd1a590146028809b252612dc0e0803507f61a1c34982e705ae2cec08a9279120248fc0c8840526a21dbc31c82b7001a068c1c691070dd21bd479883d30f7600b418486ad027611046c6912b06fa1fdc0ee80fd0fb22ac45678acd0f022b02028c2b1000601445e981c280a300d41fd844102760b9c20281cb00de124c15b923511ea4c1c9ba80c90e421e5c0cf8003056e124c983877711ea17ac950815d22d200ac91a80510156036a0cfc6870966067c0b64051856e124c47a9375260e1c8491a8797214e0f6418382d105160d0489586170df6333491a820f056e124c47a93070eee17ac950817902ba45a401583fb00a214141428b8b1ade13c46b541e3815636e20e5c00303874eb403140c98dca1bc2028c4b30d0e0f642eb881d0f5607cc162810f032618742528050817f032405f412d891e049e0bd820a81bf17dc24380de817f07e44024035806a465c30780bf038601d205fc035232e02fc613809e817f00d48cb8127275e09d201ac035025a02fc09383fb0006014c06081fa825b02fc1fd80030a9e014a05fc03505ce10140938687006e02fc0378493056e45a4950923511ea1ad4015815d0bd618343bb81cb0006078c06dcee91dc211f41fa889122fe036c18040bf806a02fc34382e7080a00dc09393ae81eb353c65140bf8d0e00d41738405006e0a1a01ac03507f6000c13d805280eb01d405f4035806a2f4c04f4035806a027c18c82b08077024404e4035856200d4001809d018633ac69780c3096e1a1c9a8809b25261a4c60d910701ea00ec6818d531ab6042407285c507ae018201ac2b10d0e12dc9a883e7047609cc01a8091051204b41488cad1bd238d41608e32852302dc2408d011a5a352c06482a70a560a443fe428999d202dc6e840e588fa105407240358d0e0ac425b9351047609cc1f380352026351c7188f8b1e8e41fc02786ff0192122c3fe4035856212dc3439351047609cc1f38289006a32d46f88e1f1ce6013c01880c903f21fe441286c31ce100d605a8035054634cc6838d85252207e4064848b0a5620543fc829190762442144ccf1016a3762143c12704e909ee062809c824f0fec34386930006306c05780ab00a6049c13d806f0926468415b9169254248d447a93070056083c0ae81790bd618343bb81cb1aa60a1620a83f5060222448bf888b22c6036c6858ed319e909ee0538002824f170400140a19cae02846b440f3824e03ca01bc4b726a2450201ac037006a3cf20c8c07105ae12dc59d809b25261dbc8df81d3032109d66a78dbe84e71dcc0a740f1834603c20e4c1d7039109be9ba826b9e62151c375861684cf1f74982425f8dae323c16e41b384be48f20afc82902bd054e00587bb03662efc00c8152812734ec0494261805a0054135411189b6044212fc34b237e323a12dc2d7012d095e68181691ab5095614f8ee484a71ec448941d3891e074a126d25b1b9901a61fd8068849711ec23e8e5a83d71a2c0f542499cfe03ec6ef424588f6147210ac29f042908f66e089011d0908ce29a8071120212d40db929f052e05b4280876b215908ae23f847d1d19089e17384051d4230548a0422585ae087e0979140843713b46bb4217a4620044248820b8a76082a108c1790119083e23e847b1ad90836918800d24f23aa2092c67d05520492103d235097107ee0028ccc83df4ff46c841cb8966075c0e587970c4e209a0ebc4b303ad07ae29f816c83c710542108cce83bf1cdc066814b1b4907661dc876e83af14fc347816c829f12dc343812726a2053a0e9c68704f507466cb809c839f12440378535096a05b20e5c4b3031a0722095c493056e04ac77541c989664d448ba816c8387173c0cb4015802a103a0dfc0150ca106e600a8e2a805b0054016400b802a002a0dac0150df9068600a8606833700543bf4191802a4df20c6c0150ec9062600a930282eb0054632416f802a087a0b6c01508ed05ae00a821a805300540144161a5be4b8a0abccf71c11053e00a848f005a11cc15d92de828f13545f380d88283017c6ff80b11b65049623f915e8207040c92588ca8223157c1f8410b855202b2084c4151a09036e29385b10ab9036623e85ec80db13542df817280a734642c4805301563aca029c0db01b23f6403680530156030c088829f1fae07e4018804f093210841f388471706224c4458c3518620984133885b112e1fe408581088223036c1038fd900da03640298fe70d2610845e7812b088204f442582a91fe217ec5a640db81b2014c7f38bcf095230dc08840d980da1a4c06180011f9501b600a80b71fb210845e780db00da06ec0cb8e111c1e2fdc2628071167612dc04d82d70d0e18748df91130ede40ac1dc8899240603646fe8533024a01ec70140d9856a163a036c0db0156030c7ec804f08420f9c0a08eb11d7e3af48cb91691d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x24c16a81a50c22077c3b740a5856a184411691cf0615024e0b086b081030b54040405ba71e065a028c0cd008a0b9c20282b500a2040407c8447136e102c00d805b105208da040c76f075a0c0a02ec4af0d0e4d4402e82d503b101769ad804b24a101460668073064e0c949028d8325c6012c0cd86b0809b0b9c202805c806f00dc001403ba46a0a2201bc037009a00d46aa4037806a00dc01d804d0c4248d402980c11aa9013601b806f007606d43498c1b09261a1c257804d0a6e020402893510342074a040c093010234ba049c081006e00ec3498c1b00ba357c04e80930856354a049c0db1aa5020601b8693183600ec310805d80de124c02684af036a1a1c15b930726a231d447486311b4100ee01a803b00ba34c401b808101563b22040cd310d26306c09580c32021017601d8d2f010200dc3498c1b00ba053c01d80f4810300ec697805d006e0e443498c1b029e00ec064405d806e01bc249804d095e00ec3498c1b01022f5c049862b00ba0142049c081006e01bc249804d0076024c66480af0162345469682b7254223d40bc826e810300dc0378493009a12bc3498c1b0d0e02e4315805126a20176087805d056e23d498382130fbe4d2202ec081014a0172040c06f0926013402c808102a1032606180c1026d02e601b803b019202e40619016817300dc01d80c9017203d606180ab1d8502e601b803b0192409421c86930186030480c81370b622f4c18c80b88193409421c806f092601342928693183604ac15b92a111ea4c1c0ae85eb04de1ddc07a8179019202ac76740c988fa03047e081111e4d014625786870c56368201dc693183600dc01a803b019201440a782b080a3124c02881531af633446be847d016202bc29385b11a8a014c15b92a12342359c0ae84f319dd054e24986870062030c0558f011dae3c0c95082b70a4e16c477a815d085a18ca0a7c4930d0e01bc259816d03ae0adc9a8814e819300ec01a8d550d26306c01b812b0c4101760378493009a12bc34392290c560544647805d05b902960378493009a150c2a284af0d0e18ac9a88da123de0294311403b8126032401d815282cb052c9d2838e814b1e2c052920482a717046664093806e01bc249804d095e0164495826328924d8a040c06f092601342a18545281212bc34392290c5647bc16d92df0c46043c1c7808102a601bc249804d01021a1c354878b0125053e0cf814e82a312bc315810f08221db42ce414f8d66475c94140f5808205f49e740c98076188205ac32f0701029625786310bd2080c12f4093895e4d449028631183e17a2040c151125500ee01b806f09260134257869318361a1c17382b726a21acc9418721031a1e5c0cf92a101260204006803b09260204015800d02ba1a4c60d806f095e1a1c9a8819f0d66013494187210eee149435d920502f2178c0528165015e3482052c4af081a104c34380a5016a18cc4648d6f1152126c10d40b588fa1574052c5c7287d024e01b869318364a840ae806f095e1a1c9a88493056e0134941818d0d661c843cb819f0256149401880ab0182024c0bc90a704d619a410940939d6a3ae475d842d098500ee2a3826b098e50f201bc003006a00dc01d8e1d016e34c201dc037012632ac01d803701264e3c6894093806e02dc07a80c8806f024c01a8d55012632bc01b8093014a333201bc0370d26306c9c7940900b201c425782751255024e01b8693183600d405b8093016a053c0558dbc816b024c01a80b7006e39a472a8269087200c423d82451126464c0558849116236f403881b51cce05c410a8e6e812702dc01b86931836024c0a781e2812702dc21b80b5012602dc0b440b5816a15fc01b84af091e1a4c60d807100b25024016938f0a6e030c149892b035209ea049c0b703c611ec05a80b7006200dc9c78093038609144499193109222c40b88061042b085463a40b5816a058e05b81e2816b02dc01b8071271e06d40618e3680c702d483b4037806a00dc0318d311956032465580f5a71e058a031c03707c600dc01a80b71c3a4e3c01dc0c31c2d00de132803700c6029407a4037806e4e3c01d4265816e018e0318cb923be018c65c8037271e030c71a421b895e043c10d8410837713b42c6406384ca00dc0318059095e030c060892b24f206ec0c981a3072237a471b852b093616c414881c30c5638cc43d810f28aa1e7c1434291818603040dd83911c6e16c424d892b034637a4295863f10f6091444588a9088e4e4a132c03700c60164257892b24f2064c03a8391034632ec9ff849b0b62099465e862b270a32dc658810f0826135401f879f26560a1e99d859084cb00dc031805924f232b41328cb082d302ac6dd4037806a0a4401b80b71af500de1488287006e02dc01a80df817a351201bc0b70d0e1a4c60d803501be35fc01b80bb00a5037e16b84b7006a0a9c6b3934b01be02ec0b4911300a6068c68142959966030c7174291806a390a144c0c100a50a1e01a8285850a029405b8cd0850b36f40558cb28133152c04c4275967a098c13a427b89fe09d62478687210623a415d930684e74d2ca0990e880db10a403641ab83561dea107c3891b99082e8df86d4810b021492b9070810b02146de80b11c5d021605e808480a3126c24f8f02806b1a1c028820b096e00d48cb807505ce0ad416b840500f7) (ReplayFast.packedGroup 6 0x2cec06e830a819300dc00480350d0e03240658037001200d4114930709260132064c2d901921ac2067d1970109032e01b8009006a032c9838493078d03361a583ad0752082a065c2b901930ad4042405b80b600d40048037057202e615a805e80b7016c9838493013d029e067844e80b7016c343917926a21ac49838493014e02e41858efb032d02e600480dd1676065a053c03700124c1c2498035022a0132052c27328264392050c68708b60962040ce670b763982031c2951cc1017e72192670139017673480631afd016e01b9197013e00dc00490dd091e0146220813b0bb611d45c6404d850a000a011cd4f1cd1002601b869300124dec02686cb095e18ac08787630d0e323c9a8860f0402008c0ad87ab048219bc94e871901ce17bc3804023895e1a1c3158c8f021e4d44307922904024c1413385550fbe050c0118281048213e43af404d801200dc9bd8d5d0476002434380370c1e12bc315810f1aba323c9a8937b040201340ad87ab0f620904337929d01ce104427b869504e2332a026c0090d0e00dc30786af08c64074257862b021e3574647935126f6080402687a9199618ac257805904e210448e0816b0cde1d343a4835509f21c02026c4af0c56323c3dd86f70dce013412f835109fe062a026c4af0c56323c02c8271082233748e0834102d62f52005c6bd07c20abc1ee4009806e01340049197047500260268009091e00dc10084af0d0e0284028803700120134005868700b60b6403a405b806e028402f404d80160024026805a80171a4c12780370016002434380a1091e1a1402e87910d5d017601b805d0011014641988e8801700dc308800904021a4c050800b00a2020429c405180a20022005c03700120284223848f040212bc34382e7246a045486e840511d2002c50440a1895e1a1c9a84081a32e1b2a02fc61100bb080429c805190662cf2025c033007a00e4652400b886a002a004c037232e002200ec64b06ea0072004c009013d00a60a593a5134d009e0a0805f018a0812011c7f70f52115200ec36d051a4564013401383b60c2a005c42f0141002600184af0d0e4d441738405006e0ad400580130c2200240c7801d01da03dc116921d064a020402584350372111c3aa9399141a251c28c89fc803b00dc02d82b5014e00dc0058009031e0114009805b095e1a1c9a882e7080a0ad4100802300520f4c0f2804b003900a601b82b505ce1014257868726a2002c004818f00460114009805b04020c2c13e82770096495400ec0ff231e03540284009801600243ec843500b9002601b80450026016c00e8223056a0b9c20284af0d0e4d44116808100460c940258029142e02941ec80092436472a052c0370026016c00e82b5045a0c2a039c4810495007601b84af0d0e4d4415a80a7008a0b9c202802301f2111c12392548027016c00584af0d0e4d441738405006e0ad434286b108c62ef400e8013031e0114a07809300461b44039835481270b540d883ba80e749540d54013806e0ad4358868508c612bc343935100261c940648073239e2c74196407385ce1014257940f0149004e0058037056a1ac421a80130fb201762238aca80274c5c022823f0026111c3918092803b002c01b82b50d62016c0e0938f095e01740c787d9017201cc1ca82d5079a1dbc0708a9d154e2bfc5578af315860d7c00e40b98e4a473c196827d078d01ce005805d031e00dc15a86b100b612bc343935105ce10141009317047220a403993050db20bf42ed8e3a80e70b9c202878b0f0a1c0427c805080bb00dc15a805b014e01cc01b82b5281e011406b868508c61ac402d800b271e12bc343935105ce1014100802300961b440ba835524aa041402e811909f210d422380b926ce0c9c10e939d0e024d143c284750bb62e1c5338b39171e1464032812881731c8ca02405d895e1a1c9a8925500960ad40ee81db27860174185830708220874367936725921fd405c8811277216ec2e280b71d1102e63fa93b917622eb43e58b7e80e700dc15a86b1095e01cc05c80c985aa1dbc3d691c8817300dc25780b8814b008c0524073808a50ec0394023808a006401180cb105208dc19283550d02097205cc68726a20b9c20282b50d0a503c23180a50196229a052c0450da20d5402590a500a101ce022934d262e04044db8051888e102a005c4af0d0e4d441738405006e0ad410080510016016c85e925b014a1844353807301720c5c22191cf0f622e040304073834e150403984af26a205546d2814b02ca08841c581e901a60c2a052c68726a2034406680c8812750149284051895e0b9c202803700b6014404980a5019b0ad419e8081065a08b435840a5895e1a1c9a880a501930ad435892df23ba0324185409380b612bc343935105ce101401b8201017203443089205019a00dc25782e7080a016c06880b900e61a1c9a8809301a709f4025816e812700dc1738405095e016c05c8093056a0c04853830b00c207a42dd8435088e2e32068c0b90d0e4d4415a86b125be08e406480cd85aa069418d876e819320a446f823081731a1c9a882b50022008c06880d3046e08fc9c1827d10521a04204409380b600dc257868726a20b9c20282b50402024c3089205075e4e1c0ac814b07161b7c47f882926850146257868726a20b9c2028037056a0804066817700a2)) (q (ReplayFast.packedGroup 6 0x19c23d842d02e222bc90183f50bd602845d88b9d087e111c62e892b050607845a4806514d9019e04f80430f4216ec05b87c100ce48d472040678012019ca2993ab0e820c1a033ca5b176201a4950938103ce29b40338073887e2e72034ce5b00e61a0c162842709a601a472a4073894e01cc72d4035806a34bc01a8077008616ec3d0809f0f8200248cb8cad232e129c15a8c27196232f434183e508f610ac21388f9197214c42478ca7080e4fa40ca8b9c806b01dc021809f006a025c8078e1707ca11ec216831902e23df49f988ac812f010c2dd84a7013e02a491a8e1b07ca11ec216868302e223e445a85311206379c95182c5012d02a604f80430b761e843e08009203611ec019842d02e222bc90183f50bd6032c050c7bd23c64eac0d6800b222500d603b8043013e1f040049197006a38b423d8033085a05c4457920326f20fd42f580a11c6a123c05481f723c61aba054c7131c5a11ec0b888b512062ff45fc87a1173a10fc719844700b212c4268863f231219fc7c740a1894e028201ac09f232e010c3d087c100120ad46138035091e101c2238435173900d602185bb0f421f0400480351c8200cc2168171115e480c1fa85eb0d62478c05440cf87ca16ec253842901f623e4674853111e2340203bc495016e34bc05b8077013903362dd87a101971f04054407780861e8404f87c100120ad4613807701962d8203bc0390902010c2dd87a1013e1f040048d5f00ee10ac0b888af24060fd42f586b123c62ec45818b9d27021102065d45327560c1a039c68300e5032605c8bb1077a478c99186ee8087000c02180090186358a021c0030086027400492351ca2002429640438012428c04e849b0b7614b40648cc11b3e124c5e992a1056e149c67e815d0085032629685bb085a39445e992a102ba434429380fd1eb5027e04f82b081732ec4a298b7e8143016c719409f8006072c04f830109261f0400482b7080e4a840ae91a1246a16ec05087a10153176c5d840a18b7602a466f8f1901423a9a054c49b056e124c05580a79b3e33f4052c527008502862168190813f354c045c0ab1dc102268ef8cb880e74cf487140378bb61bba01aca65024201cc72b400b88b611a2004c037001602e40048693006a0a94079937b013d00a63b88028810b05e410b407b88f602a202fc4a3070d0176154810280b710a40a3402388f6008a028c53d0ff50136240822a8087120c279402d8542047a011c4330b49007e1f28242803b0f64376401588fe1e72007c0b701bd002e01b9197001200d402f8037232e00dc15a8693006a0024152805b00161e2c343800f0fbe0f5400a92270da61dbc41f82fd21c10056005800f0d2600d400482a500b61f7c0cc8037056a1e14343804304b2028423584b70045003e01b82b5009a0b5c183400b806e465c0048693006a0a9402d800b003a01c40da802c801700742478015006e01440da800f003e0174342800a80bb1a4c01a8009054a016c01b843d014a0322011c693054a1104011843b011223449c1833f03fe029c045401d806e1a4c01a8009054a016c042807100ba033400e405d80121a4c01a82a500b60214016c02d006e007600a807b096e0664343844100ba00749a2402d8d4e00b203dc4b70d0e0ad416b807a810b00d400480cb01090336343860b0c221a9c0e440cb80a212cc349803500120a9402d8015033200dc09d8441004603249a2862f05fa09dc8f982530dd21e5a064c6870c1618443538a090391014601a8009010a00dc15a80150d2600d400482a500b61a1c220802300a2489c064859705fa394a028c0150d2600d400482a500b6033498280510143037417e86d480a300243498035054a016c00a80370046110415a819901b6022200ac037232e014401a8009002a06d421e80a514110056067803500121104042805d006e1a4c01a8009054a016c0508051002a032c9a24015921246dc38c82390f2e1ab400a40cf80a212cc3439351006e0ad4349803500120a9406782d716760c2c12885e504fa0472067c009006e028415a8441006a008c0648693054a016c8db80cb8c5e47cc37486f50f2d032611c89092689014601b91970142014401a8009006e123c342805e80a3002402840a18d2600d400482a500b600dc343860b0c221a9c05081c90276110450440a1806e00243498035054a016c05086a7019e00b634384b7005a06cc12c40a18142002406e8b3b017300dc8cb804c814300243498035054a2b2402d404d801200d4026405b801200dc01a868700b612cc05087ab04b20b6405c40a1801200dc01a86870142437406482d900bd032601b80a121ba016c06580d4814300dc0508009088a03243ab805b096600d406b9345215d028624980e100ea034c01b805b0012028439b84b30192035c2228757006a039c19f8089215d039e2598c6e81c3034c01b800900b612cc06480d70d56125a069c0370012016c25980c901ae1aac2498445006a035406980db85a20c12065c009006e00d406540d5806e002402d80350c16184406a808481af1a1c00e82b505fa09dc97586b081ab1a1c03784930391034e8c380890045032601b868701920b640048035017302e435840d1835e4f42065c26117c231240618c868193032434380370c1601c402d86110392124c35580cb001200d402f40cb8012) (ReplayFast.packedGroup 6 0x46c0df84f7021901ee27b811a800f02740038d5280630aa4254402f80f63662003c007023200bc018909b018202ac0299231001a49e4770408ba072212c8874031805e4e3c045402f8232001c0458031005e426c1038288805f426c1448491051e490c18c901b21fa49a4017847f212a3d347ca830107ce013c91640318232001c84d8031040e0352018c08b0232001c84d80c11fae134c074829f248643f4248828f058a24ac85181a9030a490c24884b100b2406ca1184ef230a187447784111196098c3bb889e805f00c40178f3a809b0024026938f120239940798e88823302dc7204115888e043a088c4b100b201c40d084f728b24d8a087cc5d18464d8c1a0833f0fad04162ec83d900b20e4462e94010e9a4aca081c5d90a9a0f6472240ff9d0203c46728df681f33a146288e96813314c404c40f7981a314460540f59cfe44646f940f398a239f2078ce810b6e3a4a076d4231c45039e74185b71d29001e003809c81c3068c470852901e1037e9eb82d301a102be0578d1881bb16c4892409fa3f2027a068c1af24d600640db84b50a822c8c58d814b0dee034206dc3ff0131035e89c884b209102967d58f6b0582443204fc49b0b624322047ce691bee3a4c29585b1011e3a02013c02700c101963bb877d041d001e6a9809f10e6101406a808b000e019425c8bd301ad019618c8f94800f1a0c0458319093a11f406d800702ba3e54295816718b6406c0528f4d03f20aa416282cf05a6010495c925500fa0be44a880651365001e23e8f950a56406c0fc82a9014a0b14a1192b910b20f9c0038839053a4252052c4d327ae42544ad80a50601036e045831908f23e5406bcf4d0582426206ac0c11fad027e04f8d5280ff05e425981a70a82190c8b08011029601fc2d584610da618ac089409f880a21cc0458d5301aa027c48090a2813f0c6404f80d701b603748518009247e3ea487d81930a5616c404790f881bb43b400490ea81b7428c16b821f1096427a06bd38f2145027e04f80d581823fd49c78052813f11f418c809f07ce126421080d5206a3e0400489010a5640cc998903081ab0acc147845b08c2428c069cee505ae3b7a04fc09f206a4e3c816409f813e0acc77290a2819f34347ed93f6819b1a0c88c40cb807e0862064ce991bca33dc74340bb893e126c6e240b988fe126420a8fe9108d00f601e805a81670c0485190d121623d6c054c5b10a4e105407e40a7883a0ffc052c3e7084d028e5c294548143149c931409fa81231da04cc4a12302109203dc5b70b62363a031d1c1020226dc07c4037817a00da007c00f00c5005e00b910680ef064c0474043808602947094027804e0c0201ac027006a01dc73a80b31b0d01de013803500ee02ec01ac035004e38347fb80b71a4501de0608cba804f000c03b80c5004e124c03785bb006a1f04004805300f61e8404c84b1188607dc3db876d02d9026601a807705ce16ba03dc03500123f9a013c077006a0024062849b0b76014c01388db017a384c039807b1c11009e173802680ef027403b848f006a1f04051809f056e0a3c8b48083001a05fc04c862500a5026625884d31256026416793610682045c8a1830b26c6198c145409f8146029c04f8035100211ec00480a11c25028e03b848f0b7600d43e0800901520adc20380a30f42310a054c09f006a1f0400488b70f4238042ef85bb0f82034a053c09f006a1f0400485df017101de04f85bb006a1f0400485dd019202e403b80a701aa0332053c00901523f5203bc5bb0f8201dc06a80770b76126c0658493056e45a404180c10082057405340cb80ee02960608cc080ef126c2dd87c100a602943d08077176102e62dd87c101963f2c83787a103a202e2065c5bb0f82033c06580d58f42034e5d880b90f7a0ee40e38b26819f1f047fa8e030f42124c15b8407176103262dd87c101461e8406440a381463b040558d28819b03046a840a59c26401424982b722d2020c020815d014a3cd2065c0c11ae9028e05780c119bd027e01a8d4f0146027a054c49b0b76014c039807b1f9d028e2408009008602ec050c49b0b76014c039817100f610b468f4073896201643d0849b0b7601ca04fc035099501ce45680970d8e22a4162861d22424cfc2084043817602dc6944037818632ea01ac3010006027c3e08009006e00d43de945323c64eac0d69121264610fc2918b9917361f445be4035806e11ec01a80430f42027c004807305ce16ec2538059096246241628097097a104c3d74097896201642dd84a70f4222d445686c7120622a430e92a30822115c0dd4067915a05c201bc1d5006b010c04f87c1001200d4033809708f600fc01b848f014202a43de81f723c64eac0d686af224217ac05180ca815316ec3d0847b094e3524039842900f6033c02c84b10d8e115c30e91032611028601b8035012e00fc23d806700861e8404f87c1001248d405493ab0142134c2f585230197436c0b840a987ca01cc0548cae80e7148c03940a9894e241c26982c51a0614c442e4037806a025c01f847b013e1f04004803701521ef49d581ad2242028c0b888af063a028201bc5bb013e1f0400480a928a6478c9d580a10612308401b40a9819a010a04bc0671aa501de9d584d280cf019c04e40699c9622ba033c0350062010c2dd869318361e8404f87c10012))) (q (q (ReplayFast.packedGroup 6 0x10b403f8031271e4fa4032811509a60b149c78089820a11ec0648249010f025c0b8407f8a5e12c4216847b07ca00c49c784d327d231740c181310d6e019416283d30cf607d42d684bd115e22b442a920301da45f46318de680cb11ec1f286b71c5237ec5e18e96809b0304026404f9d02038c710404d802e004c20280b71c0206dc25a853512024a7c0d78391052e17546b093d7009a14047bd823305a61bdc88387b907a64db485b82790ae20072018c033085a014c708938f0062384c077941e809b14d494f81af072217546b0818327ae06dc85d811303e247f40068087020100c62978132802f02ac00b81630026001c0608031053e0acc759830109520f9424891a1010a10b4103849b08f645f4712888b1de208342989262806303a47594017880a001c00981630156005c30a402987e645f479384d91f85006e1f9917d1e8613648244017892248d40c28e2701064864267829f0eee4de444985a90156005477888cb040d005624881852432389c2ea853500de12cc91781bf01aa041a009c007080a005401480c1002e004c0298319003600c40328f77060201342d8807f1f763eac0278f2480ff10b46828f5a80cb0c040a6888b28aa0522027d2a102ba02a2018c42d07ca19f4047401b8182004c0298017003600c402690d08063030400b801300a6006c18c803308f60f940448f771f361a0c180849d0a6222ac8558f532042013c05f401b80360c0424d806500620a3c04682b308b611840ae80d3016500c633e849b063200cc216847b00fe08940458f2d07ea00c4445855b16323eda03fc03307ca44447dc904d009e042a032c67d063200cc21683e514e211e414f90d10ab649e411280471f6e02b4812401b863210b423d83e500360c04032808d02ba3d4c7cd867b093a14c4487880f106e42ac2c28899264d01961c28064803710b423d8a7108f20a7c620904b2072314482340138182005c216938f0026006c7ef807f2016401c24982b722d216c429380830082057407e8f3480ff10b400b801b1fbe00cc23d8093060205344458b4e80374e3c00b842d07ca3f7c00d90070cfa109a00dc033085a0f9424e867b00b6109c7ff40138182005c009938f18ba0f4c49581a9096201641da940909720adc9f18114802724ac0d4831909a60b142588059076a50249c780c1002e10b423d801b0142028c03f808d056620a4009407fa84a01fc8278f8702ce06440f740a388f2509481440a1803619ec21683e5011f109c180401ba71e006c86840659e8233dc823401ba81212c402c83b509a60b3c18c8c5d07a6006c33d938f227a24ac0c982c508f60f94050808d02ba0c047cd890f1ea5006e21683e524aa29c423c8181053e07d462085ad20963e14298880e802f005c9c7890100a5005e0478053217600348b484b927ae0b4c18c8065058a06bc25a80330036028c05280bb051e117c6b08f5b002e0f4c0728fa2817710b403f8fa305820522051c033093a043200dd3ef27ae0b4c85d800d00360b1403281af036e12d4019842d08f6028414782b308be358400b882907a649b411b85eb1f220fd40f99193103d028621694250951024e0208144811f0e440478fe7072200cc24e805b1fb9023e1c88fde8113465c25c407fa84a3d0a032d0bb001a4f5c16981af096a46840c0845f0412358400b4029802a001c20280650052013600484b8805302ac0608eb3005201340558009085a01fc04480bb08f610b401980090bea0fd444583e50602126c0504089806610b423d83e508f217d418083f50936149c5c2407f80520134055800900fe023c1088088811f002409e85f5085a022492d8d930f32111c5ca407f815600cc216847b14e211e414f85f507ea224c8c985a9116201fc78a81251d9901fe2df8234805300a402680ab08f60c0424d8ee70a4e0f940514029809a02ac060802900fe3a8c26d84e51d6e04d40918a6a80ff01fc06080ab005202ac044cee71d4a0b0475440299d6612cc85e91a114e211e40c084610052024c0478ee30932013c044861d25a6226490188471d890226259935101121b5a05dc08d060205742d8852701fa3a92047c46108b64d44315922b01131b4c16882fb24aa07d42cd81ec80cb001c02680ab1de202ac24e803300b63b9a026c0ab1dd1005605b800701a20024019842d08f6101400a82d7096e030493c938f2226014c0c981ad034606bc026822500ca304c7358e951bf212642d88527106a378c04483f51116225c4548b192056164433c86dc811301542f5815f1a79019625b82d7222606bc0d1938f085a01948c185f3232622c47778e671bea126433e852b0c99019611284b705ae444c0d781a303264e3c0474015832e034400380ab0112005405d8dc500123724293847b07ca498c44594551b81005600480ab1b92022435d8065047a00246e48033085a16fc26a9455018e464c228852b116236c400a824c81a3001c0e580b71ca202dc0608e4901a20464706814d11165154704411980a60164019842d27da38247ba85bf09aa14ac93b817281a302dc0688119016e10b40708301029a222c0248dd281a30e449eb82d301a204666f5849d08f60f94295868310e2222ca2a8e4681bf241c06f410f888e398c1c8810e821b016c0a440f39be6241c70440d5892201bc0c4868d095e061471385d52432) (ReplayFast.packedGroup 6 0x35946c7400580160034003809d000a02bc666400b801a001c2de8d18800f0274006800700360054005801724d2021200bc023091e07f400b401999ee32da00bc53b02f625bc6a780188017005400d809d001a001c0058185011a49a46818301040e07ec6978ceb0a62126c00b400b802a006c04e800d000e10140118caf0396002400e84350016009a00ec0091ac60c0468183e508f61a0c63188ad1116205401c8bdd26ee0aac26785eb003a01e445c804f0bb2009a00ec29f1a2205c40304015803602740068405003a48d41038491030a00540fd828f2432358c697877700b9007600d809d001a001c01180090396123c0388391253e0a5c9eb84b5036e0edc0f591fd1a71006e04e800d000e11ec1f2801b003a07ec25c8d5b093e007c48283010b62009468182111a5e17ec93188ef0d3900960fd83e5033a03ac675804114e211e40c0829f1a5e17ec33e9263115623bc422888b107a1a841fc80cb0aae17c200fc00d1ab6006c25c809d003a001c00f8d03042205e485e81a71a5e0ec467586430bf60e0c00884c900fa224c14f885b0b71007e04e800d003a07ec24f8d5b003612e4003867d005233ac012801e80530274006801d03f6127c6ad852b000e11ec1f2801b0972498c44584791a5e00948be40238d8a32ba00dc09d003a45a40158007254205e40ae800d0036356a00ec00d000e02740e28023003a32bc6ad80e1120e0c046758c611aa9008e00e80df0395007665782571ab600e400dc5b51a0614ac0364019806a330a00bc19d0399004e85d829727ae015c926400d813a001c2028013002e006400e803b080a001c0098017003200740148289097248c4006802324f203a414f926909220a3c018801b00c100c671284a8805310140038013002e006400e8289080a001c00980170032008c9349231030a17641ec800d172238ec0f892790052025409c837b061100a6a0083d91c8a4acc1bf886a804700749218288803b1244038938f00b212c4269892b076a3244167801d056e48d40418023037a045c8a19363079634449b080290d9215940b640298cc60c2a011d1690022124415b808309a6073c018940902222064358856f00a100760609269271e007401184d3058a4e3c9348491051e00a403084b9003700cc216847b0036464c4588171060100a6216847b00c2021c1804023a486008a00ec4b1192201641da892b271e49a4248828f003a00a408a8447037a045c9b1402989a60b142588059076a24ac019842d08f604140de8117097200a4449890300d617e200ec4d3059e12c402c83b5281249a4248828f2486073c0db85cb0ba623b409a801d00631b24175401da28a1d3493e80b48033005c0098007080a006406080b700620024021847b003a03e4736401d801200c40218053003a0114026842d08f6032412485bb00be033c0878cf71bad013600483e508f6222400e842d008a00cc4788067009a0fcc267804f0b5a12f4456889700aa017c68680cd1bdd017e7348c511d0101561178e92809f060c99b928d10d501364459193112e22c425e80f11a1a02047374045801217641ec8e510f1e1fcc3cf8e430d06017c726401d801200d4030800b891e1e3c2ec83d902060074587927d0fe6060c3a6886b08ce002c2b9866709ce0c2437b82d30f7d010e05b8031085a010c004847b008a018c7068e131c2a01cc0b84045891e00243c784d3059e0bac48d86c90d5d010e0188009004e04147004031818214d424780090062014c94f82970baa4f5c0db91fd0ae60b4c16691a680630e442c440239e5205247f380fb00c1006600b8013000e101402680c10062006401180b71cd6378c74a8033085a11ec74180e70085008e0188053008a013c297847b07ca022412d923f0326008c07f918300fe222c33e80f48047126c7348e630b6e008a027c52f00663a4c7338c0d19263a5c33e80e30ab60954711404586020894297842d08f60f942c980448087136442f40198062014c23d83e5003202dc4788e951cd637e40218e8301ce14c403b923e808723c474a8e6b1bf23a7429880db1d0500660188053030614bc0328043009e022416b927901364a4c00c8055025e223a044c47b011239b46288e84811301fc7318c931d0101fe24d847b0b6e3144044406781ee3012027ce931cce30346498e9724f2026c949801900aa223a021c52f11e200cc216847b1a7a0fd4445889700ce126c021807f24f2011c02785b7053202260118e6880ff39b421280d680cf11ec216803307ea222c44b88931006388c7498e671cfe09a424c93270cae144405c40658a5e23c4216847b07ca08941808045808a39b433e8dfb01323a12022c0450a62203c2db8148808710b423d8043008b37cc6288dee808719ec23d83e50a62446447c888b0b6e45f47104031808600c403180b71c21010e018842d08f602dc74a8e11271e04142698e831d3a3a7c162809726b100c623d83e50a5e00c402280631c1a383c24d918300464e3c26988931116010c162890324c6160494c4063a71e0452022c52f008a018c09f89071c1a373c67b80f280c7134c162938f008a14bc216847b07ca01940318e0d02ae373a031c42d011101162978e01008a09fc258805918ba060c09883d3064a018c1c08a6926c50196709867d1bf63a5c082911900ce089a018c52f0962)) (q (ReplayFast.packedGroup 4 0xf942db83ff11f1001e00b800b000e04fc00d9197002e00340028319016233445e28bc7005a3322003c017000e002e02980c50009001e00680050162333400d91970926468400f84150012003400b8d8108f6008400584bd115e480c0038009001a005c6c0847b097a22bc90180150092016c01f8ce68043006c249801f082a00141738009001a005c6c0847b096a06bc85d93d7036e061c02382df067a0ea41db91a303e616b425e88af115a225c20084ed0b561494725401f802e00346aa401b8012003400b8d81003a001400d82e7017a003c65c8cb7000a016c02580a7217a00da00ec05300ea065c1cf86c08037003400280bd1972329c2958cb7002e003400280bd05c60b9c00780091b0211ec03480d8802f005c00680091ac5005e00f800d000a00243498c1b003a006c00b818522da49a49188011025a0c0424e847b07ca34bc1368d02803b00346ad801d000a127400d800d08f60f940589197004633640108cc880470b9c00484b100b224ac0c987af0e96104c20884ed0602027c777401d803a007ea208004803b006c1c88005093a124c00680b10892468466a803d1989001e0038cf480370244002400d8186003200bc48f00de12b429a816d0d1207ac0c285d512de0c34917807a802b35e467981091a11002e06e802e800f) (q (ReplayFast.packedGroup 2 0x2400e800505ce02f466588f10026329400c8cba8017003400280b1199a00340079197000e001400b80c500a6355400a924300160c0200acbcd179600b467f400b801a005c6aa841500123604298800b1ab1003e0038009001a005c6c0801d000a0b9c05e8ccb001e004c1718ca7197614c465b800b88f6) (ReplayFast.packedGroup 1 0xc0068d53000a02c4003800505ce00040068ccc800f00240068d63002e001c247800b001e49a44068005002203140938052801f001c0058017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30455 : (runProg 6 (evenMask 217) (s30455,get4 s30455 0) p30455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h56 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7475,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4560,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1787,(R (R Z6058 u30 30) u94 94),Z1787,Z1787⟩,⟨Z2564,(R (R Z6935 u30 30) u94 94),Z2564,Z2564⟩⟩,⟨⟨(R Z296 u72 72),Z3614,(R Z7663 u104 104),(R Z296 u72 72)⟩,⟨Z1030,Z5072,Z1030,Z1030⟩,⟨(R u37 Z1909 37),(R Z6560 u98 98),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u37 Z2714 37),(R Z7018 u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z510,Z3823,(R Z7764 u98 98),Z510⟩,⟨(R Z1248 u72 72),(R (R Z5188 u56 56) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2220 u108 108),(R Z6767 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),Z7139,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,(R (R Z4176 u56 56) u120 120),Z708,Z708⟩,⟨Z1446,(R (R Z5747 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2385,(R Z6854 u68 68),Z2385,Z2385⟩,⟨(R Z3180 u30 30),(R Z7310 u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R (R Z7516 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z914,Z4612,Z914,Z914⟩,⟨Z1825,Z6161,Z1825,Z1825⟩,⟨Z2606,(R Z6952 u108 108),Z2606,Z2606⟩⟩,⟨⟨(R u8 Z354 8),Z3661,(R (R (R Z7694 u30 30) u94 94) u98 98),(R u8 Z354 8)⟩,⟨(R u21 Z1096 21),Z5100,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1969 37),Z6700,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2778,Z7036,Z2778,Z2778⟩⟩,⟨⟨Z578,Z3864,(R Z7803 u104 104),Z578⟩,⟨(R Z1330 u30 30),Z5282,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2243,(R Z6787 u68 68),Z2243,Z2243⟩,⟨(R u121 Z2977 121),(R (R Z7177 u30 30) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,Z4264,Z751,Z751⟩,⟨(R u27 Z1565 27),Z5799,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,(R Z6873 u68 68),Z2429,Z2429⟩,⟨Z3219,(R (R Z7350 u30 30) u94 94),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R Z7542 u104 104),(R u65 Z66 65)⟩,⟨Z935,Z4672,Z935,Z935⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z6370 u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2649,(R (R (R Z6982 u30 30) u94 94) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z371 8),Z3718,(R (R (R Z7712 u30 30) u94 94) u108 108),(R u8 Z371 8)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5138,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u57 Z2070 57),(R Z6729 u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2827 u56 56),Z7080,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z621,Z4064,Z621,Z621⟩,⟨(R u91 Z1381 91),Z5401,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z6818 u30 30) u68 68) u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3073,Z7209,Z3073,Z3073⟩⟩,⟨⟨Z777,(R (R Z4356 u56 56) u120 120),Z777,Z777⟩,⟨(R Z1627 u30 30),(R Z5954 u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2447,(R Z6894 u108 108),Z2447,Z2447⟩,⟨Z3264,(R Z7401 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3563,(R (R Z7641 u30 30) u94 94),(R u8 Z147 8)⟩,⟨Z992,Z4728,Z992,Z992⟩,⟨(R u101 Z1892 101),(R (R (R Z6502 u30 30) u94 94) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2682,(R Z7001 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z478,Z3776,(R (R Z7731 u30 30) u94 94),Z478⟩,⟨(R Z1197 u85 85),(R (R Z5168 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2140,(R Z6747 u68 68),Z2140,Z2140⟩,⟨(R u57 Z2926 57),(R (R (R Z7118 u30 30) u94 94) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z673,Z4127,Z673,Z673⟩,⟨(R u27 Z1399 27),(R (R Z5505 u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2355,(R (R (R Z6836 u30 30) u68 68) u94 94),Z2355,Z2355⟩,⟨(R u57 Z3118 57),(R (R Z7250 u98 98) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z810,Z4488,Z810,Z810⟩,⟨(R Z1656 u94 94),(R Z5996 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2490 57),Z6913,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3296,(R (R Z7439 u30 30) u94 94),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,Z7483,(R u1 Z17 1)⟩,⟨Z885,(R (R Z4574 u56 56) u120 120),Z885,Z885⟩,⟨Z1808,(R Z6072 u104 104),Z1808,Z1808⟩,⟨Z2571,(R Z6939 u108 108),Z2571,Z2571⟩⟩,⟨⟨(R u8 Z308 8),Z3620,(R Z7668 u108 108),(R u8 Z308 8)⟩,⟨(R Z1038 u68 68),Z5081,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1913 37),(R Z6614 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2732 101),Z7022,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3833,(R Z7772 u104 104),(R u27 Z522 27)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5192,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2225,(R (R Z6772 u68 68) u108 108),Z2225,Z2225⟩,⟨(R u57 Z2949 57),(R Z7148 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z718 u94 94),Z4184,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1470 u30 30),(R (R Z5757 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2394,(R (R Z6859 u68 68) u104 104),Z2394,Z2394⟩,⟨Z3192,(R (R Z7332 u30 30) u94 94),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R (R Z7520 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z922,Z4624,Z922,Z922⟩,⟨Z1829,(R (R Z6250 u30 30) u94 94),Z1829,Z1829⟩,⟨Z2623,Z6957,Z2623,Z2623⟩⟩,⟨⟨(R u8 Z359 8),Z3668,(R (R (R Z7698 u30 30) u94 94) u108 108),(R u8 Z359 8)⟩,⟨(R u21 Z1102 21),Z5112,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1973 37),(R Z6716 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,(R (R Z7057 u30 30) u94 94),Z2797,Z2797⟩⟩,⟨⟨Z589,Z3874,(R Z7810 u104 104),Z589⟩,⟨(R Z1354 u94 94),Z5296,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2281 37),(R Z6791 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R (R Z7191 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z755,Z4280,Z755,Z755⟩,⟨(R u91 Z1584 91),Z5841,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2433,(R Z6877 u68 68),Z2433,Z2433⟩,⟨Z3239,(R Z7359 u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7550 u108 108),(R u1 Z89 1)⟩,⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1873 37),Z6460,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2656,(R (R Z6986 u30 30) u94 94),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z411 1),Z3742,(R (R (R Z7717 u30 30) u94 94) u108 108),(R u1 Z411 1)⟩,⟨(R u21 Z1152 21),Z5151,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2106 121),(R Z6734 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,Z7086,Z2845,Z2845⟩⟩,⟨⟨(R Z643 u5 5),Z4084,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1385 91),(R (R Z5414 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R (R Z6822 u68 68) u108 108),Z2329,Z2329⟩,⟨Z3089,(R Z7231 u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u8 Z786 8),(R (R Z4408 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1631,(R Z5962 u68 68),Z1631,Z1631⟩,⟨Z2452,Z6898,Z2452,Z2452⟩,⟨Z3270,(R (R Z7423 u30 30) u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3569,(R (R Z7645 u98 98) u108 108),(R u8 Z160 8)⟩,⟨Z1005,(R (R Z5017 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u101 Z1896 101),(R (R (R Z6508 u30 30) u94 94) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2689,Z7005,Z2689,Z2689⟩⟩,⟨⟨Z484,Z3786,(R Z7737 u98 98),Z484⟩,⟨Z1203,(R (R Z5174 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z2168 u98 98),(R Z6752 u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2932 121),(R (R Z7122 u30 30) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z680,Z4136,Z680,Z680⟩,⟨(R u27 Z1403 27),(R (R Z5668 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2368,(R (R (R Z6840 u68 68) u98 98) u104 104),Z2368,Z2368⟩,⟨(R u121 Z3138 121),Z7259,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z819,Z4512,Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6012 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2537,Z6920,Z2537,Z2537⟩,⟨Z3303,(R (R Z7443 u30 30) u94 94),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z7503,(R u65 Z21 65)⟩,⟨Z901,Z4584,Z901,Z901⟩,⟨Z1817,Z6088,Z1817,Z1817⟩,⟨Z2585,Z6943,Z2585,Z2585⟩⟩,⟨⟨(R Z326 u5 5),Z3637,Z7680,(R Z326 u5 5)⟩,⟨(R u21 Z1044 21),Z5085,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1940 101),(R Z6626 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2748 u85 85),Z7026,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z548 91),Z3841,Z7785,(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5215,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2229,(R Z6777 u68 68),Z2229,Z2229⟩,⟨(R u57 Z2953 57),(R Z7152 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4204,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1496 u94 94),Z5772,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2406,(R (R Z6864 u68 68) u108 108),Z2406,Z2406⟩,⟨Z3201,Z7338,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R Z7526 u98 98),(R u1 Z38 1)⟩,⟨Z926,Z4648,Z926,Z926⟩,⟨Z1833,(R (R Z6305 u30 30) u94 94),Z1833,Z1833⟩,⟨Z2632,(R Z6974 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u8 Z363 8),Z3691,(R (R Z7703 u30 30) u94 94),(R u8 Z363 8)⟩,⟨Z1114,Z5128,Z1114,Z1114⟩,⟨(R u101 Z1997 101),(R (R Z6721 u68 68) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2801 u120 120),Z7070,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z603,Z3880,(R Z7814 u104 104),Z603⟩,⟨(R u27 Z1363 27),(R (R Z5323 u56 56) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),(R Z6797 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7198,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z760,(R (R Z4298 u56 56) u120 120),Z760,Z760⟩,⟨(R u91 Z1591 91),(R (R Z5849 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,Z6885,Z2437,Z2437⟩,⟨Z3251,(R Z7375 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3514,(R (R (R Z7633 u30 30) u94 94) u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),Z4700,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),(R Z6468 u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2663,(R (R Z6990 u30 30) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R (R Z7721 u30 30) u94 94),(R u65 Z443 65)⟩,⟨Z1181,Z5156,Z1181,Z1181⟩,⟨Z2119,(R Z6739 u68 68),Z2119,Z2119⟩,⟨Z2852,Z7091,Z2852,Z2852⟩⟩,⟨⟨Z648,(R (R Z4107 u56 56) u120 120),Z648,Z648⟩,⟨(R u91 Z1390 91),Z5474,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z6827 u68 68),Z2341,Z2341⟩,⟨Z3100,(R (R (R Z7241 u30 30) u94 94) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u8 Z792 8),Z4436,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1642,(R Z5971 u68 68),Z1642,Z1642⟩,⟨Z2461,Z6905,Z2461,Z2461⟩,⟨Z3277,Z7430,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3575,(R Z7652 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1013,Z5058,Z1013,Z1013⟩,⟨(R u101 Z1901 101),(R (R Z6516 u30 30) u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2696 u120 120),(R (R Z7009 u104 104) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z498,Z3811,(R (R Z7742 u98 98) u104 104),Z498⟩,⟨(R u8 Z1209 8),Z5178,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2175,(R (R Z6756 u68 68) u104 104),Z2175,Z2175⟩,⟨(R u121 Z2936 121),(R (R Z7126 u30 30) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z689,Z4152,Z689,Z689⟩,⟨(R u91 Z1423 91),Z5677,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2375,(R (R Z6844 u68 68) u98 98),Z2375,Z2375⟩,⟨(R u121 Z3149 121),(R Z7268 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4528,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1733,(R Z6026 u68 68),Z1733,Z1733⟩,⟨Z2551,(R Z6924 u104 104),Z2551,Z2551⟩,⟨(R Z3312 u120 120),(R Z7449 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7507,(R u65 Z25 65)⟩,⟨Z908,Z4596,Z908,Z908⟩,⟨Z1821,Z6124,Z1821,Z1821⟩,⟨(R Z2592 u98 98),(R (R Z6948 u30 30) u94 94),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z348 u72 72),Z3644,(R (R (R (R Z7690 u30 30) u94 94) u98 98) u108 108),(R Z348 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5093,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z6660,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2774 u56 56),Z7030,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z560,Z3860,(R (R Z7799 u104 104) u108 108),Z560⟩,⟨Z1307,Z5268,Z1307,Z1307⟩,⟨Z2239,(R (R (R Z6782 u30 30) u68 68) u94 94),Z2239,Z2239⟩,⟨(R u121 Z2973 121),Z7161,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,(R (R Z4240 u56 56) u120 120),Z733,Z733⟩,⟨(R u27 Z1558 27),(R (R Z5783 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2415,(R Z6869 u68 68),Z2415,Z2415⟩,⟨(R Z3208 u94 94),(R (R (R Z7346 u30 30) u94 94) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3446,Z7533,(R u1 Z42 1)⟩,⟨Z931,Z4662,Z931,Z931⟩,⟨Z1837,(R Z6318 u104 104),Z1837,Z1837⟩,⟨Z2644,Z6978,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z367 8),Z3708,(R (R (R Z7708 u30 30) u94 94) u104 104),(R u8 Z367 8)⟩,⟨Z1140,(R (R Z5134 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u8 Z2020 8),(R Z6725 u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2805 u120 120),Z7076,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3891,(R Z7828 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1377 27),Z5375,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),(R Z6801 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7204 u30 30) u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z770,Z4312,Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z5863 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2441,(R (R Z6890 u30 30) u94 94),Z2441,Z2441⟩,⟨Z3259,Z7386,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R (R Z7637 u30 30) u94 94),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),(R (R Z4718 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2675,(R (R Z6994 u98 98) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z462,Z3756,(R (R Z7725 u30 30) u94 94),Z462⟩,⟨Z1193,Z5162,Z1193,Z1193⟩,⟨Z2132,(R Z6743 u68 68),Z2132,Z2132⟩,⟨(R Z2856 u120 120),(R Z7110 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z669,Z4120,Z669,Z669⟩,⟨(R u27 Z1395 27),Z5493,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2350,(R (R (R (R Z6832 u30 30) u68 68) u94 94) u108 108),Z2350,Z2350⟩,⟨Z3105,(R (R Z7245 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z804,Z4464,Z804,Z804⟩,⟨Z1652,(R Z5982 u68 68),Z1652,Z1652⟩,⟨Z2477,(R Z6909 u104 104),Z2477,Z2477⟩,⟨(R Z3289 u56 56),(R (R Z7435 u30 30) u94 94),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3591,Z7658,(R Z272 u5 5)⟩,⟨Z1019,Z5067,Z1019,Z1019⟩,⟨Z1905,(R (R Z6538 u98 98) u104 104),Z1905,Z1905⟩,⟨Z2700,(R Z7013 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z506,Z3817,(R (R Z7751 u98 98) u108 108),Z506⟩,⟨Z1228,Z5182,Z1228,Z1228⟩,⟨Z2211,(R Z6760 u68 68),Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z7133 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z699,Z4162,Z699,Z699⟩,⟨(R u91 Z1427 91),(R (R Z5702 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,(R (R Z6849 u68 68) u108 108),Z2379,Z2379⟩,⟨Z3160,(R Z7300 u108 108),Z3160,Z3160⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4548,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1737,Z6053,Z1737,Z1737⟩,⟨Z2558,Z6929,Z2558,Z2558⟩,⟨Z3317,(R Z7464 u104 104),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7476,(R u1 Z9 1)⟩,⟨(R u65 Z872 65),Z4564,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1788,(R (R Z6060 u30 30) u94 94),Z1788,Z1788⟩,⟨Z2565,(R Z6936 u98 98),Z2565,Z2565⟩⟩,⟨⟨(R Z297 u72 72),Z3615,(R Z7664 u104 104),(R Z297 u72 72)⟩,⟨Z1033,Z5073,Z1033,Z1033⟩,⟨(R u37 Z1910 37),(R Z6564 u98 98),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7019 u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z511,Z3824,(R Z7766 u98 98),Z511⟩,⟨(R Z1249 u120 120),(R (R Z5189 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2221 u108 108),(R (R (R Z6768 u30 30) u68 68) u94 94),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2946,Z7140,Z2946,Z2946⟩⟩,⟨⟨Z710,Z4178,Z710,Z710⟩,⟨Z1447,(R (R Z5748 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2388,(R (R (R Z6856 u68 68) u104 104) u108 108),Z2388,Z2388⟩,⟨(R Z3181 u30 30),(R Z7312 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R (R Z7517 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z918,Z4614,Z918,Z918⟩,⟨Z1826,(R (R Z6190 u30 30) u94 94),Z1826,Z1826⟩,⟨Z2616,Z6954,Z2616,Z2616⟩⟩,⟨⟨(R u8 Z356 8),Z3663,(R (R (R Z7695 u30 30) u94 94) u98 98),(R u8 Z356 8)⟩,⟨(R u21 Z1098 21),Z5101,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1970 37),(R Z6713 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2779 u56 56),Z7038,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z580,Z3866,(R Z7804 u104 104),Z580⟩,⟨Z1331,Z5283,Z1331,Z1331⟩,⟨Z2245,(R Z6788 u68 68),Z2245,Z2245⟩,⟨(R u121 Z2978 121),(R Z7178 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z752,Z4272,Z752,Z752⟩,⟨(R u27 Z1566 27),Z5805,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,(R Z6874 u68 68),Z2430,Z2430⟩,⟨Z3220,(R (R Z7351 u30 30) u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R Z7544 u104 104),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4678 u56 56) u120 120),Z936,Z936⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z6372 u104 104),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2650,(R (R Z6983 u30 30) u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z372 8),Z3722,(R (R (R Z7714 u30 30) u94 94) u108 108),(R u8 Z372 8)⟩,⟨(R Z1147 u94 94),(R (R Z5144 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2086,(R Z6730 u68 68),Z2086,Z2086⟩,⟨(R Z2829 u56 56),Z7083,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,⟨(R u91 Z1382 91),(R (R Z5404 u56 56) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),(R (R Z6819 u68 68) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,Z7213,Z3074,Z3074⟩⟩,⟨⟨(R u8 Z779 8),Z4368,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1628 u30 30),(R Z5956 u68 68),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2448,Z6895,Z2448,Z2448⟩,⟨Z3265,(R Z7404 u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3564,(R (R Z7642 u30 30) u94 94),(R u8 Z148 8)⟩,⟨Z1001,Z4732,Z1001,Z1001⟩,⟨(R u101 Z1893 101),(R (R (R Z6503 u30 30) u94 94) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2683,(R Z7002 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z480,Z3780,(R (R Z7732 u30 30) u94 94),Z480⟩,⟨(R Z1198 u85 85),Z5169,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6748 u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7119 u30 30) u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z675,Z4128,Z675,Z675⟩,⟨(R u27 Z1400 27),(R (R Z5583 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2358,(R (R (R Z6837 u30 30) u68 68) u94 94),Z2358,Z2358⟩,⟨(R u121 Z3132 121),(R Z7251 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z813,(R (R Z4500 u56 56) u120 120),Z813,Z813⟩,⟨(R Z1658 u94 94),(R (R Z5998 u68 68) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2516 121),Z6914,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3297,(R (R Z7440 u30 30) u94 94),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,Z7486,(R (R u1 Z18 1) u5 5)⟩,⟨Z888,(R (R Z4576 u56 56) u120 120),Z888,Z888⟩,⟨Z1813,(R Z6076 u108 108),Z1813,Z1813⟩,⟨Z2574,Z6940,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z309 8),Z3632,(R Z7671 u108 108),(R u8 Z309 8)⟩,⟨(R Z1039 u68 68),Z5082,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1914 37),(R Z6616 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 Z2734 101),Z7023,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3835,(R Z7774 u104 104),(R u27 Z528 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5199,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2226,(R Z6773 u68 68),Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R Z7149 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4188,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1489,(R (R Z5764 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2401,(R (R Z6860 u68 68) u104 104),Z2401,Z2401⟩,⟨Z3195,(R Z7335 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R (R Z7521 u30 30) u94 94),Z35⟩,⟨Z923,(R (R Z4636 u56 56) u120 120),Z923,Z923⟩,⟨Z1830,(R (R Z6252 u30 30) u94 94),Z1830,Z1830⟩,⟨Z2626,(R (R Z6971 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z360 8),Z3670,(R (R Z7699 u30 30) u94 94),(R u8 Z360 8)⟩,⟨(R u21 Z1105 21),Z5113,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1974 37),(R Z6717 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2798,(R Z7060 u104 104),Z2798,Z2798⟩⟩,⟨⟨Z590,Z3875,(R Z7811 u104 104),Z590⟩,⟨(R Z1355 u94 94),(R (R Z5307 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2285 37),(R Z6792 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),(R Z7192 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z757,Z4284,Z757,Z757⟩,⟨(R u91 Z1585 91),Z5845,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2434,(R Z6878 u68 68),Z2434,Z2434⟩,⟨Z3245,Z7368,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7552,(R u1 Z90 1)⟩,⟨(R u91 Z964 91),Z4692,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1875 37),(R Z6462 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2657,(R (R Z6987 u30 30) u94 94),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z434 65),Z3743,(R (R Z7718 u30 30) u94 94),(R u65 Z434 65)⟩,⟨(R u21 Z1164 21),(R (R Z5153 u56 56) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2109 121),(R Z6736 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2847,(R Z7087 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z644 u5 5),Z4088,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1387 91),Z5464,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,(R Z6823 u68 68),Z2330,Z2330⟩,⟨Z3093,Z7232,Z3093,Z3093⟩⟩,⟨⟨(R u8 Z788 8),Z4420,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1632 u30 30),(R Z5965 u68 68),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2453,Z6899,Z2453,Z2453⟩,⟨Z3271,(R Z7424 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z161,Z3570,(R Z7648 u98 98),Z161⟩,⟨Z1008,(R (R Z5025 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u101 Z1897 101),(R (R Z6510 u30 30) u94 94),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2693,Z7006,Z2693,Z2693⟩⟩,⟨⟨Z488,Z3787,(R Z7738 u98 98),Z488⟩,⟨(R u8 Z1204 8),Z5175,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z6753 u30 30) u68 68) u94 94),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7123 u30 30) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z682,Z4140,Z682,Z682⟩,⟨(R u27 Z1404 27),Z5670,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2369,(R (R (R Z6841 u68 68) u98 98) u108 108),Z2369,Z2369⟩,⟨(R u121 Z3142 121),Z7263,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z822,Z4516,Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6014 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,(R (R Z6921 u30 30) u94 94),Z2541,Z2541⟩,⟨Z3306,(R (R Z7445 u98 98) u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R Z7504 u104 104),(R u65 Z22 65)⟩,⟨Z904,Z4588,Z904,Z904⟩,⟨Z1818,Z6092,Z1818,Z1818⟩,⟨(R Z2588 u98 98),Z6944,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z345,Z3639,Z7685,Z345⟩,⟨(R u21 Z1047 21),Z5086,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1941 101),(R Z6630 u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,Z7027,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3854,Z7789,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5221,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2230,(R Z6778 u68 68),Z2230,Z2230⟩,⟨(R u57 Z2954 57),(R Z7153 u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5775 u56 56) u120 120),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2407,(R (R Z6865 u68 68) u108 108),Z2407,Z2407⟩,⟨Z3205,Z7341,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R Z7528 u98 98),(R u1 Z39 1)⟩,⟨Z927,Z4652,Z927,Z927⟩,⟨Z1834,(R (R Z6306 u30 30) u94 94),Z1834,Z1834⟩,⟨Z2639,(R Z6975 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z364 8),Z3692,(R (R (R (R Z7705 u30 30) u94 94) u104 104) u108 108),(R u8 Z364 8)⟩,⟨Z1133,Z5129,Z1133,Z1133⟩,⟨(R u101 Z1998 101),(R Z6722 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2802 u120 120),(R (R Z7071 u30 30) u94 94),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3881,(R Z7818 u108 108),(R Z612 u68 68)⟩,⟨(R u27 Z1364 27),Z5354,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2299,(R (R Z6798 u68 68) u104 104),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7199,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z764,(R (R Z4299 u56 56) u120 120),Z764,Z764⟩,⟨(R u91 Z1592 91),Z5850,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2438,Z6886,Z2438,Z2438⟩,⟨Z3252,(R Z7377 u108 108),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R (R Z7634 u30 30) u94 94),(R u1 Z103 1)⟩,⟨(R u91 Z973 91),(R (R Z4710 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z6470,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2667,(R (R Z6991 u30 30) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z450 65),Z3750,(R (R Z7722 u30 30) u94 94),(R u65 Z450 65)⟩,⟨Z1182,Z5158,Z1182,Z1182⟩,⟨Z2124,(R (R Z6740 u68 68) u104 104),Z2124,Z2124⟩,⟨(R Z2853 u120 120),Z7092,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z665,(R (R Z4108 u56 56) u120 120),Z665,Z665⟩,⟨(R u91 Z1391 91),Z5481,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R (R (R (R Z6829 u30 30) u68 68) u94 94) u98 98),Z2342,Z2342⟩,⟨(R Z3101 u108 108),(R (R Z7242 u30 30) u94 94),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z794 8),Z4444,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,(R Z5972 u68 68),Z1649,Z1649⟩,⟨Z2464,(R (R Z6906 u30 30) u94 94),Z2464,Z2464⟩,⟨Z3280,Z7431,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3578,(R Z7653 u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1014,Z5061,Z1014,Z1014⟩,⟨(R u101 Z1902 101),(R (R Z6520 u30 30) u94 94),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2697,(R Z7010 u104 104),Z2697,Z2697⟩⟩,⟨⟨Z499,Z3813,(R (R Z7744 u98 98) u104 104),Z499⟩,⟨(R u8 Z1213 8),(R (R Z5179 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2193,(R (R Z6757 u68 68) u108 108),Z2193,Z2193⟩,⟨(R u121 Z2938 121),(R (R Z7127 u30 30) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4154,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1424 91),(R (R Z5683 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,(R (R Z6845 u68 68) u98 98),Z2376,Z2376⟩,⟨(R u121 Z3150 121),Z7286,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4532,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1734,Z6032,Z1734,Z1734⟩,⟨Z2553,(R Z6925 u108 108),Z2553,Z2553⟩,⟨(R Z3314 u120 120),(R Z7450 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R (R (R Z7512 u30 30) u94 94) u98 98),(R u65 Z26 65)⟩,⟨Z910,Z4600,Z910,Z910⟩,⟨Z1822,(R (R Z6126 u30 30) u94 94),Z1822,Z1822⟩,⟨(R Z2593 u98 98),(R Z6949 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z349 u72 72),Z3645,(R (R (R Z7691 u30 30) u94 94) u98 98),(R Z349 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5096,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6676,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2775 u56 56),Z7031,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z565,Z3861,(R (R Z7800 u104 104) u108 108),Z565⟩,⟨Z1321,(R (R Z5273 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2240,(R (R Z6783 u68 68) u98 98),Z2240,Z2240⟩,⟨(R u121 Z2974 121),Z7162,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z737,Z4244,Z737,Z737⟩,⟨(R u27 Z1559 27),(R (R Z5784 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,(R Z6870 u68 68),Z2418,Z2418⟩,⟨(R Z3209 u94 94),(R (R Z7347 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3447,(R (R Z7539 u104 104) u108 108),(R u1 Z43 1)⟩,⟨Z932,Z4664,Z932,Z932⟩,⟨Z1838,(R Z6320 u104 104),Z1838,Z1838⟩,⟨Z2645,Z6979,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z368 8),Z3713,(R (R (R Z7709 u30 30) u94 94) u104 104),(R u8 Z368 8)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5135,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u8 Z2029 8),(R Z6726 u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2806,Z7077,Z2806,Z2806⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4052,(R Z7829 u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1378 91),(R (R Z5378 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z6802 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7205 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z771,Z4320,Z771,Z771⟩,⟨Z1603,(R (R Z5869 u56 56) u120 120),Z1603,Z1603⟩,⟨Z2443,(R Z6891 u98 98),Z2443,Z2443⟩,⟨Z3260,Z7395,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R (R Z7638 u30 30) u94 94),(R u65 Z129 65)⟩,⟨(R u91 Z982 91),(R (R Z4719 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2676,(R Z6995 u98 98),Z2676,Z2676⟩⟩,⟨⟨Z471,Z3760,(R (R Z7726 u30 30) u94 94),Z471⟩,⟨Z1194,Z5163,Z1194,Z1194⟩,⟨Z2135,(R Z6744 u68 68),Z2135,Z2135⟩,⟨(R Z2857 u120 120),Z7112,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z670,Z4122,Z670,Z670⟩,⟨(R u27 Z1396 27),(R (R Z5495 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2351,(R (R (R Z6833 u30 30) u68 68) u94 94),Z2351,Z2351⟩,⟨(R u57 Z3106 57),(R (R Z7246 u30 30) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z806,Z4468,Z806,Z806⟩,⟨(R Z1653 u94 94),(R (R (R Z5986 u30 30) u68 68) u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6910 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3291,(R (R (R Z7436 u30 30) u94 94) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z292,Z3593,Z7659,Z292⟩,⟨Z1022,(R (R Z5069 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u37 Z1906 37),(R (R Z6542 u98 98) u108 108),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2703 37),(R Z7014 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z507,Z3818,(R Z7760 u98 98),Z507⟩,⟨Z1229,(R (R Z5183 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2214,(R Z6761 u68 68),Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R Z7134 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,Z4164,Z701,Z701⟩,⟨(R u91 Z1428 91),Z5705,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,(R Z6850 u68 68),Z2380,Z2380⟩,⟨Z3166,Z7303,Z3166,Z3166⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4552,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨Z2560,Z6930,Z2560,Z2560⟩,⟨Z3319,(R Z7466 u104 104),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z7477,(R u1 Z15 1)⟩,⟨(R Z878 u85 85),Z4568,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨Z2567,Z6937,Z2567,Z2567⟩⟩,⟨⟨Z298,Z3616,(R Z7665 u104 104),Z298⟩,⟨(R Z1036 u68 68),Z5074,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1911 37),(R Z6570 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7020 u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z512,Z3825,(R (R Z7769 u104 104) u108 108),Z512⟩,⟨(R (R Z1250 u72 72) u120 120),Z5190,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2222,(R Z6770 u68 68),Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R (R Z7145 u104 104) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z712,Z4180,Z712,Z712⟩,⟨(R u21 Z1461 21),(R (R Z5749 u56 56) u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2389,(R (R Z6857 u68 68) u104 104),Z2389,Z2389⟩,⟨Z3186,Z7314,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R (R Z7518 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z920,Z4616,Z920,Z920⟩,⟨Z1827,(R Z6206 u108 108),Z1827,Z1827⟩,⟨Z2618,Z6955,Z2618,Z2618⟩⟩,⟨⟨(R u8 Z357 8),Z3665,(R (R (R Z7696 u30 30) u94 94) u98 98),(R u8 Z357 8)⟩,⟨(R u21 Z1099 21),Z5109,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),(R Z6714 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2784,(R (R Z7042 u30 30) u94 94),Z2784,Z2784⟩⟩,⟨⟨Z587,Z3868,(R Z7807 u104 104),Z587⟩,⟨Z1347,Z5292,Z1347,Z1347⟩,⟨Z2276,(R Z6789 u68 68),Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7186,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,Z4276,Z753,Z753⟩,⟨(R u27 Z1571 27),(R (R Z5812 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2431,(R Z6875 u68 68),Z2431,Z2431⟩,⟨Z3233,(R (R Z7352 u30 30) u94 94),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z7545 u104 104),(R u65 Z69 65)⟩,⟨(R u27 Z941 27),(R (R Z4680 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6450 u30 30) u94 94),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2651,(R (R (R Z6984 u30 30) u94 94) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z373 8),Z3726,(R (R (R Z7715 u30 30) u94 94) u108 108),(R u8 Z373 8)⟩,⟨Z1148,Z5149,Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R Z6731 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2830 u56 56),(R (R Z7084 u30 30) u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z637,Z4080,Z637,Z637⟩,⟨(R u91 Z1383 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R Z6820 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3075,(R (R Z7227 u30 30) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z783,Z4380,Z783,Z783⟩,⟨(R Z1629 u30 30),(R Z5957 u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2449,Z6896,Z2449,Z2449⟩,⟨Z3267,Z7408,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3566,(R Z7643 u98 98),(R u8 Z158 8)⟩,⟨Z1002,Z5012,Z1002,Z1002⟩,⟨(R u101 Z1894 101),(R (R (R Z6504 u30 30) u94 94) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2687,Z7003,Z2687,Z2687⟩⟩,⟨⟨Z481,Z3783,(R (R Z7733 u98 98) u104 104),Z481⟩,⟨Z1199,Z5171,Z1199,Z1199⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6749 u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R (R (R Z7120 u30 30) u94 94) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z676,Z4132,Z676,Z676⟩,⟨(R u27 Z1401 27),Z5616,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,(R (R (R Z6838 u30 30) u68 68) u94 94),Z2365,Z2365⟩,⟨(R u121 Z3136 121),(R Z7252 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z815,Z4504,Z815,Z815⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6006 u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2525 121),Z6916,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3300,(R (R Z7441 u30 30) u94 94),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R (R Z7501 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z894,Z4578,Z894,Z894⟩,⟨Z1814,Z6084,Z1814,Z1814⟩,⟨Z2578,Z6941,Z2578,Z2578⟩⟩,⟨⟨(R u8 Z310 8),Z3633,Z7673,(R u8 Z310 8)⟩,⟨(R Z1040 u68 68),Z5083,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1915 37),(R Z6618 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 Z2738 101),Z7024,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3839,(R Z7780 u108 108),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5201,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2227,(R Z6774 u68 68),Z2227,Z2227⟩,⟨(R u57 Z2951 57),(R Z7150 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4192,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5770 u56 56) u120 120),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2403,(R (R Z6861 u68 68) u104 104),Z2403,Z2403⟩,⟨Z3196,(R Z7336 u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R Z7522 u98 98),(R u1 Z36 1)⟩,⟨Z924,Z4638,Z924,Z924⟩,⟨Z1831,Z6280,Z1831,Z1831⟩,⟨Z2627,(R Z6972 u98 98),Z2627,Z2627⟩⟩,⟨⟨(R u8 Z361 8),Z3689,(R (R Z7700 u30 30) u94 94),(R u8 Z361 8)⟩,⟨Z1107,Z5117,Z1107,Z1107⟩,⟨(R u101 Z1995 101),(R Z6719 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2799,(R Z7061 u108 108),Z2799,Z2799⟩⟩,⟨⟨Z591,Z3876,(R Z7812 u104 104),Z591⟩,⟨(R Z1356 u94 94),(R (R Z5308 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u37 Z2287 37),(R Z6794 u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7195 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z758,Z4286,Z758,Z758⟩,⟨(R u91 Z1586 91),(R (R Z5847 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2435,(R Z6880 u68 68),Z2435,Z2435⟩,⟨Z3246,(R (R Z7370 u104 104) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,Z7555,(R u1 Z91 1)⟩,⟨(R u91 Z967 91),(R (R Z4694 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1876 37),(R Z6464 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2661,(R (R Z6988 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z437 65),Z3745,(R (R Z7719 u30 30) u94 94),(R u65 Z437 65)⟩,⟨Z1173,Z5154,Z1173,Z1173⟩,⟨Z2112,(R (R (R Z6737 u30 30) u68 68) u94 94),Z2112,Z2112⟩,⟨Z2849,(R Z7088 u108 108),Z2849,Z2849⟩⟩,⟨⟨Z645,Z4092,Z645,Z645⟩,⟨(R u91 Z1388 91),Z5467,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,(R Z6824 u68 68),Z2332,Z2332⟩,⟨Z3096,(R (R (R Z7238 u30 30) u94 94) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z789,Z4424,Z789,Z789⟩,⟨Z1640,(R Z5967 u68 68),Z1640,Z1640⟩,⟨Z2455,Z6900,Z2455,Z2455⟩,⟨Z3274,(R Z7426 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z165,Z3572,(R Z7649 u98 98),Z165⟩,⟨Z1011,(R (R Z5053 u56 56) u120 120),Z1011,Z1011⟩,⟨(R u101 Z1898 101),(R (R Z6512 u30 30) u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2694 u120 120),Z7007,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z491,Z3799,(R Z7739 u98 98),Z491⟩,⟨Z1206,Z5176,Z1206,Z1206⟩,⟨Z2170,(R (R Z6754 u68 68) u98 98),Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R (R Z7124 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z684,Z4144,Z684,Z684⟩,⟨(R u91 Z1421 91),Z5673,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,(R (R Z6842 u68 68) u98 98),Z2371,Z2371⟩,⟨(R u121 Z3143 121),(R (R Z7265 u104 104) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4520,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6016 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2544,(R Z6922 u98 98),Z2544,Z2544⟩,⟨Z3309,(R Z7447 u98 98),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z7505 u108 108),(R u65 Z23 65)⟩,⟨Z906,Z4592,Z906,Z906⟩,⟨Z1819,Z6100,Z1819,Z1819⟩,⟨(R Z2590 u98 98),Z6945,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z346,Z3641,(R (R (R Z7688 u30 30) u94 94) u98 98),Z346⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5088,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6636 u108 108),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2758,Z7028,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z555 91),Z3858,(R (R Z7797 u104 104) u108 108),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5254 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2235,(R Z6779 u68 68),Z2235,Z2235⟩,⟨(R u57 Z2955 57),(R Z7154 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z726,Z4220,Z726,Z726⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,⟨Z2409,(R (R Z6866 u68 68) u108 108),Z2409,Z2409⟩,⟨(R Z3206 u94 94),(R (R (R Z7343 u30 30) u94 94) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3441,(R Z7529 u98 98),(R u1 Z40 1)⟩,⟨Z929,(R (R Z4658 u56 56) u120 120),Z929,Z929⟩,⟨Z1835,(R (R Z6307 u30 30) u94 94),Z1835,Z1835⟩,⟨Z2641,Z6976,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z365 8),Z3694,(R (R (R Z7706 u30 30) u94 94) u104 104),(R u8 Z365 8)⟩,⟨Z1134,Z5131,Z1134,Z1134⟩,⟨(R u101 Z1999 101),(R (R Z6723 u68 68) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2803 u120 120),(R Z7072 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3882,(R Z7822 u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u27 Z1365 27),(R (R Z5359 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),(R (R Z6799 u68 68) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7200,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z765,(R (R Z4300 u56 56) u120 120),Z765,Z765⟩,⟨(R u91 Z1596 91),(R (R Z5853 u56 56) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2439,Z6887,Z2439,Z2439⟩,⟨Z3257,(R Z7378 u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,(R (R (R Z7635 u30 30) u94 94) u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),(R (R Z4712 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),Z6472,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2670 u56 56),(R Z6992 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z455,Z3752,(R (R Z7723 u30 30) u94 94),Z455⟩,⟨Z1183,Z5159,Z1183,Z1183⟩,⟨Z2128,(R (R Z6741 u68 68) u108 108),Z2128,Z2128⟩,⟨(R Z2854 u120 120),(R (R Z7107 u30 30) u94 94),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z666,Z4112,Z666,Z666⟩,⟨(R u91 Z1393 91),Z5487,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R (R (R Z6830 u30 30) u68 68) u94 94),Z2345,Z2345⟩,⟨(R Z3102 u108 108),(R (R Z7243 u30 30) u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4456 u56 56) u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1650,(R Z5974 u68 68),Z1650,Z1650⟩,⟨Z2465,(R Z6907 u98 98),Z2465,Z2465⟩,⟨Z3283,Z7432,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z247,Z3579,Z7654,Z247⟩,⟨Z1015,Z5065,Z1015,Z1015⟩,⟨(R u101 Z1903 101),(R (R Z6522 u30 30) u94 94),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2698 u120 120),(R Z7011 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z501,Z3814,(R (R Z7745 u98 98) u104 104),Z501⟩,⟨(R u8 Z1215 8),Z5180,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2194,(R Z6758 u68 68),Z2194,Z2194⟩,⟨(R u121 Z2939 121),(R Z7128 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z697 u30 30),Z4156,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u91 Z1425 91),(R (R Z5689 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2377,(R (R Z6846 u68 68) u98 98),Z2377,Z2377⟩,⟨Z3155,(R (R Z7296 u30 30) u94 94),Z3155,Z3155⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4540 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1735,Z6034,Z1735,Z1735⟩,⟨Z2554,Z6927,Z2554,Z2554⟩,⟨(R Z3315 u120 120),(R Z7451 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R (R (R Z7514 u30 30) u94 94) u104 104),(R u65 Z27 65)⟩,⟨Z911,(R (R Z4608 u56 56) u120 120),Z911,Z911⟩,⟨Z1823,(R (R Z6128 u30 30) u94 94),Z1823,Z1823⟩,⟨Z2594,Z6950,Z2594,Z2594⟩⟩,⟨⟨(R Z350 u72 72),Z3647,(R (R (R Z7692 u30 30) u94 94) u98 98),(R Z350 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5098 u56 56) u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z6692,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2776 u56 56),Z7034,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z574,Z3862,(R (R Z7801 u104 104) u108 108),Z574⟩,⟨(R Z1328 u30 30),Z5275,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2241,(R (R Z6785 u68 68) u104 104),Z2241,Z2241⟩,⟨(R u121 Z2975 121),Z7167,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z739,Z4248,Z739,Z739⟩,⟨(R u27 Z1560 27),(R (R Z5785 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2420,(R Z6871 u68 68),Z2420,Z2420⟩,⟨(R Z3210 u94 94),(R (R Z7348 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3449,(R Z7540 u104 104),(R u1 Z44 1)⟩,⟨Z933,Z4666,Z933,Z933⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6358 u30 30) u94 94),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2646,Z6980,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z369 8),Z3715,(R (R (R Z7710 u30 30) u94 94) u104 104),(R u8 Z369 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5136,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2032 u56 56),(R Z6727 u68 68),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2817,Z7078,Z2817,Z2817⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4056,Z7835,(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1379 91),Z5381,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R Z6804 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,(R Z7207 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4336,Z773,Z773⟩,⟨Z1606,(R (R Z5870 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2444,Z6892,Z2444,Z2444⟩,⟨Z3262,Z7399,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R (R Z7639 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z985,(R (R Z4720 u56 56) u120 120),Z985,Z985⟩,⟨(R u101 Z1890 101),(R (R Z6498 u30 30) u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,(R Z6997 u98 98),Z2677,Z2677⟩⟩,⟨⟨Z472,Z3762,(R (R Z7727 u30 30) u94 94),Z472⟩,⟨(R Z1195 u85 85),Z5164,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2137,(R Z6745 u68 68),Z2137,Z2137⟩,⟨Z2858,Z7114,Z2858,Z2858⟩⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,⟨(R u27 Z1397 27),(R (R Z5499 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2353,(R (R (R Z6834 u30 30) u68 68) u94 94),Z2353,Z2353⟩,⟨(R u57 Z3112 57),(R (R Z7247 u30 30) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z807,Z4472,Z807,Z807⟩,⟨(R Z1654 u94 94),(R (R (R Z5988 u30 30) u68 68) u94 94),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2485 u104 104),Z6911,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3293,(R (R (R Z7437 u30 30) u94 94) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3596,(R (R Z7660 u104 104) u108 108),(R Z294 u72 72)⟩,⟨Z1026,Z5070,Z1026,Z1026⟩,⟨(R u37 Z1907 37),(R (R Z6544 u98 98) u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7016 u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z508,Z3820,(R Z7761 u98 98),Z508⟩,⟨Z1232,Z5184,Z1232,Z1232⟩,⟨(R Z2217 u108 108),(R Z6762 u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7135 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z702,Z4172,Z702,Z702⟩,⟨(R u91 Z1429 91),(R (R Z5713 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2381,(R Z6851 u68 68),Z2381,Z2381⟩,⟨Z3172,Z7308,Z3172,Z3172⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4554,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1773,Z6055,Z1773,Z1773⟩,⟨Z2561,Z6932,Z2561,Z2561⟩,⟨Z3321,(R Z7468 u108 108),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3337,Z7481,(R u1 Z16 1)⟩,⟨Z883,Z4572,Z883,Z883⟩,⟨Z1801,(R Z6070 u104 104),Z1801,Z1801⟩,⟨Z2568,(R Z6938 u104 104),Z2568,Z2568⟩⟩,⟨⟨Z300,Z3619,(R Z7667 u108 108),Z300⟩,⟨Z1037,Z5079,Z1037,Z1037⟩,⟨(R u37 Z1912 37),(R Z6572 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2729 101),(R Z7021 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R Z7771 u104 104),(R u27 Z518 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5191,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2224,(R (R Z6771 u68 68) u104 104),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7146 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z715,Z4182,Z715,Z715⟩,⟨(R u21 Z1467 21),Z5754,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2392,(R (R Z6858 u68 68) u104 104),Z2392,Z2392⟩,⟨Z3187,Z7318,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,(R (R Z7519 u30 30) u94 94),(R u65 Z33 65)⟩,⟨Z921,Z4620,Z921,Z921⟩,⟨Z1828,Z6210,Z1828,Z1828⟩,⟨Z2621,Z6956,Z2621,Z2621⟩⟩,⟨⟨(R u8 Z358 8),Z3666,(R (R (R Z7697 u30 30) u94 94) u104 104),(R u8 Z358 8)⟩,⟨(R u21 Z1101 21),(R (R Z5111 u56 56) u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1972 37),(R Z6715 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2796,Z7051,Z2796,Z2796⟩⟩,⟨⟨Z588,Z3873,(R Z7808 u104 104),Z588⟩,⟨Z1353,(R (R Z5294 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u37 Z2278 37),(R Z6790 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z7188,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z754,Z4278,Z754,Z754⟩,⟨(R u91 Z1580 91),Z5821,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2432,(R Z6876 u68 68),Z2432,Z2432⟩,⟨Z3234,(R Z7356 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7546 u108 108),Z88⟩,⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z6454 u98 98),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2655,(R (R (R Z6985 u30 30) u94 94) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z406,Z3739,(R (R (R Z7716 u30 30) u94 94) u108 108),Z406⟩,⟨(R u21 Z1151 21),Z5150,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2102 121),(R Z6733 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2831 u56 56),(R Z7085 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z640 u5 5),Z4082,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1384 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R (R Z6821 u68 68) u104 104),Z2325,Z2325⟩,⟨Z3076,(R Z7230 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R u8 Z785 8),Z4392,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1630 u30 30),(R Z5959 u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2450,Z6897,Z2450,Z2450⟩,⟨Z3268,Z7409,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3568,(R (R Z7644 u98 98) u104 104),(R u8 Z159 8)⟩,⟨Z1003,Z5014,Z1003,Z1003⟩,⟨(R u101 Z1895 101),(R (R (R Z6506 u30 30) u94 94) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2688,Z7004,Z2688,Z2688⟩⟩,⟨⟨Z483,Z3784,(R (R Z7734 u98 98) u108 108),Z483⟩,⟨Z1201,Z5172,Z1201,Z1201⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6750 u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z7121 u30 30) u94 94) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z678,Z4134,Z678,Z678⟩,⟨(R u27 Z1402 27),Z5667,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2367,(R (R Z6839 u68 68) u98 98),Z2367,Z2367⟩,⟨(R u121 Z3137 121),(R Z7257 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z816,Z4508,Z816,Z816⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6010 u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2529 121),Z6918,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,(R (R Z7442 u30 30) u94 94),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R Z7502 u98 98),(R u65 Z20 65)⟩,⟨Z898,Z4580,Z898,Z898⟩,⟨Z1815,Z6086,Z1815,Z1815⟩,⟨Z2580,Z6942,Z2580,Z2580⟩⟩,⟨⟨Z319,Z3635,Z7676,Z319⟩,⟨(R Z1041 u68 68),(R (R Z5084 u56 56) u120 120),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1939 101),(R Z6621 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),Z7025,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3840,Z7783,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5214,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2228,(R Z6776 u68 68),Z2228,Z2228⟩,⟨(R u57 Z2952 57),(R Z7151 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4200,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5771,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2404,(R (R Z6863 u68 68) u108 108),Z2404,Z2404⟩,⟨Z3198,Z7337,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R Z7525 u98 98),(R u1 Z37 1)⟩,⟨Z925,Z4640,Z925,Z925⟩,⟨Z1832,Z6304,Z1832,Z1832⟩,⟨Z2630,Z6973,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z362 8),Z3690,(R (R Z7701 u30 30) u94 94),(R u8 Z362 8)⟩,⟨Z1108,(R (R Z5123 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u101 Z1996 101),(R (R (R Z6720 u30 30) u68 68) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2800 u120 120),Z7068,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z592,Z3879,(R Z7813 u104 104),Z592⟩,⟨(R Z1358 u94 94),(R (R Z5309 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2290 37),(R (R (R Z6795 u30 30) u68 68) u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7196,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨(R u91 Z1590 91),(R (R Z5848 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2436,(R Z6881 u68 68),Z2436,Z2436⟩,⟨Z3247,(R Z7371 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7559,(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R (R Z4696 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1878 37),(R Z6466 u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2662,(R (R Z6989 u30 30) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3746,(R (R Z7720 u30 30) u94 94),(R u65 Z441 65)⟩,⟨Z1180,Z5155,Z1180,Z1180⟩,⟨Z2117,(R (R Z6738 u68 68) u98 98),Z2117,Z2117⟩,⟨Z2850,Z7089,Z2850,Z2850⟩⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,⟨(R u91 Z1389 91),(R (R Z5469 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,(R Z6826 u68 68),Z2339,Z2339⟩,⟨(R Z3099 u108 108),(R (R (R Z7240 u30 30) u94 94) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z791 8),Z4432,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1641,(R Z5969 u68 68),Z1641,Z1641⟩,⟨Z2458,Z6902,Z2458,Z2458⟩,⟨Z3276,(R Z7427 u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3574,(R Z7650 u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1012,Z5057,Z1012,Z1012⟩,⟨(R u101 Z1899 101),(R (R Z6514 u30 30) u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2695 u120 120),Z7008,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z497,Z3810,(R (R (R Z7741 u98 98) u104 104) u108 108),Z497⟩,⟨(R u8 Z1207 8),Z5177,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2171,(R Z6755 u68 68),Z2171,Z2171⟩,⟨(R u121 Z2935 121),(R (R Z7125 u30 30) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z686,Z4151,Z686,Z686⟩,⟨(R u91 Z1422 91),(R (R Z5676 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,(R (R Z6843 u68 68) u98 98),Z2374,Z2374⟩,⟨(R u121 Z3144 121),(R Z7266 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4524,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1726,(R Z6021 u68 68),Z1726,Z1726⟩,⟨Z2547,Z6923,Z2547,Z2547⟩,⟨(R Z3311 u120 120),(R Z7448 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z7506,(R u65 Z24 65)⟩,⟨Z907,Z4594,Z907,Z907⟩,⟨Z1820,Z6122,Z1820,Z1820⟩,⟨(R Z2591 u98 98),Z6947,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z347 u72 72),Z3642,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R Z347 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5090,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1958,(R Z6640 u108 108),Z1958,Z1958⟩,⟨Z2771,Z7029,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z3859,(R (R Z7798 u104 104) u108 108),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5256,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2236,(R Z6781 u68 68),Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R Z7157 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z728,Z4228,Z728,Z728⟩,⟨(R u27 Z1554 27),(R (R Z5779 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2414,(R (R Z6867 u68 68) u108 108),Z2414,Z2414⟩,⟨(R Z3207 u94 94),(R (R (R Z7345 u30 30) u94 94) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3445,(R Z7531 u104 104),(R u1 Z41 1)⟩,⟨Z930,(R (R Z4660 u56 56) u120 120),Z930,Z930⟩,⟨Z1836,(R (R Z6308 u30 30) u94 94),Z1836,Z1836⟩,⟨Z2642,Z6977,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z366 8),Z3704,(R (R (R Z7707 u30 30) u94 94) u104 104),(R u8 Z366 8)⟩,⟨Z1137,Z5132,Z1137,Z1137⟩,⟨(R u101 Z2000 101),(R (R Z6724 u68 68) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2804,(R Z7075 u108 108),Z2804,Z2804⟩⟩,⟨⟨(R Z614 u108 108),Z3883,(R Z7826 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1371 27),Z5361,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2307 101),(R Z6800 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7203,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z768,Z4302,Z768,Z768⟩,⟨(R u91 Z1597 91),(R (R Z5857 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2440,Z6889,Z2440,Z2440⟩,⟨Z3258,Z7384,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R (R (R Z7636 u30 30) u94 94) u108 108),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),(R (R Z4716 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z6480,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2673 u56 56),(R (R Z6993 u98 98) u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z459,Z3754,(R (R Z7724 u30 30) u94 94),Z459⟩,⟨Z1184,(R (R Z5161 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2130,(R Z6742 u68 68),Z2130,Z2130⟩,⟨(R Z2855 u120 120),Z7109,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,⟨Z1394,(R (R Z5490 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2348,(R (R (R (R Z6831 u30 30) u68 68) u94 94) u104 104),Z2348,Z2348⟩,⟨(R Z3103 u108 108),(R (R Z7244 u30 30) u94 94),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u8 Z797 8),Z4460,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1651,(R Z5976 u68 68),Z1651,Z1651⟩,⟨Z2471,Z6908,Z2471,Z2471⟩,⟨(R Z3285 u56 56),(R (R (R Z7434 u30 30) u94 94) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3589,Z7656,(R u8 Z261 8)⟩,⟨Z1016,Z5066,Z1016,Z1016⟩,⟨(R u101 Z1904 101),(R Z6536 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2699 u120 120),(R Z7012 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z504,Z3816,(R (R Z7750 u98 98) u108 108),Z504⟩,⟨(R u8 Z1218 8),Z5181,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2207,(R Z6759 u68 68),Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z698,Z4160,Z698,Z698⟩,⟨(R u91 Z1426 91),Z5691,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2378,(R (R Z6848 u68 68) u104 104),Z2378,Z2378⟩,⟨Z3158,(R Z7297 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4544,Z830,Z830⟩,⟨Z1736,Z6044,Z1736,Z1736⟩,⟨Z2557,Z6928,Z2557,Z2557⟩,⟨(R Z3316 u120 120),(R Z7463 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3380,(R (R (R Z7515 u30 30) u94 94) u108 108),(R u65 Z29 65)⟩,⟨Z913,Z4610,Z913,Z913⟩,⟨Z1824,(R Z6140 u104 104),Z1824,Z1824⟩,⟨Z2600,(R Z6951 u104 104),Z2600,Z2600⟩⟩,⟨⟨Z352,Z3649,(R (R (R Z7693 u30 30) u94 94) u98 98),Z352⟩,⟨Z1095,Z5099,Z1095,Z1095⟩,⟨(R u37 Z1962 37),Z6696,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2777 u56 56),Z7035,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z576,Z3863,(R (R Z7802 u104 104) u108 108),Z576⟩,⟨(R Z1329 u30 30),Z5278,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2242,(R (R Z6786 u68 68) u108 108),Z2242,Z2242⟩,⟨(R u121 Z2976 121),Z7176,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z748,Z4252,Z748,Z748⟩,⟨(R u27 Z1564 27),Z5796,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2421,(R Z6872 u68 68),Z2421,Z2421⟩,⟨Z3211,(R (R Z7349 u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R Z7541 u104 104),(R u1 Z45 1)⟩,⟨Z934,Z4668,Z934,Z934⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z6362 u98 98),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2647,Z6981,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z370 8),Z3716,(R (R (R Z7711 u30 30) u94 94) u104 104),(R u8 Z370 8)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5137,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u57 Z2067 57),(R Z6728 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,Z7079,Z2824,Z2824⟩⟩,⟨⟨Z618,Z4060,Z7836,Z618⟩,⟨(R u91 Z1380 91),Z5383,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R Z6805 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3069,(R Z7208 u108 108),Z3069,Z3069⟩⟩,⟨⟨Z776,Z4344,Z776,Z776⟩,⟨Z1626,(R (R Z5871 u56 56) u120 120),Z1626,Z1626⟩,⟨Z2446,(R Z6893 u104 104),Z2446,Z2446⟩,⟨Z3263,(R (R Z7400 u30 30) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3539,(R (R Z7640 u30 30) u94 94),(R Z139 u68 68)⟩,⟨Z989,Z4724,Z989,Z989⟩,⟨(R u101 Z1891 101),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2681,(R Z6998 u98 98),Z2681,Z2681⟩⟩,⟨⟨Z475,Z3763,(R (R Z7730 u30 30) u94 94),Z475⟩,⟨(R Z1196 u85 85),Z5165,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2138,(R Z6746 u68 68),Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z7115,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z672,Z4126,Z672,Z672⟩,⟨(R u27 Z1398 27),(R (R Z5503 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2354,(R (R (R Z6835 u30 30) u68 68) u94 94),Z2354,Z2354⟩,⟨(R u57 Z3117 57),(R (R Z7249 u98 98) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z809,Z4480,Z809,Z809⟩,⟨(R Z1655 u94 94),(R (R Z5990 u68 68) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6912,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3294,(R (R Z7438 u30 30) u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3613,(R Z7661 u104 104),(R Z295 u72 72)⟩,⟨Z1028,Z5071,Z1028,Z1028⟩,⟨(R u37 Z1908 37),(R Z6556 u98 98),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2712 37),(R Z7017 u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z509,Z3822,(R Z7762 u98 98),Z509⟩,⟨Z1238,(R (R Z5187 u56 56) u120 120),Z1238,Z1238⟩,⟨(R Z2219 u108 108),(R Z6765 u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7137 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z706,(R (R Z4174 u56 56) u120 120),Z706,Z706⟩,⟨(R u91 Z1430 91),(R (R Z5734 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R Z6852 u68 68),Z2382,Z2382⟩,⟨Z3175,(R (R Z7309 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z859 65),Z4556,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1786,Z6056,Z1786,Z1786⟩,⟨Z2563,Z6934,Z2563,Z2563⟩,⟨Z3323,(R Z7469 u108 108),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30455 ok30455)
