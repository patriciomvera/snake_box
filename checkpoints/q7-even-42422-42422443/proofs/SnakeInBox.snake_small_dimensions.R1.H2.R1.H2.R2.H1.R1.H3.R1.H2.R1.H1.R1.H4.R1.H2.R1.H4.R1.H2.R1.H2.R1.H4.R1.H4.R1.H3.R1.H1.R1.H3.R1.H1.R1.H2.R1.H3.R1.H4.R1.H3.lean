import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s13047 : Store4 := (node (node (node (node (node (lf 155653) (lf 1728707) (lf 3227973) (lf 90165859713060)) (node (lf 10182981059645553156100) (lf 16040714383) (lf 9298167921729048674362) (lf 1062971565098647632)) (node (lf 105014166282383) (lf 70925010214945) (lf 990868890010025996) (lf 105014166282383)) (node (lf 1450033) (lf 1728691) (lf 999880487445495828) (lf 1450033))) (node (node (lf 1409392645) (lf 860229) (lf 3178861) (lf 96762929479728)) (node (lf 10404224882845128286226) (lf 1761367) (lf 98416626008090) (lf 10404224882845128286226)) (node (lf 1017911383462019235) (lf 1099008067021611172) (lf 1152998479011381260) (lf 1017911383462019235)) (node (lf 1515671) (lf 8389501021) (lf 792718202181648410) (lf 1515671))) (node (node (lf 112711552966797) (lf 1794255) (lf 774704908015599644) (lf 127550328799300)) (node (lf 15944730714125) (lf 105181121517887267174711324) (lf 129754385449028) (lf 15944730714125)) (node (lf 1342104577880981538) (lf 15906726117) (lf 792711605648752654) (lf 1342104577880981538)) (node (lf 4362559541) (lf 3318163) (lf 1153006175592775706) (lf 4362559541))) (node (node (lf 270349) (lf 15906480269) (lf 6862999537914772619308) (lf 1062958370958999622)) (node (lf 86322065875085) (lf 9371954918370892693662) (lf 7305550241306580729868) (lf 86322065875085)) (node (lf 3288702989) (lf 17248936113) (lf 1044913185855504398) (lf 3288702989)) (node (lf 8389042205) (lf 3178789) (lf 1062937480238071840) (lf 8389042205)))) (node (node (node (lf 1161964990027153412) (lf 963883583311200390) (lf 3195211) (lf 1062939679261327396)) (node (lf 7822122132367603810436) (lf 14698602707) (lf 98415686582284) (lf 1071984262045827152)) (node (lf 122606218076303) (lf 141302345474209) (lf 891789697402585100) (lf 122606218076303)) (node (lf 11879702697) (lf 16443416757) (lf 81369766690836) (lf 11879702697))) (node (node (lf 4630814725) (lf 647245) (lf 3309933) (lf 1062946276331094064)) (node (lf 10404369013426501148690) (lf 6376104027) (lf 98417297195044) (lf 10404369013426501148690)) (node (lf 88255274414894044026257412) (lf 9076870068535266394278) (lf 666610815545278478) (lf 88255274414894044026257412)) (node (lf 1368215) (lf 1153060609606975724) (lf 990876586591420442) (lf 1368215))) (node (node (lf 918828892453707914) (lf 5436448837) (lf 864785696656195628) (lf 120952453791812)) (node (lf 51129237069837) (lf 139103322218653) (lf 135804450734160) (lf 51129237069837)) (node (lf 1417261) (lf 9298226494919463764140) (lf 8707655914397899292686) (lf 1417261)) (node (lf 3959857197) (lf 3293453) (lf 792721500716531744) (lf 3959857197))) (node (node (lf 401441) (lf 7449747535) (lf 7084387488397454164012) (lf 120952453791824)) (node (lf 121506840682637) (lf 53332690051153) (lf 693631313797922828) (lf 121506840682637)) (node (lf 130304007577741) (lf 17248886961) (lf 693635711039127572) (lf 130304007577741)) (node (lf 12819325087) (lf 3162411) (lf 9445732852826087604256) (lf 12819325087)))) (node (node (node (lf 1597573) (lf 581701) (lf 3178845) (lf 96762392510512)) (node (lf 14429642899) (lf 51133264076821) (lf 806234502782550030) (lf 9445732885811436437596)) (node (lf 6510092321) (lf 59930430971973) (lf 8781541968785162420236) (lf 6510092321)) (node (lf 1482931) (lf 16980598971) (lf 1062930883168305172) (lf 1482931))) (node (node (lf 10134610055) (lf 876623) (lf 3309935) (lf 990900775847247940)) (node (lf 8043492070650799079562) (lf 14832853147) (lf 98418102403120) (lf 8043492070650799079562)) (node (lf 8412526040113556504708) (lf 909419) (lf 693632413309550606) (lf 8412526040113556504708)) (node (lf 12416622745) (lf 70927023726687) (lf 1071941381092048922) (lf 12416622745))) (node (node (lf 783713206178758790) (lf 6241755205) (lf 6346391615862070296604) (lf 1062970465587003460)) (node (lf 6241394717) (lf 9298154428528259072156) (lf 130853897093200) (lf 6241394717)) (node (lf 7315267629) (lf 16040911023) (lf 999877188910612494) (lf 7315267629)) (node (lf 8389091373) (lf 3293461) (lf 999887084515262496) (lf 8389091373))) (node (node (lf 1812111379) (lf 5302181903) (lf 7084387492795500675124) (lf 130849266401360)) (node (lf 1302559) (lf 70925010329681) (lf 738667310071709708) (lf 1302559)) (node (lf 3288719375) (lf 2007267) (lf 738671707312914452) (lf 3288719375)) (node (lf 8657575985) (lf 3309867) (lf 90165322743844) (lf 8657575985)))) (node (node (node (lf 1089541) (lf 860231) (lf 3342685) (lf 1062946276330995760)) (node (lf 828750302635278484) (lf 134155184283858) (lf 135799216144398) (lf 828750302635278484)) (node (lf 1008911880453079196) (lf 1099008067021611234) (lf 999876089399083020) (lf 1008911880453079196)) (node (lf 3557072917) (lf 2072701) (lf 720660608143589402) (lf 3557072917))) (node (node (lf 1171595) (lf 12175328519692063703106) (lf 3219847) (lf 1071965570347876420)) (node (lf 1286173) (lf 105181121531399715726983244) (lf 12013142084) (lf 1286173)) (node (lf 11745419399) (lf 13429720636300764741676) (lf 720654011073822734) (lf 11745419399)) (node (lf 1531963) (lf 9445881521099733975230) (lf 999883785980477466) (lf 1531963))) (node (node (lf 122893) (lf 6241755149) (lf 6862999529118679597084) (lf 108857557385286)) (node (lf 6241361933) (lf 122610245099679) (lf 1153052358504087662) (lf 6241361933)) (node (lf 368653) (lf 16040960233) (lf 891790796914212878) (lf 368653)) (node (lf 4362444829) (lf 3277083) (lf 87966836457504) (lf 4362444829))) (node (node (lf 10182836931262867980292) (lf 14966972615) (lf 9298023803242437673012) (lf 1062970465587003472)) (node (lf 105014166282395) (lf 53332555800609) (lf 8560081960708442816524) (lf 105014166282395)) (node (lf 105015240155279) (lf 2056403) (lf 8560081965106489327636) (lf 105015240155279)) (node (lf 1153027620231119024) (lf 3244349) (lf 1044925280483311652) (lf 1153027620231119024))))) (node (node (node (node (lf 286739) (lf 1859779) (lf 3260741) (lf 990882084149657636)) (node (lf 117108525670547) (lf 6510223439) (lf 9298167925027583557696) (lf 1071978764487606352)) (node (lf 122606352326799) (lf 141302345490653) (lf 1044912086343778316) (lf 122606352326799)) (node (lf 4362477615) (lf 9224480056518695862450) (lf 1062930883168206868) (lf 4362477615))) (node (node (lf 2483134469) (lf 729169) (lf 3195245) (lf 990888681219424304)) (node (lf 10404368998033204142098) (lf 1108007568553951382) (lf 1071955127940530202) (lf 10404368998033204142098)) (node (lf 1351717) (lf 1892455) (lf 5682263785514463297550) (lf 1351717)) (node (lf 1564851) (lf 139105067180253) (lf 8560081968405024210970) (lf 1564851))) (node (node (lf 774704907278172292) (lf 1925327) (lf 810733705034629148) (lf 129749620490308)) (node (lf 1946378261) (lf 105181121531399715324264476) (lf 130853897093188) (lf 1946378261)) (node (lf 1342130966160048162) (lf 16980484331) (lf 8117360104038119899150) (lf 1342130966160048162)) (node (lf 4362559533) (lf 3178765) (lf 738678304382681120) (lf 4362559533))) (node (node (lf 401421) (lf 1695823) (lf 7084360466799689891884) (lf 1071965570347958342)) (node (lf 121506572230797) (lf 9371950412022486253726) (lf 639588118269378572) (lf 121506572230797)) (node (lf 7315267629) (lf 17248919785) (lf 1062927584633421838) (lf 7315267629)) (node (lf 11658630516849915559964) (lf 3227941) (lf 1153009474127659040) (lf 11658630516849915559964)))) (node (node (node (lf 1106053) (lf 1035941177349128326) (lf 3260747) (lf 1071946878650286116)) (node (lf 7822230220957683957892) (lf 14430134419) (lf 135799081926668) (lf 1153049056546455632)) (node (lf 122606218043535) (lf 123709958095008) (lf 8117459182130410602508) (lf 122606218043535)) (node (lf 12953460911) (lf 2089207) (lf 990873288056635412) (lf 12953460911))) (node (node (lf 10000375941) (lf 745549) (lf 3342701) (lf 1071953475720052784)) (node (lf 87421711769747) (lf 6241869851) (lf 999897534573559844) (lf 87421711769747)) (node (lf 10773348927599370608644) (lf 9076843046387410583718) (lf 8117234003248553295886) (lf 10773348927599370608644)) (node (lf 2023591) (lf 1153060609606975708) (lf 999883785980379162) (lf 2023591))) (node (node (lf 7527046286980775231620) (lf 6241787981) (lf 954857689203769388) (lf 127550328864836)) (node (lf 6241361947) (lf 9298167940976811344076) (lf 127555362160720) (lf 6241361947)) (node (lf 3288703013) (lf 1957999) (lf 891790796243107854) (lf 3288703013)) (node (lf 3959857181) (lf 3211535) (lf 891800691847757856) (lf 3959857181))) (node (node (lf 663585) (lf 5436465167) (lf 8264979109117012951084) (lf 122052099637328)) (node (lf 121506572181645) (lf 70925010329693) (lf 720652910756888588) (lf 121506572181645)) (node (lf 130303739076749) (lf 140753462198504) (lf 693635711844433940) (lf 130303739076749)) (node (lf 17114325179) (lf 3195179) (lf 792723698934480932) (lf 17114325179)))) (node (node (node (lf 1204359) (lf 5973352519) (lf 3244381) (lf 96762929381424)) (node (lf 14429708439) (lf 48933972254741) (lf 806241099852414990) (lf 14429708439)) (node (lf 10625756967207516225564) (lf 59930430971941) (lf 9445624755439914237964) (lf 10625756967207516225564)) (node (lf 1532083) (lf 17114816699) (lf 1071938082557263892) (lf 1532083))) (node (node (lf 11208351879) (lf 745539) (lf 3342703) (lf 999907975236206660)) (node (lf 8043618172539944263818) (lf 14967070931) (lf 98418102501424) (lf 8043618172539944263818)) (node (lf 8412526040113757855876) (lf 16040960235) (lf 8117261024846317568014) (lf 8412526040113757855876)) (node (lf 12953526441) (lf 141304358887647) (lf 891797393983979546) (lf 12953526441))) (node (node (lf 927828394254614662) (lf 7315497029) (lf 6641602571436743295004) (lf 1062971565098647620)) (node (lf 1946329101) (lf 105785658228184424664121374) (lf 1044957171353976926) (lf 1946329101)) (node (lf 368677) (lf 17114718383) (lf 1044913185855406094) (lf 368677)) (node (lf 4362510381) (lf 3326229) (lf 1062937480237973536) (lf 4362510381))) (node (node (lf 10403094675) (lf 7449862223) (lf 8264979113515059462196) (lf 140746079010896)) (node (lf 52229017165851) (lf 53332689952801) (lf 792710504794947596) (lf 52229017165851)) (node (lf 7449485359) (lf 2007251) (lf 738671708118220820) (lf 7449485359)) (node (lf 8657575969) (lf 3326251) (lf 90165859614756) (lf 8657575969)))) (node (node (node (lf 106501) (lf 5973352517) (lf 3277151) (lf 1071953475719954480)) (node (lf 101165338640532) (lf 120960574963860) (lf 1044933529370951694) (lf 101165338640532)) (node (lf 1008911880453079192) (lf 1062977070778040484) (lf 1044912086343876620) (lf 1008911880453079192)) (node (lf 828761849185206420) (lf 70926889492573) (lf 738675005847797786) (lf 828761849185206420))) (node (node (lf 1269899) (lf 1695949) (lf 837755297094647836) (lf 5906235460)) (node (lf 18143888236565) (lf 105180088500219139439820828) (lf 16576544836) (lf 18143888236565)) (node (lf 15503581351) (lf 13429788191944845393964) (lf 738668408778031118) (lf 15503581351)) (node (lf 483355) (lf 17249050849) (lf 1044919782925271066) (lf 483355))) (node (node (lf 270351) (lf 7315496973) (lf 7084360458003596869660) (lf 990900775847329862)) (node (lf 88521223397525) (lf 9371954918371161194702) (lf 5903597691702104670220) (lf 88521223397525)) (node (lf 892973) (lf 16040960177) (lf 78071231807502) (lf 892973)) (node (lf 8389140525) (lf 3293467) (lf 990879885126402080) (lf 8389140525))) (node (node (lf 10182981046450943836164) (lf 16040714439) (lf 9298167918430513791028) (lf 1071977664975962192)) (node (lf 122606352326811) (lf 70925010313297) (lf 891789696731480076) (lf 122606352326811)) (node (lf 131403519221903) (lf 2056371) (lf 891794094777991188) (lf 131403519221903)) (node (lf 565315) (lf 3277117) (lf 1062939679261229092) (lf 565315))))) (node (node (node (node (lf 548883) (lf 97926681115943859833552900) (lf 3293509) (lf 999889283538616356)) (node (lf 99516339658901) (lf 14430150867) (lf 9298185957018279116896) (lf 1153043558988234832)) (node (lf 87421577519247) (lf 123710025212065) (lf 1062926485121695756) (lf 87421577519247)) (node (lf 1369129474381430828) (lf 16980549845) (lf 1071938082557165588) (lf 1369129474381430828))) (node (node (lf 4630618117) (lf 860241) (lf 3244397) (lf 999895880608383024)) (node (lf 10404369013426501156891) (lf 1108003719927611542) (lf 98417028661280) (lf 10404369013426501156891)) (node (lf 10773132750418740527108) (lf 131407277777095) (lf 6493920524759159963662) (lf 10773132750418740527108)) (node (lf 1466535) (lf 141304224653533) (lf 891797393312874522) (lf 1466535))) (node (node (lf 918820095354028164) (lf 8634058124478226382986) (lf 810742501127651372) (lf 130849266335812)) (node (lf 51129237069845) (lf 139103322218715) (lf 108863664291910) (lf 51129237069845)) (node (lf 1342130966965370924) (lf 15906726061) (lf 8191147080333092323342) (lf 1342130966965370924)) (node (lf 4362559517) (lf 3244301) (lf 738678305187987488) (lf 4362559517))) (node (node (lf 663565) (lf 5436465223) (lf 8264952087519248678956) (lf 1153030364848586822)) (node (lf 88521223348365) (lf 1843297) (lf 666609716033650700) (lf 88521223348365)) (node (lf 7315234853) (lf 15906709681) (lf 1071934784022380558) (lf 7315234853)) (node (lf 11658900736126495326236) (lf 3309861) (lf 8191345248612301635616) (lf 11658900736126495326236)))) (node (node (node (lf 1204357) (lf 8486466157489704943750) (lf 3293515) (lf 1153011673150914596)) (node (lf 10671562903) (lf 1744981) (lf 1044933529236733964) (lf 1071986461069115472)) (node (lf 1318945) (lf 1153045214564941984) (lf 8191246158425383026700) (lf 1318945)) (node (lf 12953460909) (lf 2023655) (lf 999880487445594132) (lf 12953460909))) (node (node (lf 11074117765) (lf 876621) (lf 3260783) (lf 108857020432452)) (node (lf 102815008792731) (lf 6376087579) (lf 1071955128611618852) (lf 102815008792731)) (node (lf 6641602578041397330052) (lf 7449976939) (lf 6493947546356924235790) (lf 6641602578041397330052)) (node (lf 9076653869361316282518) (lf 1153060609606910172) (lf 1044919782925172762) (lf 9076653869361316282518))) (node (node (lf 1171471) (lf 7315529805) (lf 1135001674298916908) (lf 129749620555844)) (node (lf 2214830101) (lf 8265136760400524181660) (lf 129754385449040) (lf 2214830101)) (node (lf 401453) (lf 13503516619794991923246) (lf 78070694838286) (lf 401453)) (node (lf 8389091381) (lf 3178773) (lf 87966299488288) (lf 8389091381))) (node (node (lf 663601) (lf 6375989319) (lf 9297996777246626889772) (lf 127550328864848)) (node (lf 990879889489084564) (lf 53332690051105) (lf 7305631306099873546252) (lf 990879889489084564)) (node (lf 129754184655012) (lf 140753327947952) (lf 720657308803399700) (lf 129754184655012)) (node (lf 12819226783) (lf 3244331) (lf 792723699739787300) (lf 12819226783)))) (node (node (node (lf 1204363) (lf 663623) (lf 3277149) (lf 990888681219326000)) (node (lf 101715631349909) (lf 51132995510293) (lf 98415820701710) (lf 101715631349909)) (node (lf 123705863954589) (lf 57731139018789) (lf 76971720179724) (lf 123705863954589)) (node (lf 1466531) (lf 16846250171) (lf 1153002877057892372) (lf 1466531))) (node (node (lf 13355835527) (lf 876611) (lf 3252619) (lf 1044943972181000260)) (node (lf 8043618171440365453450) (lf 14967070875) (lf 108863664209988) (lf 8043618171440365453450)) (node (lf 11745435815) (lf 1941613) (lf 6493974567954688507918) (lf 11745435815)) (node (lf 12953526425) (lf 140204578824415) (lf 84668301574170) (lf 12953526425))) (node (node (lf 927837190347636870) (lf 5167947789) (lf 6862963500321660567580) (lf 1071978764487606340)) (node (lf 51129237020685) (lf 105785658228184424395685918) (lf 1071984266676387944) (lf 51129237020685)) (node (lf 3020201997) (lf 131407411994799) (lf 1062927584633323534) (lf 3020201997)) (node (lf 4362510365) (lf 3162395) (lf 1071944679626932256) (lf 4362510365))) (node (node (lf 14161240211) (lf 6375989263) (lf 9297996781644673400884) (lf 999920069864292432)) (node (lf 52228882915343) (lf 70925010329633) (lf 7305703363693911605260) (lf 52228882915343)) (node (lf 7449468943) (lf 2007219) (lf 792714902841458708) (lf 7449468943)) (node (lf 106115288670369) (lf 3211569) (lf 990882084149559332) (lf 106115288670369)))) (node (node (node (lf 172037) (lf 663621) (lf 3293535) (lf 891809488611885104)) (node (lf 101165808427156) (lf 134154714497172) (lf 1071955127135223822) (lf 101165808427156)) (node (lf 1008911880453062808) (lf 1099005867797004452) (lf 1062926485121794060) (lf 1008911880453062808)) (node (lf 1098977826827436180) (lf 8658067565) (lf 738675006653104154) (lf 1098977826827436180))) (node (node (lf 1155085) (lf 1794253) (lf 837764093187670060) (lf 120952453726276)) (node (lf 2214830107) (lf 105181121531399715726983196) (lf 120958292295748) (lf 2214830107)) (node (lf 101716705222821) (lf 110016824868412175078228012) (lf 792711604306575374) (lf 101716705222821)) (node (lf 104466155454618) (lf 3227907) (lf 1062934181703188506) (lf 104466155454618))) (node (node (lf 401423) (lf 15906611405) (lf 7084387479601361141788) (lf 999907975236288582)) (node (lf 88521223397517) (lf 9371954918371161194654) (lf 6493893502061884063756) (lf 88521223397517)) (node (lf 7315234829) (lf 17248936169) (lf 990869989521752078) (lf 7315234829)) (node (lf 3557138461) (lf 3326235) (lf 999887084515360800) (lf 3557138461))) (node (node (lf 10182981059645553156114) (lf 13893165199) (lf 8265006138411358617658) (lf 1153042459476590672)) (node (lf 88521357582479) (lf 53332555735073) (lf 76971183210508) (lf 88521357582479)) (node (lf 131404458745999) (lf 1859795) (lf 81369229721620) (lf 131404458745999)) (node (lf 581699) (lf 3309885) (lf 1071946878650187812) (lf 581699))))) (node (node (node (node (lf 548899) (lf 1630279) (lf 3162443) (lf 1044925280483409956)) (node (lf 117110136348821) (lf 14295916691) (lf 98415686483980) (lf 1062977062656868432)) (node (lf 105014032031887) (lf 141302345490593) (lf 1071933684510654476) (lf 105014032031887)) (node (lf 11879702701) (lf 16980549813) (lf 891794095449096212) (lf 11879702701))) (node (node (lf 2483200005) (lf 860249) (lf 3260781) (lf 1044931877553176624)) (node (lf 10404369013426366930962) (lf 1794139) (lf 98417297096740) (lf 10404369013426366930962)) (node (lf 10773348923200854310916) (lf 128108608413863) (lf 666610814739972110) (lf 10773348923200854310916)) (node (lf 1564823) (lf 139104664527069) (lf 84667764604954) (lf 1564823))) (node (node (lf 918828891447050372) (lf 1679437) (lf 837764098891923500) (lf 140746078945348)) (node (lf 1946378253) (lf 139103053766813) (lf 120958292295760) (lf 1946378253)) (node (lf 1342130966965354530) (lf 16980484301) (lf 8560081961807954444302) (lf 1342130966965354530)) (node (lf 8389140539) (lf 3260685) (lf 792721499911225376) (lf 8389140539))) (node (node (lf 5436219405) (lf 6376005711) (lf 9297969755648862617644) (lf 8781650087062056714310)) (node (lf 121506840682645) (lf 53332690051161) (lf 693631312992616460) (lf 121506840682645)) (node (lf 97318390243469) (lf 17248919729) (lf 1152999578523009038) (lf 97318390243469)) (node (lf 12819325103) (lf 3326245) (lf 9445723845626832846880) (lf 12819325103)))) (node (node (node (lf 1335429) (lf 5436399685) (lf 3342667) (lf 891809487940780080)) (node (lf 10671546515) (lf 51133264076869) (lf 1071955127001006092) (lf 1153051255569743952)) (node (lf 6509830175) (lf 15772475619) (lf 8707754992490189996044) (lf 6509830175)) (node (lf 864788446912544936) (lf 2023639) (lf 1044916484390387732) (lf 864788446912544936))) (node (node (lf 90169886736517) (lf 745551) (lf 3285391) (lf 108857557303364)) (node (lf 6862900449933387776138) (lf 14967087323) (lf 1153019921904435236) (lf 6862900449933387776138)) (node (lf 8412526040113757855906) (lf 893035) (lf 693632412504244238) (lf 8412526040113757855906)) (node (lf 12953526453) (lf 1153060609204256988) (lf 1062934181703090202) (lf 12953526453))) (node (node (lf 1216014783430770703) (lf 5436448781) (lf 1008922874964869204) (lf 999920069864292420)) (node (lf 51129505521685) (lf 9298167940976811278492) (lf 135805524607056) (lf 51129505521685)) (node (lf 3288702989) (lf 13503584176538449985582) (lf 990869989521653774) (lf 3288702989)) (node (lf 3959791645) (lf 3227925) (lf 990879885126303776) (lf 3959791645))) (node (node (lf 1204243) (lf 7449731143) (lf 9298023798844391161900) (lf 129749620555856)) (node (lf 990878240020267148) (lf 70925010329689) (lf 720652911562194956) (lf 990878240020267148)) (node (lf 1433647) (lf 2056437) (lf 720657309608706068) (lf 1433647)) (node (lf 1581121) (lf 3260715) (lf 891802890871013412) (lf 1581121)))) (node (node (node (lf 7158066364012550996100) (lf 729159) (lf 3293533) (lf 999895880608284720)) (node (lf 87971199107220) (lf 121510330785941) (lf 98415820800014) (lf 87971199107220)) (node (lf 1008894837821505688) (lf 59930162274341) (lf 990868890010124300) (lf 1008894837821505688)) (node (lf 1466515) (lf 16846119099) (lf 720660607338283034) (lf 1466515))) (node (node (lf 1155211) (lf 876635) (lf 3187075) (lf 1062958370958917700)) (node (lf 8043618172539877081226) (lf 1810525) (lf 135802974158916) (lf 8043618172539877081226)) (node (lf 11745419427) (lf 13429788191944845590572) (lf 720654010268516366) (lf 11745419427)) (node (lf 12416524441) (lf 140203773386943) (lf 990876586591518746) (lf 12416524441))) (node (node (lf 927837191354310794) (lf 7315628109) (lf 7084324429206577840156) (lf 1071986461069115460)) (node (lf 6241361941) (lf 123710025162911) (lf 1153049059969204328) (lf 6241361941)) (node (lf 7315234853) (lf 9372022478413690945710) (lf 1071934784022282254) (lf 7315234853)) (node (lf 8389140533) (lf 3244315) (lf 891800692518862880) (lf 8389140533))) (node (node (lf 7748434236364146507923) (lf 7449731087) (lf 8265006135112823734324) (lf 1044956066809086032)) (node (lf 88521357615247) (lf 53332555800657) (lf 792710505600253964) (lf 88521357615247)) (node (lf 97318524477583) (lf 2056419) (lf 792714903646765076) (lf 97318524477583)) (node (lf 141300197630113) (lf 3178813) (lf 999889283538518052) (lf 141300197630113)))) (node (node (node (lf 303109) (lf 729157) (lf 3318163) (lf 891809489148756016)) (node (lf 1269787) (lf 134155184283796) (lf 98416223354900) (lf 1269787)) (node (lf 303139) (lf 1099008066820260004) (lf 1071933684510752780) (lf 303139)) (node (lf 1515687) (lf 8658067549) (lf 792718201376342042) (lf 1515687))) (node (node (lf 9887797121271134789636) (lf 1925325) (lf 1008900880973979692) (lf 122052099571780)) (node (lf 51129505521691) (lf 105181121531399715726917660) (lf 127555362160708) (lf 51129505521691)) (node (lf 128104984289445) (lf 13429788191944442740780) (lf 792711605111881742) (lf 128104984289445)) (node (lf 137451705688242) (lf 3293443) (lf 1071941381092147226) (lf 137451705688242))) (node (node (lf 663567) (lf 14832738445) (lf 837768498012176436) (lf 1044943972181082182)) (node (lf 121506840682651) (lf 9371954918371161129118) (lf 639588117464072204) (lf 121506840682651)) (node (lf 3288703013) (lf 16040927409) (lf 999877188910710798) (lf 3288703013)) (node (lf 8389042221) (lf 3244321) (lf 1044923081460154400) (lf 8389042221))) (node (node (lf 83418980840616371454885892) (lf 14966972559) (lf 9298023806540972556346) (lf 1044957166320730192)) (node (lf 122606352326807) (lf 70925010313249) (lf 76971720081420) (lf 122606352326807)) (node (lf 1071961176731410598) (lf 1859763) (lf 990873288056537108) (lf 1071961176731410598)) (node (lf 1630403) (lf 3350935) (lf 891802891542118436) (lf 1630403))))))
set_option maxRecDepth 524288 in
private def p13047 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9940c081f90236015c08180f70b72143c065867480af098c03f82650d2607e4361826f023600e4029800b00261b441a9826d00ae05bc05c804302920acc0be822904620e040c2833a870319e406585bc86a719ec06585be82371a4c0fc807f04da09940c08231045e08a408d80f1020603dc34085b90a1e053433a82dd87421b3208dc69303f200e403f826d04ca098c361805300ae004c005816f0da2053408d82b3846208a4340867506a616e208dc03904c61a4c0fc805700fe09941378381029a014c00580130da205bc36182310452046c0be82b306761b8c2de42b380fe099401c82630d2607e402b816f04de0e040a681858236108c21c83f5030905f60be8679073e0e420bec39d07420acc33e411b807207e4349826300a6002c00986d100ae05f418d807f04ca05340b7803100661b0c118822903e20e4408d833b084210dc1f482b30d821702159c03900a600c418383b30a160b7415981b3871e0a9208dc1ef038e075c1d084c9098e19f40d683070366046c0d8845e872300e40298031099e1a3c18383b30a160b7415982a4870300e413180530016004c368805702de1b0c11882290d1a19ec2df816306a70e8436f41f98d2601fc136826503f2040c37041f980fe1a4c36c803904da09941a981f9070219d406c8518870302e41c085170196035c27486b509c90e0605c80c701a6036436941f9817200e40fc8519018e034c2dc86b70b1907e605c818104c60c1415786bf0722046408b81b503f10d4e03f826504da1b8403f82650dca01fc349838106a609940a6803904c608c4114806300a6015c28b801302de0e8419d86e3084213a421b82b5016e0fa40dc814486a7099413686e10db2098c18282af05be00e4131835300ad0e0603f826504da1b8403f86d90db607c40f7869300fe099413180630a4200e418383b30a160b7415a838f00a6015c08d8119006600c40be838101dd1b96031851c8db709b413286db0dc3018c28c46db83e2099413186bf00c6148236cc26f04ca018c28f46d582220afa288c22f0a211b4e2db86b50b151b2e0dd85c08d5f004c02946a9846208bc0dd869f8d3e029a105c20b0a511a4e03f806904ca1a4a34fc003028d1a4e10b85d88a2700dc105451183ca029434b83f689db02f4066856a879f08c411480250d3e1a4c01f4135826a05fa181c435079d01fe3578399030201fc036866109da0e74181865d04ea156436e850f84be00dc074850e8607199412f82af06060b3c07486dc8a1f1b2c359426b855e1aa203fc6af00fe09ac03384ec8a17040c1db44ed8cc20e8432d44e18072015a135c50f0742142a03fc6af09da09ac03f84e08a1b1b040dd816187de0f64052407f82c20e641178229055e0c1416782cb0172039c06f828d00da14242c385b3004201c401f83c3078a10dc21a83d5079e029c0e6807e84d709ac270c6d904ce1432135c4ed0db209ac033850e84d709ac288806709c11446357839d04d208f4131810300ce144c1db85108cc7199c33182730cb9199e13482670ccd1b1e03880788d5f01b4363805d0ab10ede18386ae87230edc16f42c7858e09121c1c391037d080e10183828d9f06ec0f246c78db601b413186c70da600e42eb80cd01a21b52363c06d0db61b1c37286e10dce03c407b86ce8dcf00e413180530026002c2d986d181ba1b4402246e180da1b1c04f86e100da098c01c805702de1b1c11882290dbe1982372c06d0db91b8e0dd86c103ca0fa421b83f68dc303c436746df8676108421b83e90d811b7603485d6885308bc1148421085210dc20f83d50792028c000803e8db701b436cc0630a111b0611886c08daf1a8421044ed80d2018c27646d380721b4c07b85b30196030c36ac65b0416161a369c0b900721b0c029865b0026002c06580450b661b4611e80b08d4f08bc35346cf846208bc11486610b661b3619d8421086e0f540dd80a4870302540d6838105491b2e02486c9805a05b2363c1630cc105860b181610a1d1436033850c8d8b0ecc157825f01d60c0c16682db052e0a92361c0390d66002c02946c18376051235fc2af07660c0c16f46bd860a097c07482af05be0b3416783b5070a0ea235dc0d1057d1ae601d86b780e60eb235ac073056a02c2359c25f00721ac6074804487b310bc1ec46af87660b7a356c33b082f0b8420b46ab832e065400b4015802a0034130804a877303f408081ac85c3107c21442dd85c2090416e409181220a8a1c5c38b077106f60c981bc8d530c14167440f881e08e20dec1e903791a9e03880a28d4b028c34b83c2833b06440ce44f78912016424b44018802016402f805d09ed136e02c805f09e10ebe142829c875b0ac4058419b8322066a190c3af06de0eb218dc193037906860d0806100d6138a0d0c4db00ca14e204ec31b06e20c8204bc09d0342025a26ec0e5006e00ac0224401880201b403284dc880314fc03184e286e700dc0b58261005a011a14fc425086a1002105c25f005603ac02241b783fe082a0d9c1b3036e046a14dc29b06e60a7a351c167008d015601c80548d4310dc1f4469f84a60c4419c4695878e0fc6217841487830f041f843e5883e0f921f5c69507d51a76198817302850c560148315024d1a6e19783388d330fa421b83c28d2f10dc1ea469588720f2a349c429083e0f221f1c43507c5) (q (ReplayFast.packedGroup 6 0x6c40cd43f583760cc41fa46df8c6e195c36dc17b08711b6602f855488670564282434d869a08d61df8432846708cc00282350d6a06ec36bc3db0dab0f040a346b58376032c0534693806a0c92169c05300aa03c40b782d28cdf04541e7446f84d2099c32a446d865e056c0dd823907220f641e080a700061b02099c0d105da0aa412b813285471a5c35080a5028203c4349409381260a8a234c0f7079d118e08183ce88c3038c35a44438886115e337821d0c99110e10f82230c850b760ff82dc83bb066422141d9806a09f410441cf83b207740e7847083ab07540e284530382115a0e2c1d5038a072c23141d588aa11840ea846888cf1b542378467038211b236ac6d508d2073423146d5838e075c23046d38446087c10b862c8cb318d4317c659043a18ba31ac211042a18ea19fc21f042e18d219bc337045a0cfa249c06d00be124a25fc225043a12fa095c19902550f961f281248da31844367c05d0a9914f602f806d0a791b3602e861c8d8b017403685608d6f18fc07a854c8c0f086411282270cb102d605a86b70161028e15580a2883f0a4420f4185830a0b022fcc5f90c0d0ece1ed86970766104436a81e483eb06ec20783bf028904761e1803e812b02540fa811c81f303e405846c1865e051a2fcc21d0bf1148e13085228d7f0ad405946ab802e1aac09b81ac8d7b05cc0a242cd84be03a41664439806a10e2025c16700951ae60718048806f00b401b46b783d20e0a35ac2b1059903ae01580eb00950f9e07083e68d6301fc05b46af81d21322353c2b101690ae611c83f105711a9606d80fb07cd1a8e13f810300a51a4e0b784e08ccf055c126832f06260ce409383b9877a10aa093c11f024d04f61ee80330279063e08183d4827b0f540bd83b903ea04f40c7466384be01120dfc109037d0fee1fd8390886f10dc053410b8216014a20dc41b0671159e13f8052840b00a418b82048a6700ac0708044875b0cbc1d64143865e050a295c25f01c60112294c39b05fe0b0a0f3c39503cd148e0b480468a1f05d41f5450d84e60e020bbc05302ee01521dac3b50831079e0f3807e82ef07b40bb443585da10d2285c0730169138e12280b5072a01fa267c33102850a9608382a4872702dc0f5c1eb072601fa192c27b064905ae130816b005a012a264c26102d20122263c30307ad12660aa803e88d70c2416743dd85020f72203c331023e101a204c0f70811117e1e083d0887309f402a4285850a0a8a18ec365063910de1ec8238886b0aa415d441f8552107a218c02d02ce010a143c317023e0cf436b814280ef0a1c03b40a380e2031405140f981f202d403f838306f20a761b7829d05a10fae02783eb028510be074825f009110a601580428847047c0a1441f85ce0aea20dc381084110562058142881b05d408f831702861b5c19c440b877e103a204c0db07cd101e0ba8142880709041cb84e102f201fa1ffc2ab01490ff606a8021007d0fee16d834c87eb1a5c15580a7000a0e021f9c2ab07d301c405343e780e602c21eec17b00a9030615680c087ab05ec14084e087a70cbc0b88144864b0c940db43cf84fa00d402940c18042030201bc0370d4508160fd82048237036c08d438383260e0a14bc3cf052d05f613f817c879f099433343bf87fe0fca1dec3ff07cd0ede1ff83dc876b0ffc1e943ad88720eb21d9c41f07f90d7621a835c870310dc1c04239881608e21d6c40904710e4620682388703101c11c4009877e00221aec3bd00110a2e06e8045047a02c2048c28b0121083601d83ac816700ec05940af807602ba05ac03b016902de01d80b6832f07fc106405180720142058c03b0161012601b8048809700dc0254043806e010a03bc19700ed0cae1c6832a86530e34194420983fe0822090c1950241014e01c8052808f00dc0234045806e0112151c38f05450b4e1a782d3085a0d4e217841a8183030403886a5007d0b7613d8244823700e408d417782ee06b216dc41f08610ace1d8834e845f00dc12f86b0845308bc114813387420afa097c22f0a19003e099800f025d0a9608281ac852f198c136826f0d0509c60a2823187820f6a105c20b019603442cc420b8bb602f42db41f9837611aa0bec039056a04240be41f183e2032c06b852283e314ac0618532837f00ec35a4185882a10bc201417d8d5e02c208dc0f70d6d03fe1d0833a80ff064c0df40578d2601fc137827104da099413180570932157c2b28563023603ec07f853102fa02e406380c30196138c294855d0d8a097c18282af059a0b3c1c2829707520a941da82da82fb0994138826d0abe03ec29880f102c608c4117822902fa0b742ae417d84ca09c4136855f04de15940be803701f614c40788163046208a412f80e904d60e6419d8421086e0f54353820a82fb03ec29880f102c608c411484e308520cec1ce856706ba15841e7854c823701fc137827104ca015c2b2826d0abe1a4c131817d0172061427180370236157406580d70a621ad429441858172031c06980d90a6214a435c855c82fb01fc138826500ae158c0b1826f0aca09b42af869304c608c4117822900c6138c08d855d07420cec213842f07f6105415f82c105ca05f4298818503de1b3a0c2c11901ca14a4148855a82fb00dc06e82b501660edc0dc856703e2079208dc6bf0d79015e349807f04da) (ReplayFast.packedGroup 6 0x8361fa820d0c810e8e12b825b0a010df600e82910df90dc612b8528846308bc364842e83c7047c0dd81e3032a0fe2079c1bb01e6047c11886c0867f0cc42874127803e049a19dc1bb0b2d0a661be837105310a7614e833f0c950c161db842a85770edc20c410787460d0c1d3810683bf0edc20741d380e20aac00e82ba83a3077c0e884708387070c0ed81d308e9071612e81c48483096412042fd849a0cea085c03b02150bee17e82fa8237040408d42af860a0aba1d2c14b0dc504c61b9813084ab093c12a4355801614aa17bc2e309990b4e13982d2859b03441d942bb85220aec1da86fc8577092c17b82ba855f0abc166430f81e20f9a16fc1fd0df506260728430822f0394214409b822e04640da809a804703640114135831204d20eac35502760c3a0e2c3a508d502ae19682570ddd023e08482de810707540e2808308b2070c22d408383a6072422e4077811e02ac041807683db01540f68052823709f408d404b805a012a1dbc3b7077e1a7a0dbc03504fa06da18cc00b07b90b8e10e84c1027e01b402f80650962125424381d705160b8c26486af093e128405c835b097a01c4261824b04660aac134843685c70dcc0a984a683af098426e419587c60492098c37f06ea06540c88167005a04b418c8130827f01ac10e84a4825b059c016813f0259073610e82150969070615a82e28117064c0c8808b039a12040e0847a839b064c0c881c703ae11ca045c193032211dc23e81cd0905022604481b10115095612c82550c790fd610e82250446192a194c69704ae056c35483f485a303443784285850a0b42187c30f06511a1633e82ed0d091bfe03586fe8e23088428d444b8536112a267c253099d1bfe37f821f00c2145217fc25505fd1c1e08f87068e1f018403584fc8e0f01c40dd835d07da1a4a381c1530e0501e603881bb0d260fb418180788e0706ec349439b84ae0e6a008c25f007214ac15880e300210f960cc811f004e0f941e846ff80c213f2378c3a105851b5e1c3819c848303541fe8695083d02de12080b68933031c011c02309311aae11883e8899f096c12684fc869b0cc41a684ce80f3009c066819900f102861f7807103760f640504693823e1bc2339c2ad018606ec08f833102a61b5c1f4442d82ae049a1c1c15b07050d2611880a0806309fc01840298052055c1a442ff8492094428b42f385fa0bca0d6c2ff0ce904e635581390359009608f8024825b06440ca812c870706ec360800301410d4e01e8059034108061068369040208743394349862e1bd410181268477036406385b680eb0d2411d807484030194373870704021a4c32c42018e0e09540fd870d070619641c783b104fa0f3c21c80350e0606dc196827301e203dc0b782a106460264100842d0dfe0d4c17882d4871f08741c74383843a0e0a386c4630cb10ce618b833887370e6c19d4673843e19ca229c19908a5158602c85608e1708e41f882c08e0f01643834709873a0cda188c317062217e20a1c14308411c1e10e8705843e156a08ec1bb018e029c08e4703806a0822380c0d3007d1bfe10f85b484030ab410043fb887204ec16e428b87f60a2a0b6c16d085d1bf6062807a8d8f03c41e743fb8016003407b80dd07f50cf605e81990d8d0a7e14f833c8df70cb413783808547032c15140f3817a06ec07946f981860fa219dc32d0675142e070850a88db0ab423646e582120f3a0d3c1a70dc91bde1568436850f0cbc14341438d42050a138c27101411bd6197815708451bce15580cb08d9040613e810082a30b840a846ef82c603fa171c27f02120b8c05b469b873a0cea0a8c1510d350c9e193865887730cbc09383b906791bae0b9834e8d5b09b420881328cbf097c2f4c0e305620b42271c2e106790e3e10f8670871b04cc1d086ac8707087c3354327841a09f401a81b7064e1a4c16ec3cf09c610e214ec21d0442084432f420d843a1b9a085c25f05b900c6018810a806700cc0bb411b806a0f3c07e817682030e341c78035032d01d607b811b0562037c10680b3002601d4080807f07060a72012c255004a031c0dd86ef007d04060bc810100a10bee17482fb0bd1133e08f84ce8dcf087c110866c8a1b0aa4198850c8d230aac15485b881e70ab407980a485e70bcc18086908da709fc08480528693037c07b820d05c7004c02942b384fe040c27041b383660b8a121c23b04860d2204cc27305650236046809887eb032c1fa412b804e04aa143c157050d073e12986ea829b053437341c5839e071235ac2ab0d6908ce00382328cb31b4c32c4635842e18d219fc227067d0f4e0a883d2840b094c10243fd84b20ff21f9c0c507e503ae12f80ea81230e3c04846f18662051a16ec2b105b91bbe1e483310da9117e22f807889c707b40bf42bb85220aea1fdc0b10482014a101c3e307d9080613983fa820f0914100820280230034008820d020e138a0dfc0e1037d199e00f866684db07f4154826d07011a9615a86a488c3097c230443783760cc421b40af80e602ba042c0850131029e3508697028a050411b8003014d1bb61c483ae8dd7055c1988175050d1ba612d803e851703dc06e828b008a004c11d80528dcf0aac0dd86b504621af2372c1a902fd1b8e08f869c85470aac0dd86b500060a8a35ec3310d79190e03686428d8709fc08186c28dc3))) (q (ReplayFast.packedGroup 6 0x8ee156835c846b01742af41d1866207441d2420d80be15120f7c05f0a75074611a834e83930aa40e1c277023e0cc40ba81530829042e12a82ff021613f201dc343063600ec122405386b2014a006c0dd001906ce12b8374835b095c19e41a584ae1bca019c1a5006506a612f837a820f0114083407982a601e2019c1a90065064613b833e81e7055c079418d815e175a0bdc1030365014e029829c810f0b2c04386ec80ab01540bd818d035a177202ac0550d0a178a0c6c2f505d6176a0bdc30105f60bc42f2415f87ea1b9c0bd820c80a7014c1b9818c81a7034c28b80d709c9034e06c80d30b15050611d83a90a2d042e1278248814f029c23381d108f2072423f40a783de070c233405585e60db2029c05307d20154053855906b61b32053c05307d201542ff819106b6187408585b300d2029c2eb81d70b0d042e02983e900aa06441ad861d05161b7202ac35906a2014c1ad86d104421b14313405386b20a741ac82b9044a0d6c029806d063d014e0c8815f06b60ccc085827b006a01b4289805500a605bc07882250b4615e408f81530376050403880c306910d0e1cb807e82bf0d640af82b9844a17e20afc35b02be0fa403682b882bf0d6c1a183510322098402f806d00d614b42a1853509ba057c0a9823300110d4621c8351036d0d0e0c8835b0686087429e434380da01ac145821d0b8d07361258342832306441f4818d0a120d6c031861c831b0d640c8818d080213f20c6c1cd032210040c641cd8802064436d81cc880306443888401032208840318626880308840c886db0ac10646032842b080200d41ee843306b20642219c06d0442078a215c06507d20d6c03684f487c317d42f98571018a166a1dcc3b907c214fa0e6c1cd0a99103603684f288030d6c20043e986b2081c14e43e580d602ba1f0c0690a710f5e15183c282bf01b429240a782be066401380a68013009c08f81bb02a60d7403880088773017402d85c8876b0ed431143ab80ba17b21d4c0cb09d1020607b80808747131c35a438d807601cc00b42498492092c28040f986621baa006c22f001a097c15880f88717037421842c581860b12004c009046e1b521bfc261006d0d760618071023e06ec1ae83d707d10df637985b08107032c041437b84c219421aac35507b90b1e01382c6813308d404c411582ca04521bac3a10d75060e0cc80008273060c09c42458306091200bc183002d0db617d85e686af0f040a9840686a706ec038827086870aa417482be867b08cc37940a78186029a095c41306060002041c331055606ec1db808281b7054c09540af8c6a08742e5408181b602ba03ec617064e1512000c081000201f2010c0210e010cae10e82110cb90ca603682d885c70c9c171431f80be151a17bc6190c520c9c02f854885c701b402e856285b301a42e642d180b614fa15cc60f0c3a086e10d861e83b7017c2ab41d381960ae207fc25701fd020e0fe808283a3076c0e840c5818a074a143c253050d0a2612983a281270a2404942c982ae0f92163c1530e0d0b1613986f685471a5c15142b98d420ca2149c25707190a0612b82d0804b0564012426f803e0cf211fc15b0865089e0dd85a68427183c109861283ff18440f1c06509e5073602c84fc8363017c26f418383fe1962053c1bb023e078c0c18125014e0f820d1c1570771064e07d86be810f0b2c04382ce832301b427c418d80c618420c5c2930b1505ee113863a829f003416482c50169023e15a827f011d02160d88084829711440de845481270b64049413f855209cc15c413180e20df2096c12d0b2d03fe197815b01fd04b610e8598815b02b40de411587420bf2045c1530d25020e198826f081d0116022808b029e05ec04183350229022e0bd808b066a0b8c09f84888117020c022812d066a0b8c0a584b281070114041808b066a0b8c0a984a8825b01140ab82f681170bdc0418045025a0874045412d85ee020c02281570951022e0b284a6810701140458365025a0bdc041821d026105ee17b815b008904c60ae8486810705742444045808a18d40bd40458262011401c831f06f60dd40c9819103fe09f421c818b030e119c04182f706ce0d0c1a382c7075505ee09882e3098904c60988635039a1312098c31f008a022c1b484390316061c19a837b06ea064c0c883a908cd022e25f808a808b04c427b8131008a0c7c0458365025a125c25c82f709520cb4129840c827f0dcc2544131843a017c24a4045808a13440988065091d04c602284d105c6093409f831f026212b40bd849d05160cbc2518667023e06ec26a86c106d21a8426c84210d3505ee022805f09a1045617184b2808b01141b0831e808b01141a9808b8996088425c404586a601140328225091901161a982e3066a0db4098804505c6017c24d866709210116171833506ea0dec1b6813f07520dfc09881a50346063c14083dd07aa05ec1c5800b006a0cac1ab823f008e01140c6811501160b8c215866709ae0bc4269442b89560bc4257435386be0c7e18f84b309260c9c258431f80da017424b832709710c7618e831e83430d4c0d04429864e100214ec60705390fe602f85428357018c0328622806706ac01943e7847a01121dfc0d7019615aa1dac05d00da15721d9c05d00da14c208ec15902390e9e12f80368343068402f805b09dd) (q (ReplayFast.packedGroup 6 0x18c4092857f03fa099403585cf0516063c2d4864f018611b209cc51302e104be05080530db61b640458065014204bc09c825f0db600dc02f85530cce14ea09cc0650116028409786db030a08bc0058324825f1b6c09240a180ca022c09c80a1025e06a401b817507ca144c357828b0c6e17ec32b85830b5e07f416341758c6a18c2097c17107ca097c01b8513049a1b0c145812f0bfa17bc2cd85710bee07f403882c4825f10bc289832f029211bc097824d02ea05e410a85a482f3030c09d41758b0a15ec2b4858103fa1c0c156840a82e30854318413b8332047c03881bb08be1b02050c0650272022c09d80a104fa004412f803503da00ec0b880370a26025c03585d30b860cec0b48153088d05c612f80370a2604bc35786c301d216bc2fd85830ca606ec061843b0475028609c8065011604ec12f803704fa004428983cf01e210e40b7806b02e215b42e1812d0186028437a41718872061c21741438dea0d3435083230842065c17e809307320a1209dc2230c9104e6032808b024a144c02f85570a4e00740c2852704be003401b852f0a76030c038819908be1c0a097c01f003a15c2092c05f0a9d031634b86a107050196032822309fd024634c870280a303dc028408b8122022c0974091811604940628090822b02fc155815b0229024604580910257014c02140c588c6015a048c08b024a04ac02b861304fa00d4022828b08c610e40f6859f018a15d401580908257022c0f14125811614f2048c1a704fa00d4080803902fe067c09d8197012204e2040c0f70812100c0404013856605e400940c981920aac1988159037608cc0ef40b7865a05d40ab811f07d500ee03f83950075004e0818567002600c413f82b503821ac40f5837902f5014619884230d2605bc0dc805109c2004c05b4115831606ca067c15b076d02ce067812b0501022e05981710286022c145826904960adc1988115029a04940c985fb03ae0f820c9c2ab06621c0c0a983c104660e42092c28b0b5e166c0b481d70992148c08f81530ad2002c0cc86a30b560ba409281fd087e19bc2d241258552007c125840f077a04920a6c37308850456045828b04d2053409e83310496166c08a84210d421bd40b784390566169413685aa829b022c1458269086202e409e83a101fe109c1f881cd0b56118c31a85a48117064c04582690496017c297855506e6075c065852f0a76149c15581530299064e045826900be06b2045c0dd09921b6406e838b00be14ec1d08165022a108421284270d420f8c1f8801f00be047c04581b9032615440e681cb0249050e059826902e20adc0a1806b025a012409e85d2809305a41308523009200ac076414384d2092c15b8143030a01ac05785d3006a10e40b4837306621b4c0b785c30ba2047c17482a902a6105421f83670619050e0c281a500d602bc21c811f02ae04540b78142834b01ac2e180af086200d41d080ff01721b4c21382350ba105ce11e850a816701140b880b303b605c402280b300a61b640b88173008a02cc02f835f034906b609e852e834b199c2a9418b83760aea0b9c04502e202cc0c280b3031602cc0b9805f056e14ec297818905560cbc09e81f10376056c14182bb0451062e0c580530db1062e2fe83730cad0616035805f0a6d05ce1c581ee827b056c0d640b3827a02cc125828b02e6063c231863903fa09941be81a482e70a2c0598173030a062c0fe81a500a6085c32641a58b62195c0eb80090b09062e31c80530dbd06160b9828b030a062c0fe826506be199c0d285ac831718cc2d2815704ce06b20c2c24b0c7211bc0fe837c82e70a2c10386db0caa11bc2d882e902e61b7c0ab81ac82e70a2c36d85b1079e05a426480ad0cde054c0fc40b3816604f603585d50db602ba059c215016617f436d85ee816702cc145837302ce1b7c09e86390b62118c0ad846f035905c603281b100d613ac0b88365044a140a0b8c16d0a0e09a4282823f035a139c234821509f505b636d835f0539058e1d08251062e08140b18405046e138a0b1c251030a08120a8c3b102e505360388233086d03d607a818b0cd100860ae802081eb03d414882950c7503d62c4828f0af903960fd828f0e1501f6038814c809f09440414043809e0bdc021804f00fa013c02180e500d60742072c2d10b9101f6193861100af01ac2e3404380fa013c02b80f500860394118861481cb03d4021832702a2017c016816d0a85010e13381630c2614f4145859f018a15d4072802b0086052414581ad0b3d058e193805f043e15020a8c22f07f104be107821281eb184410f862080af013c21481fe809f01b402b804f05b1019e2d280c30af5013e027823100cd02ce08084b680af01b4193805d0e09013e027864305c6013e0368067009e18f405982d90516169c0b180cb035a015c21c83cf02de03c409740b38da2013e19383b5064e0ee4193870500ce0544016807d04a60c9c0fd827505520cbc1d6817107220f2c1e083d3009e06e407880f5076603741f380b282a30c9c382807d055209d41d5831704a607ec0a840678492019c214840c849310a403184fc846b0fc40e6420d825e06b20eec0cd03b905461978151072101f611a824900fa0832124c06d046901f6026807c846b189431f83270469086e00f823a83a3017c29a417382e60742107c20f0435) (ReplayFast.packedGroup 6 0xa2c35181c2804b0bcc01281dd80c207fa012c27b004a088a0aac62f08c609a2012c24d02aa008c01283c905e20f0402841c9864e09320e1c2690ce60bc20d1c097005a112a0cfc18f03fe144c11480e3812e038a0cec32f0835048600a812080b7005402d81fe831308840e6416b802a093209fc457002b017400a822500ba00541c7412b825607aa02ec05d05060d7c0af412b83c6083c1d081a2824f057c1af812a824b0e741d0827481f70c4413283130315035606a8291033a0ff2072c0e5044202ba072c35f0275035e1898157024d02de20b837080d701ac0fc40b1823e05c2033c2b704b20a2417a403d8522093a00ac05b0632016400a401d848604c40f44015802a087c05b4015803a00541b98324802b007400a810d009a019c26481d701ba087c12780f504cd00760cf801d01ae00f402e82f6807b0134086803d067a005407d82e704a20a3c0fd80b081af067c06b804d021a00f419e801d002a0e2c218831f0172039422140fb80ba084a072c25104ee0cb41d080e481af067c026810d007a0cf400e825103f6005406b82bb03920b1a06bc251051e07ec19683a101ae0614173813e81af0c5c1028165053d007600e80b780ba0a6200ec19f088602dc00e818a816f0134086803d067a09dc09284dd047a04f405b830f03f102c619683a1027d005610f805d01ae067c0eb819f01ae0134086803d067a093c148818903f203ec15a80dd016213240b5806f002a01ec0a483d107820c8a0c4c09f02620f3434b822707e5035e10f818880f7035c03d418980ba0a64026810d033e00f419e8277003a110c0c581250d4a04f40fc4125809a043401e833d049e0a4406b81990592000200ec04d021a00f419e8277071606240fc8443049e0aac1968291003a04920d1c313003e068a0cfc0590649028616c85f901420b4205bc277016d01ee00e807a819309640644033833e00ca0d0c2570d59041e1a38106800b107c2088413000a1432092c2570742035c160841108260e04002c303000a01ea011c2590045019e0d084db024a019c13b80af021607ec0e1819305520ba4352826a833b1a540c1412580b2019c0b181250341060e161822b0579049611b8291024a034c0c1406780b2019a010c25b0041038e071819d03b90d0e02d833c833b097c0ce8387071217a219fc44d0892071c22341a1867a04340d0433d80ce09ec19dc21f01f9019e033833383fe0c6610f826080cf019c19942838506087c14c40678cb2019c0948191843e0952033c06703f6087c006812180ba0a0a006c25f006e1374006818f04520024178406780ce048414c406784be08bc217803709ba00340058149031607e408f80670632064219cc217043e13ea199c2f3064b087c0574323880e05fa07ac18b0ce607e2016c02d01e90506016814081a700b4069431f805a1a4218ec02d09d9089e0168226863700b41df4319805a1ada105c02d04150c0601686ca85ff00b434642fd805a1a2217dc02d0a3d0bd6016851c85e700b428a42f1805a16d2175c02d09dd0ba601684e885c700b429042d9805a163a168c02d0d0d0b1e0168608858b00b433042bb805a1a0215cc02d0d1d0ac601685e0855f00b42c84299805a1842142c02d0c550a0e0168620850300b433c427b805a19a213cc02d0ced09d6016867c84db00b433a426b805a1462134c02d0cd5099e016863e84cb00b43204261805a173212ac02d0a99093e016857c849b00b431d424b805a12e2124c02d0975090e016858c847f00b42c9423b805a162a11bc02d09c908d60168594846700b42b74231805a15da114c02d0b1108960168644844700b4338421d805a1a0a10ac02d0cf5084e0168624841f00b42dd4209805a178a103c02d0bb507fe01685d883f300b42d341f5805a15aa0f8c02d0b7907be01685be83d700b42ce41e9805a16e20f1c02d0b6d078601685c083bf00b42d941db805a16820eac02d0cd90746016867e839b00b42ef41cb805a1a2a0d9c02d0cb906c60168586835b00b42ff41a9805a14220d3c02d0cb506960168664831f00b4300418b805a17c20c2c02d0c0905fe01685ec82f700b43064179805a17120bac02d0c0505c6016857282c700b42784143805a182a09dc02d0a3504e6016848a825f00b42b24129805a156a092c35707a10246129809080cf03a412f82af04d60e140334121805a1b3a08ac02d0a2d03f6016863c81b7007409d40b5805a191a059c02d0c5902be01684fc8143059414a80d702c501fe1488199016501b60ea8244805b01b4016404b8406028201dc25f01c6012c1588169002a02c405a86a703d201fc01d836f06ee0c74121401184fa0042050c31701b502460b2833880cf09e4033408b855a07d2016c21d005901ae197811480bf0a64090401388d2004a02bc1e1025100b602f802d00a6010c050805f0116185404886c300ad00b6048805f01161854050806b005a1acc02b406b80be084c02f85eb0142186c048808b0c2a00d413e806b08720f3c2e3816f01fa03a4361842f0c2e0524057861904d2097c0a140af8516075c2cf86730ae9028602f853c8123017c0f14067875e0822032c0910931017e04580650142014c09780670ca201ac02f80af0aaa0c6411740678272049410a825f0af6007402f854b06aa00dc2d285ef00ce055c09d4125849a)))) (q (q (ReplayFast.packedGroup 6 0x840cc800107a20f3418183c10d2e0f7c209807d02a6047c07880a303f2012413382ed086a044c0c1822d038e051a010c261007603f406883290532093c02380af0042148c03e844302a6047c07880510d820fbc1ec83f107fe04cc0fc804904cd01460dc805b044d011e03082608077098438783290532048c020828d04c2144c03e824f01e203340cc800107a20f341e086970076110c1c180e303f100ee289824f00a600ec112807903f10106130807b04c20184057805104c201840578047049e0104133806902d2059c221818b01e607e403880fd08c2197c0a7852a80e30bb403f824c80d3098403080af00fa019c023824f019a0104133806903f2041403580fd05da01c4056807303160dcc221832f052501ce091819900e6111436b819b035e0cfa039c08d010a06d423280a707760c32038c24f086211040c586e108a501ae12f86b880d3098403080af00fa03c4023824f019a0104133809f037606f40a5843d01da086c1d3818a808f098403d826100c200840208267015e0924125806700fa148c289844301fa0cbc0d082ed016601ac13e803501c201cc082808902ed01061308061015e019c0208069004206fc07581f901fa02fc1558329053201f402380f10a46089c12383ff0886056c1d082cc80d3093c130806700d20a6402481f9017601c403e80f100de1b6c21c822502de0cc4040822704e102061308061015e01460ad815300a101f603383cf00dd012603386e500dd01061308061015e019c0a480490082093a024c06704c2018405781bf03f205241308061015e01a4289829901fa012405f8443044e0e84035813d021e0444288404180d20a640b481670886062c06680db03f205f415a810904fe00e402082450382079c270407b80d20a62037c6350165010e19780ff05560c1200ac3350085003600a800c800b00540024067802a0952032c015025d017e00a812880bb09cc0a84023802a0d2c011405b82e614ca02cc63503bd013631a81b0806700540114029802a014c0114015802a01640268343005100b6118803702e1005602c801505e600a413b80150242016c019816b04a200b426480dd03260bc2016c02d027d01460a6818a806700b400a803306e6115a019c015031d00b61d0816b005a00a400a81cf031d00b60148277027a016c090838b002a0bc2014c01500ba088a011c00503220032002c00d000a0cea00ec63505890016006801d00460012012c23f010606c2011c659004a043417c802d012e00a4372830b004500b613e8033079e040401a8045005600a403982a501c20e34044843100bd00a60128029005900fe17f81f1058e0aac0dd81610e0500b617c8443043e01aa012c02d063200d4014828b0d460094221803f05160c6a01fc31f04ae0e8410f82c1044a089c0fc8419065a033a016c319087205bc1e780f100520a2c08b8149005a032c01ec21f03f100b6221821f041a07e2002c01d001a001401680318dfe0baa016c01d001a0184002831880470a6c012844e803718d40d440138c6a0632002c031005a001423480130672034c033801b02b200fc1e482e1004603fc15d4031805a0014234801306720564234802308d206cc10c836503a1008e10b82410361001601680d301de001411b802305d1001612c80050566040c018816f01360b94183801b02b204740fa81e1073e0352002c005052e056401e823f0482087201ec159019207d412081e8800b0964231843902de006c0288259003600f403281f505220012032c2730191014608e81ee807b04740f4402d821602040a0802d071e0892016c21f015e07e400d8159019200fc13183d6803b0074193829900d20c9c1304025805a00f2010c02b015d0076006801d064e03f4012805104b20364032806304620bdc148802102ba0e841e283c70482035418183f104260b94098807b0582040c0ed806f054e0e4c047406581b2018c17b801b02ba1ba41e180430d4a074c0ed4025864e03f411280af0532110c14580ab04ae0e840fc8421084e0aac06583f105be0afc05982e708c6099a00ec00d003a0dcc012832480a3018c142402580c60a0a00ec00d003a0a1410a806305f60a2c0eb81ef047e008e03883a30261007600680230cb200740ba816302fe0a2c0eb81eb00fa05c200ec01d022a0a2c23181d703c609b4339823a803b054c19883250516118c0eb843902de108c1f68303003a087c07a824e804700940d58159004609641e4806507820e9402881da804b018c0bf400d8252088c0e4802502aa115c00681ff0dfe0e9c289818f033e068a006c00d031e0e9c0e182f2801b031c31781fd0386003417940c788c611a41e7826905e203c40dd87030ce60ab41f7822907b2144c05280c705e5068e1788079045105560e4802986ca057a012c1c9004a063c01481ff0c6a18bc0aa84570dfe10c401b816708720f3c11e816f01e2093405c827b015a056c0d1850b041a0bc20aac025031e07240aa837f05e505560ee8029804a063c111802905e60dcc22b815b02a900a60e4802908ae070e100824c805305640e4836503aa09ec12c801b01b200fc1e182190c5e09f423482a305e100960e48223004a070c22b86350c5e10e40b780290499055613d828b05e2095c09e808304e605520e1c52302d2002c015824d0452070c0a981a28387) (q (ReplayFast.packedGroup 5 0x56c026803f000e0cac133400783760ab437c832f07b60f641e086c1000e047c11c82530315006617f81f105760b1c33982ae8007008421c816f079e03c4015801900220cbc0ad805b000607ac0fa81f900961bd2001c32f03760ab40a283ed07de0f8c1ec80a50152030c0018171049e0a1c18b805680b707a412180c306a5015631a81ac802700fc0098165023e06ec36083ed060609bc31a80210362144c002403f8022016200ec0210022007417f81f105620b1c1e780bd00f203c4157803f0a260a02028c1e507ee1a5c35086c10706047c0f5404f8172198c105400984120ae418081a502f6078405e81fd023e0024360823507de144c1ec83ff04e90126010832d006a09f41d882ef05a500de0108025064a0552008c011006e02bc0328221027500de010803700ca11a414e4037800201940284011804200dc0b3828b0022019402d8001013a012407d806b0642049402781bf061a0154242406b80420194008805b06aa0daa024c01100ca012201bc0210516004403280010092008414580010442008402d8065051601ac03980e1017200040e58279039a0b6414a815b006e05b417e404f80020884027407380420a2c000801100b601ac1908065086205f404e8049061a015409280fb090901c61e7802080d304ec10c81a880cb0d7c019802100ea0192033c439004101961af805e80b7016c1b0805f801a087c000405d8db6008202dc02101ee07dc1ea800501be0c2408c405180c20622027c0a104f1012611082d0808f0f3c21c80f102de0d4a01cc0390041010e38680218042019a020c2db01f100ee03180ae804f06ec0214025804a014c2898032804b0dcc008803b004a009c000812d02f207ec0044027804a014c0138033002207ac0dd80c300a6050c02086c3085e1abc0c2814902fe0ab435586bc804f009401381990022014c02080290d861abc0238049044a07bc10e81fb0435012608f81530d3a06541f6404784260a1433981da804b00ec00880530466093c11f80b103ea05c4381815307da0f8c18a82d9008e06c4012804f047500960a98053047e00440fa870307de0f64012823100821b0c1b1824300ba08d2023c15300a608fc00881f50e060fbc1ec80250462010413e8463008e0f3c121809300ba00cc11a80e90389009600881f503760104127805309921abc05c823b04a2009436383fe80770434000805300750046014804100221962023c03507f6065a020c04100a60192020c067069600ee10f800c806f02dc1cd4021843e017a000c021006600040c58047015e098412f803700f50086130806702da01ea000c041051a098401d80fd01a2) (ReplayFast.packedGroup 4 0x4c1b0835f07aa049407880090032078c12b812a803300640dd8023040d007e008801e8017008400380110302097c289800b02f207ac016831d065e056c0238054804707cc028400b8042001c008800b003a10e402c401d865e05bc37a86a100021084048400b80be0084003816500220d841af83d507ba1b6c078800b009e00241ce80fb066e03142104007804200741af86db05a208641624003806e110c01b80050036000c0088007003f07ac00c8174800f00dc002801b000e008400180430022055c00f826d03c603f40d382ad03f6094c18b86db033a09cc10a401f8042055c021801104ae0c7c00c81f903be07a40fd83170db6067413981ee8033032c00c4007806e001400d80030046001a001c0210086000c3594007800e084411283610169001e002801f062e001c07d401f803e009c21283e30859009e0ab87088037006c010802702760da4171803701ca00c4021826b05ea0bec196800502c610e40b780990de9009e0108037000a058c17a8219035210e40b786f50406035a002c00501ca001400d8021006e001400882e900620bd417d804304d609cc0dd815b065e0f3c21c81bd02de061c21e84cf0115001601083a702da001200cc15b004d001e1af82248007008400583dd0056004400c802100160f7400182970056))) (q (ReplayFast.packedGroup 3 0x2001c0030029007e0ec8020803b00e4083401b83da008200cc02100060c9a00bc00305ba0082009c0030531004601c8244801700e400b400984fa0082003c0350041001612e80048007000c0af4005804200e413e81d9036e10e41e7809300d9000e1b280030886001c00280430402099a002c0050665001e001800903ba085c0048007000a0632004c4430006080403780078042002415680450006110c12d800b0db6080408d83cf001a00cc07882250092057405a80c10612001c127400b80ba017a004c011007a0bc2003c0e70129001603080038042004401b80050036000c003800b003e082c0b2801d0872) (q (ReplayFast.packedGroup 2 0x3c416b826b076209cc16a80410839001600f8139002a0024003801b00e2019c029825d0126004400e808706820d1400b8135059e0b2c007813700ee00bc0054003800a01a2000c0190886000402180028043018c009c0190025005600a80190042008c015822e804700ec00940218086049c01940158032) (ReplayFast.packedGroup 1 0x600a40004003800200940108053001a0ce4001800505ca007c150836305c6014c17d801300e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13047 : (runProg 5 (evenMask 217) (s13047,get4 s13047 0) p13047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h36 h68 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u36 (R u8 (R u4 Z148 4) 8) 36)
  have u12 := (R u36 (R u8 (R u4 Z159 4) 8) 36)
  have u20 := (R u36 (R u8 (R u4 Z160 4) 8) 36)
  have u72 := (R u8 Z353 8)
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s13047 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u101 (R u65 Z1703 65) 101),Z3635,(R (R Z7539 u104 104) u108 108)⟩,⟨(R Z485 u12 12),(R u101 Z2000 101),Z5691,(R Z7809 u104 104)⟩,⟨Z758,Z2455,(R Z6995 u98 98),Z758⟩,⟨Z1201,(R u121 Z2944 121),(R Z7252 u98 98),Z1201⟩⟩,⟨⟨(R u1 Z40 1),(R u36 (R u4 Z1834 4) 36),Z3810,(R (R Z7660 u104 104) u108 108)⟩,⟨(R Z639 u5 5),Z2170,(R Z6254 u98 98),(R Z639 u5 5)⟩,⟨(R Z878 u85 85),(R Z2593 u98 98),(R Z7015 u104 104),(R Z878 u85 85)⟩,⟨(R u91 Z1381 91),(R u30 Z3178 30),(R Z7335 u104 104),(R u91 Z1381 91)⟩⟩,⟨⟨Z293,(R u101 Z1895 101),(R Z4906 u12 12),(R (R Z7744 u98 98) u104 104)⟩,⟨Z676,Z2354,(R Z6558 u98 98),Z676⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u120 Z2780 120),(R Z7111 u108 108),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u30 Z1501 30),Z3326,(R Z7376 u104 104),(R u30 Z1501 30)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),(R u101 Z1941 101),Z5431,(R Z7773 u104 104)⟩,⟨Z702,Z2433,Z6892,Z702⟩,⟨(R u30 Z1109 30),(R u120 Z2894 120),(R Z7148 u104 104),(R u30 Z1109 30)⟩,⟨(R u30 Z1519 30),Z3488,(R Z7465 u104 104),(R u30 Z1519 30)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1813 u100 100),Z3663,(R Z7543 u104 104)⟩,⟨Z507,(R u121 Z2102 121),(R Z6070 u104 104),(R Z7813 u104 104)⟩,⟨Z765,Z2477,(R Z7001 u104 104),Z765⟩,⟨(R u120 Z1234 120),(R u121 Z2982 121),(R (R Z7265 u104 104) u108 108),(R u120 Z1234 120)⟩⟩,⟨⟨(R u1 Z45 1),(R u37 Z1873 37),Z3816,(R Z7664 u104 104)⟩,⟨(R Z644 u5 5),(R u37 Z2278 37),(R Z6370 u104 104),(R Z644 u5 5)⟩,⟨Z908,Z2642,(R Z7045 u104 104),Z908⟩,⟨(R u91 Z1390 91),(R Z3206 u94 94),(R Z7356 u98 98),(R u91 Z1390 91)⟩⟩,⟨⟨(R Z297 u72 72),(R u37 Z1906 37),(R Z4955 u12 12),(R (R Z7748 u98 98) u108 108)⟩,⟨Z680,Z2371,(R Z6608 u104 104),Z680⟩,⟨Z1095,Z2804,Z7115,Z1095⟩,⟨(R u30 Z1505 30),Z3378,(R Z7426 u104 104),(R u30 Z1505 30)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),(R u37 Z1961 37),Z5443,(R (R Z7797 u104 104) u108 108)⟩,⟨Z712,Z2437,(R Z6924 u104 104),Z712⟩,⟨Z1137,(R u120 Z2903 120),(R Z7178 u98 98),Z1137⟩,⟨(R u91 Z1591 91),Z3517,Z7482,(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u36 (R u4 Z1822 4) 36),Z3742,(R (R Z7644 u98 98) u104 104)⟩,⟨(R u91 Z554 91),Z2130,Z6114,Z7836⟩,⟨(R u8 Z797 8),Z2553,Z7007,(R u8 Z797 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z3138 121),(R Z7269 u104 104),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 Z1880 37),Z3824,(R Z7735 u98 98)⟩,⟨Z666,(R u101 Z2311 101),(R Z6454 u98 98),Z666⟩,⟨Z934,(R u37 (R u21 Z2716 21) 37),(R Z7060 u104 104),Z934⟩,⟨(R u91 Z1423 91),Z3219,(R Z7360 u98 98),(R u91 Z1423 91)⟩⟩,⟨⟨(R Z347 u72 72),(R u37 Z1910 37),Z5058,(R Z7756 u98 98)⟩,⟨(R u30 Z687 30),Z2380,(R Z6622 u104 104),(R u30 Z687 30)⟩,⟨(R u21 Z1099 21),(R u120 Z2839 120),(R Z7132 u98 98),(R u21 Z1099 21)⟩,⟨(R u30 Z1509 30),Z3418,(R Z7448 u98 98),(R u30 Z1509 30)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z1971 37),Z5587,(R (R Z7801 u104 104) u108 108)⟩,⟨Z724,Z2443,(R Z6951 u104 104),Z724⟩,⟨(R u21 Z1151 21),(R u121 Z2932 121),(R Z7205 u98 98),(R u21 Z1151 21)⟩,⟨(R u30 Z1621 30),Z3524,(R (R Z7523 u98 98) u104 104),(R u30 Z1621 30)⟩⟩⟩,⟨⟨⟨Z35,(R u36 (R u4 Z1828 4) 36),Z3749,(R Z7649 u98 98)⟩,⟨(R Z614 u108 108),(R (R Z2164 u98 98) u108 108),(R Z6140 u104 104),(R Z614 u108 108)⟩,⟨(R Z827 u72 72),(R Z2588 u98 98),(R Z7011 u104 104),(R Z827 u72 72)⟩,⟨(R u30 Z1324 30),Z3158,(R Z7299 u104 104),(R u30 Z1324 30)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u37 (R Z1888 u5 5) 37),Z3868,(R Z7739 u98 98)⟩,⟨Z671,Z2350,(R (R Z6538 u98 98) u104 104),Z671⟩,⟨(R u91 Z979 91),(R Z2776 u56 56),(R Z7074 u104 104),(R u91 Z979 91)⟩,⟨Z1447,Z3260,(R Z7372 u104 104),Z1447⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),(R u37 Z1914 37),Z5115,(R (R Z7769 u104 104) u108 108)⟩,⟨(R u30 Z691 30),Z2421,Z6710,(R u30 Z691 30)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R u120 Z2886 120),(R Z7137 u104 104),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u30 Z1514 30),Z3446,(R (R Z7461 u104 104) u108 108),(R u30 Z1514 30)⟩⟩,⟨⟨(R Z480 u12 12),(R u101 Z1995 101),Z5606,(R Z7805 u104 104)⟩,⟨Z753,Z2448,Z6978,Z753⟩,⟨Z1182,(R u121 Z2940 121),Z7234,Z1182⟩,⟨(R Z1654 u94 94),Z3601,(R Z7527 u98 98),(R Z1654 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u101 (R u65 Z1704 65) 101),Z3637,(R Z7540 u104 104)⟩,⟨Z492,(R u8 Z2020 8),Z5736,(R Z7810 u104 104)⟩,⟨Z759,Z2464,(R Z6997 u98 98),Z759⟩,⟨(R u8 Z1209 8),(R u121 Z2945 121),(R Z7254 u98 98),(R u8 Z1209 8)⟩⟩,⟨⟨(R u1 Z41 1),(R u36 (R u4 Z1836 4) 36),Z3811,(R Z7661 u104 104)⟩,⟨(R Z640 u5 5),(R Z2219 u108 108),Z6286,(R Z640 u5 5)⟩,⟨Z883,Z2594,Z7037,Z883⟩,⟨(R u91 Z1383 91),Z3192,Z7339,(R u91 Z1383 91)⟩⟩,⟨⟨(R Z294 u72 72),(R u101 Z1896 101),(R Z4908 u12 12),(R (R Z7745 u98 98) u104 104)⟩,⟨(R u30 Z677 30),Z2355,(R Z6562 u98 98),(R u30 Z677 30)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u120 Z2781 120),Z7112,(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u30 Z1502 30),Z3372,(R Z7401 u98 98),(R u30 Z1502 30)⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z1958,Z5432,(R Z7774 u104 104)⟩,⟨Z706,Z2434,(R Z6893 u104 104),Z706⟩,⟨(R u30 Z1110 30),(R u120 Z2896 120),(R Z7149 u104 104),(R u30 Z1110 30)⟩,⟨(R u30 Z1521 30),Z3491,(R Z7467 u104 104),(R u30 Z1521 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1814 u100 100),Z3666,(R Z7544 u104 104)⟩,⟨Z510,(R u121 Z2106 121),(R Z6072 u104 104),(R Z7814 u104 104)⟩,⟨Z768,(R (R Z2483 u104 104) u108 108),Z7003,Z768⟩,⟨(R u120 Z1236 120),(R u121 (R u91 Z3038 91) 121),(R Z7266 u104 104),(R u120 Z1236 120)⟩⟩,⟨⟨(R u65 Z66 65),(R u37 Z1875 37),Z3817,(R Z7665 u104 104)⟩,⟨Z645,(R u37 Z2285 37),Z6382,Z645⟩,⟨(R Z909 u20 20),Z2644,Z7047,(R Z909 u20 20)⟩,⟨(R u91 Z1391 91),(R Z3207 u94 94),(R Z7357 u98 98),(R u91 Z1391 91)⟩⟩,⟨⟨Z298,(R u37 Z1907 37),(R Z4957 u12 12),(R (R Z7750 u98 98) u108 108)⟩,⟨(R u30 Z681 30),Z2376,(R Z6614 u104 104),(R u30 Z681 30)⟩,⟨(R u21 Z1096 21),Z2806,(R Z7128 u98 98),(R u21 Z1096 21)⟩,⟨(R u30 Z1506 30),Z3384,(R Z7444 u98 98),(R u30 Z1506 30)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),(R u37 Z1962 37),Z5447,(R (R Z7798 u104 104) u108 108)⟩,⟨Z715,Z2438,(R Z6936 u98 98),Z715⟩,⟨Z1140,(R u120 (R Z2906 u104 104) 120),(R Z7180 u104 104),Z1140⟩,⟨(R u91 Z1592 91),Z3519,(R Z7502 u98 98),(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u36 Z1823 36),Z3745,(R (R Z7645 u98 98) u108 108)⟩,⟨(R u91 Z557 91),Z2132,Z6122,(R u91 Z557 91)⟩,⟨(R Z800 u12 12),Z2554,Z7008,(R Z800 u12 12)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z3144 121),(R Z7270 u104 104),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1882 37),Z3825,(R Z7736 u98 98)⟩,⟨Z668,(R u101 Z2313 101),(R Z6462 u104 104),Z668⟩,⟨Z935,(R u101 Z2729 101),Z7062,Z935⟩,⟨(R u91 Z1425 91),Z3245,(R Z7362 u104 104),(R u91 Z1425 91)⟩⟩,⟨⟨(R Z348 u72 72),(R u37 Z1911 37),Z5089,(R Z7760 u98 98)⟩,⟨(R u30 Z688 30),Z2406,Z6674,(R u30 Z688 30)⟩,⟨(R u30 (R u21 Z1100 21) 30),(R u120 Z2841 120),(R Z7133 u98 98),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u30 Z1511 30),Z3420,(R Z7450 u98 98),(R u30 Z1511 30)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1972 37),Z5591,(R (R Z7802 u104 104) u108 108)⟩,⟨Z728,Z2444,(R Z6972 u98 98),Z728⟩,⟨(R u21 Z1152 21),(R u121 Z2933 121),(R Z7207 u104 104),(R u21 Z1152 21)⟩,⟨(R u30 Z1622 30),Z3525,(R (R Z7524 u98 98) u108 108),(R u30 Z1622 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u36 Z1829 36),Z3754,(R Z7650 u98 98)⟩,⟨(R (R Z615 u68 68) u108 108),(R (R Z2165 u98 98) u108 108),Z6154,(R (R Z615 u68 68) u108 108)⟩,⟨(R Z828 u72 72),(R Z2590 u98 98),(R Z7012 u104 104),(R Z828 u72 72)⟩,⟨(R Z1354 u94 94),Z3172,(R Z7310 u98 98),(R Z1354 u94 94)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u101 Z1889 101),Z4143,(R (R (R Z7741 u98 98) u104 104) u108 108)⟩,⟨Z672,Z2351,(R (R Z6540 u98 98) u104 104),Z672⟩,⟨(R u91 Z980 91),(R Z2777 u56 56),(R Z7085 u98 98),(R u91 Z980 91)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R u120 Z3304 120),(R Z7373 u104 104),(R u30 (R u21 Z1455 21) 30)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),(R u37 Z1915 37),Z5116,(R Z7770 u104 104)⟩,⟨Z698,Z2429,Z6886,Z698⟩,⟨(R u30 (R u21 Z1104 21) 30),(R u120 Z2889 120),(R (R Z7145 u104 104) u108 108),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u30 Z1515 30),Z3447,(R Z7462 u104 104),(R u30 Z1515 30)⟩⟩,⟨⟨(R Z481 u12 12),(R u101 Z1996 101),Z5636,(R Z7806 u104 104)⟩,⟨Z754,Z2449,(R Z6992 u98 98),Z754⟩,⟨Z1184,(R u121 Z2941 121),(R Z7248 u98 98),Z1184⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3602,(R Z7528 u98 98),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1737,Z3639,(R Z7541 u104 104)⟩,⟨Z497,(R u121 Z2093 121),Z5841,(R Z7811 u104 104)⟩,⟨Z761,Z2465,(R Z6998 u98 98),Z761⟩,⟨(R (R Z1223 u20 20) u56 56),(R u121 Z2978 121),(R Z7255 u98 98),(R (R Z1223 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z42 1),(R u36 (R u4 Z1837 4) 36),Z3813,(R Z7662 u104 104)⟩,⟨(R Z642 u5 5),(R Z2220 u108 108),(R Z6310 u98 98),(R Z642 u5 5)⟩,⟨(R Z904 u20 20),Z2626,Z7041,(R Z904 u20 20)⟩,⟨(R u91 Z1384 91),Z3198,(R Z7353 u98 98),(R u91 Z1384 91)⟩⟩,⟨⟨(R Z295 u72 72),(R u101 Z1904 101),(R Z4953 u12 12),(R (R Z7746 u98 98) u104 104)⟩,⟨Z678,Z2358,(R Z6570 u104 104),Z678⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u120 Z2783 120),Z7113,(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u30 Z1503 30),Z3375,(R Z7403 u104 104),(R u30 Z1503 30)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),(R u37 Z1959 37),Z5436,(R Z7775 u104 104)⟩,⟨Z708,Z2435,(R Z6909 u104 104),Z708⟩,⟨(R u30 Z1113 30),(R u120 Z2898 120),(R Z7150 u104 104),(R u30 Z1113 30)⟩,⟨(R u30 Z1524 30),Z3495,Z7474,(R u30 Z1524 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1817,Z3668,(R Z7545 u104 104)⟩,⟨(R u91 Z544 91),Z2117,Z6086,(R Z7815 u104 104)⟩,⟨Z777,(R Z2485 u104 104),Z7004,Z777⟩,⟨(R u120 Z1242 120),(R u121 (R u91 Z3040 91) 121),(R Z7267 u104 104),(R u120 Z1242 120)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 Z1876 37),Z3822,(R (R Z7733 u98 98) u104 104)⟩,⟨Z647,(R u37 Z2291 37),Z6394,Z647⟩,⟨Z930,(R u37 Z2703 37),Z7056,Z930⟩,⟨(R u91 Z1393 91),(R Z3208 u94 94),(R Z7358 u98 98),(R u91 Z1393 91)⟩⟩,⟨⟨Z300,(R u37 Z1908 37),(R Z4964 u12 12),(R (R Z7751 u98 98) u108 108)⟩,⟨(R u30 Z683 30),Z2377,(R Z6618 u104 104),(R u30 Z683 30)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z2829 u56 56),(R (R Z7129 u98 98) u104 104),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u30 Z1507 30),Z3412,(R (R Z7445 u98 98) u104 104),(R u30 Z1507 30)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),(R u37 Z1969 37),Z5452,(R (R Z7799 u104 104) u108 108)⟩,⟨(R Z720 u94 94),Z2439,Z6937,(R Z720 u94 94)⟩,⟨(R (R Z1143 u85 85) u94 94),(R u120 (R Z2911 u104 104) 120),(R Z7192 u98 98),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u91 Z1596 91),Z3521,(R Z7504 u104 104),(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u36 (R u4 Z1825 4) 36),Z3746,(R Z7646 u98 98)⟩,⟨Z603,Z2135,(R Z6130 u98 98),Z603⟩,⟨Z807,Z2557,(R (R Z7009 u104 104) u108 108),Z807⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z3149 121),(R Z7271 u104 104),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1883 37),Z3854,(R Z7737 u98 98)⟩,⟨Z669,(R u101 Z2317 101),(R Z6534 u98 98),Z669⟩,⟨(R u91 Z967 91),Z2753,Z7070,(R u91 Z967 91)⟩,⟨(R u91 Z1426 91),Z3251,(R (R Z7370 u104 104) u108 108),(R u91 Z1426 91)⟩⟩,⟨⟨(R Z349 u72 72),(R u37 Z1912 37),Z5090,(R Z7761 u98 98)⟩,⟨Z689,Z2407,Z6694,Z689⟩,⟨(R u21 Z1101 21),Z2845,(R Z7134 u98 98),(R u21 Z1101 21)⟩,⟨(R u30 Z1512 30),Z3441,(R Z7451 u98 98),(R u30 Z1512 30)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1973 37),Z5596,(R Z7803 u104 104)⟩,⟨Z739,Z2445,Z6973,Z739⟩,⟨(R u21 Z1164 21),(R u121 Z2934 121),(R Z7228 u98 98),(R u21 Z1164 21)⟩,⟨Z1649,Z3546,(R Z7525 u98 98),Z1649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u36 (R u4 Z1831 4) 36),Z3755,(R Z7652 u104 104)⟩,⟨(R (R Z617 u68 68) u108 108),(R (R Z2167 u98 98) u108 108),Z6162,(R (R Z617 u68 68) u108 108)⟩,⟨(R Z829 u72 72),(R Z2591 u98 98),(R Z7013 u104 104),(R Z829 u72 72)⟩,⟨(R Z1358 u94 94),(R u30 Z3173 30),(R Z7312 u104 104),(R Z1358 u94 94)⟩⟩,⟨⟨Z247,(R u101 Z1891 101),Z4323,(R (R Z7742 u98 98) u104 104)⟩,⟨(R u30 Z674 30),Z2352,(R Z6546 u98 98),(R u30 Z674 30)⟩,⟨Z1026,Z2778,(R Z7108 u98 98),Z1026⟩,⟨(R (R Z1494 u85 85) u94 94),Z3321,(R Z7374 u104 104),(R (R Z1494 u85 85) u94 94)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),(R u101 Z1939 101),Z5127,(R Z7771 u104 104)⟩,⟨Z699,Z2431,Z6889,Z699⟩,⟨(R u21 Z1105 21),(R u120 Z2890 120),(R Z7146 u104 104),(R u21 Z1105 21)⟩,⟨(R u30 Z1517 30),Z3449,(R Z7463 u104 104),(R u30 Z1517 30)⟩⟩,⟨⟨(R Z482 u12 12),(R u101 Z1997 101),Z5656,(R Z7807 u104 104)⟩,⟨Z755,Z2450,(R (R Z6993 u98 98) u104 104),Z755⟩,⟨Z1194,(R u121 Z2942 121),(R (R Z7249 u98 98) u104 104),Z1194⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3603,(R Z7529 u98 98),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1765,Z3661,(R Z7542 u104 104)⟩,⟨Z504,(R u121 Z2100 121),(R Z6062 u98 98),(R Z7812 u104 104)⟩,⟨Z764,Z2471,(R Z6999 u98 98),Z764⟩,⟨(R u120 Z1231 120),(R u121 Z2979 121),(R Z7257 u104 104),(R u120 Z1231 120)⟩⟩,⟨⟨(R u1 Z43 1),(R u36 (R u4 Z1838 4) 36),Z3814,(R Z7663 u104 104)⟩,⟨(R Z643 u5 5),Z2276,(R Z6362 u98 98),(R Z643 u5 5)⟩,⟨(R Z906 u20 20),Z2630,(R Z7043 u98 98),(R Z906 u20 20)⟩,⟨(R u91 Z1388 91),Z3201,(R (R Z7354 u98 98) u104 104),(R u91 Z1388 91)⟩⟩,⟨⟨(R Z296 u72 72),Z1905,(R Z4954 u12 12),(R (R Z7747 u98 98) u104 104)⟩,⟨(R u30 Z679 30),Z2365,(R Z6606 u104 104),(R u30 Z679 30)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u120 Z2793 120),Z7114,(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u30 Z1504 30),Z3376,(R Z7424 u98 98),(R u30 Z1504 30)⟩⟩,⟨⟨(R u8 Z369 8),(R u37 Z1960 37),Z5441,Z7789⟩,⟨Z710,Z2436,(R Z6922 u98 98),Z710⟩,⟨Z1133,(R u120 Z2900 120),(R Z7151 u104 104),Z1133⟩,⟨(R u91 Z1590 91),Z3496,Z7478,(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u36 Z1819 36),Z3670,(R Z7643 u98 98)⟩,⟨(R u91 Z550 91),Z2128,Z6094,(R Z7816 u104 104)⟩,⟨(R u8 Z786 8),(R u121 Z2525 121),Z7006,(R u8 Z786 8)⟩,⟨(R Z1248 u72 72),(R u121 (R u91 Z3041 91) 121),(R Z7268 u104 104),(R Z1248 u72 72)⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),(R u37 Z1879 37),Z3823,(R (R Z7734 u98 98) u108 108)⟩,⟨Z665,(R u101 Z2304 101),Z6398,Z665⟩,⟨Z931,(R u37 (R u21 Z2710 21) 37),(R Z7058 u98 98),Z931⟩,⟨(R u91 Z1421 91),(R Z3210 u94 94),(R Z7359 u98 98),(R u91 Z1421 91)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u37 Z1909 37),(R Z5022 u12 12),(R Z7754 u98 98)⟩,⟨Z684,Z2379,(R Z6620 u104 104),Z684⟩,⟨(R u21 Z1098 21),(R Z2830 u56 56),(R Z7131 u98 98),(R u21 Z1098 21)⟩,⟨(R u30 Z1508 30),Z3415,(R Z7447 u98 98),(R u30 Z1508 30)⟩⟩,⟨⟨Z406,(R u37 Z1970 37),Z5462,(R (R Z7800 u104 104) u108 108)⟩,⟨(R Z722 u94 94),Z2441,(R Z6938 u104 104),(R Z722 u94 94)⟩,⟨Z1148,(R u121 Z2931 121),(R Z7194 u104 104),Z1148⟩,⟨Z1606,Z3522,(R Z7522 u98 98),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u36 (R u4 Z1827 4) 36),Z3747,(R Z7647 u98 98)⟩,⟨(R (R Z613 u68 68) u108 108),Z2150,(R Z6138 u104 104),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z825 u72 72),Z2560,(R Z7010 u104 104),(R Z825 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z3150 121),(R Z7297 u98 98),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u37 Z1885 37),Z3866,(R Z7738 u98 98)⟩,⟨Z670,Z2329,(R Z6536 u98 98),Z670⟩,⟨(R u91 Z973 91),(R Z2775 u56 56),(R Z7072 u98 98),(R u91 Z973 91)⟩,⟨(R u91 Z1428 91),Z3257,(R Z7371 u104 104),(R u91 Z1428 91)⟩⟩,⟨⟨(R Z350 u72 72),(R u37 Z1913 37),Z5091,(R Z7766 u98 98)⟩,⟨(R u30 Z690 30),Z2415,Z6698,(R u30 Z690 30)⟩,⟨(R u21 Z1102 21),Z2858,(R Z7135 u98 98),(R u21 Z1102 21)⟩,⟨(R u30 Z1513 30),Z3445,(R Z7453 u104 104),(R u30 Z1513 30)⟩⟩,⟨⟨Z455,(R u37 Z1974 37),Z5601,(R Z7804 u104 104)⟩,⟨Z752,Z2446,(R Z6974 u104 104),Z752⟩,⟨Z1180,(R u121 Z2939 121),(R Z7230 u104 104),Z1180⟩,⟨Z1652,Z3598,(R Z7526 u98 98),Z1652⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u36 (R u4 Z1833 4) 36),Z3756,(R Z7653 u108 108)⟩,⟨Z618,(R (R Z2169 u98 98) u108 108),(R Z6194 u98 98),Z618⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2592 u98 98),(R Z7014 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1380 91),(R u30 Z3174 30),(R Z7333 u98 98),(R u91 Z1380 91)⟩⟩,⟨⟨(R Z272 u5 5),(R u101 Z1892 101),Z4343,(R (R Z7743 u98 98) u104 104)⟩,⟨Z675,Z2353,(R Z6554 u98 98),Z675⟩,⟨Z1028,(R Z2779 u56 56),(R Z7110 u104 104),Z1028⟩,⟨(R (R Z1495 u85 85) u94 94),Z3325,(R Z7375 u104 104),(R (R Z1495 u85 85) u94 94)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),(R u101 Z1940 101),(R Z5340 u20 20),(R Z7772 u104 104)⟩,⟨Z701,Z2432,(R Z6891 u98 98),Z701⟩,⟨(R u30 Z1106 30),(R u120 Z2892 120),(R Z7147 u104 104),(R u30 Z1106 30)⟩,⟨(R u30 Z1518 30),Z3471,(R Z7464 u104 104),(R u30 Z1518 30)⟩⟩,⟨⟨Z484,(R u101 Z1999 101),Z5661,(R Z7808 u104 104)⟩,⟨Z757,Z2451,(R (R Z6994 u98 98) u108 108),Z757⟩,⟨(R Z1196 u85 85),(R u121 Z2943 121),(R Z7251 u98 98),(R Z1196 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3613,(R Z7531 u104 104),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13047 ok13047)
