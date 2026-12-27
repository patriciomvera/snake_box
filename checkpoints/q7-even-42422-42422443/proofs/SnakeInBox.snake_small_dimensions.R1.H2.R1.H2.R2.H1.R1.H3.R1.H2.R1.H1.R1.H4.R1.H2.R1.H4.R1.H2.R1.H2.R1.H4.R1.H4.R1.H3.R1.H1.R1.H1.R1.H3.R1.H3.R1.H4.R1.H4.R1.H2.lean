import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s29378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 7895918118056491204636) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 1144052857240010876) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835670185) (lf 127554087092256) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 9371954881531346681884) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 417804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 111830139851395718072385586)) (node (node (lf 10268893319) (lf 963857191340261406) (lf 10268893319) (lf 10268893319)) (node (lf 62125695688745) (lf 9150611973642008690728) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 15972810803) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658067517)) (node (node (lf 88521357582479) (lf 1080981567977685078) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023609) (lf 900825490670485556) (lf 2023609) (lf 2023609)) (node (lf 141302345490593) (lf 1044931877552914444) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171700928))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 6420241642551826022428) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 9150593984532266614870) (lf 4362592303) (lf 4362592303)) (node (lf 1639378441600843876) (lf 103365904662576) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 81605370723245044522893318) (lf 83572547936280) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483657890) (lf 8264898036627138740254) (lf 12483657890) (lf 12483657890)) (node (lf 126458200129735) (lf 16577052686) (lf 126458200129735) (lf 126458200129735)) (lf 9224480056518695862450)) (node (node (lf 10805780617) (lf 1080956279210246184) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783057) (lf 7084387488397454164012) (lf 106114751783057) (lf 106114751783057)) (node (lf 778331) (lf 1071984266676387944) (lf 778331) (lf 778331)) (lf 141304358985967)) (node (node (lf 8191210140077751713934) (lf 1117024658647875696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120705081) (lf 9298276008120105762874) (lf 8120705081) (lf 8120705081)) (node (lf 134155989721314) (lf 1153043558988234764) (lf 134155989721314) (lf 134155989721314)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3277151) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 8855220867485170778140) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 9150621013826612281444) (lf 12819226783) (lf 12819226783)) (node (lf 132507192058031) (lf 127558247841886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715081) (lf 1135039055815114819) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063621130) (lf 1112497970349654048) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980549813)) (node (node (lf 102265185853586) (lf 837768496401563700) (lf 102265185853586) (lf 102265185853586)) (node (lf 8855301943827497287824) (lf 8412670155297269645356) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 69825498701911) (lf 108860778528776) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808625)) (node (node (lf 88521357631641) (lf 7084324427007554584600) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124558541550665754) (lf 9371954901322555981888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407143297191) (lf 122055320911886) (lf 131407143297191) (lf 131407143297191)) (lf 3326235))) (node (node (node (lf 9740061028098481635332) (lf 3162479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 1008916278163537948) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691421857) (lf 12013600776) (lf 106115691421857) (lf 106115691421857)) (lf 7584161841)) (node (node (lf 12147990681) (lf 783712106733486108) (lf 12147990681) (lf 12147990681)) (node (lf 105015240155279) (lf 1008916278968844328) (lf 105015240155279) (lf 105015240155279)) (node (lf 16175079569) (lf 12617932860) (lf 16175079569) (lf 16175079569)) (lf 136905641238713)) (node (node (lf 103364831715482) (lf 1144019868133081152) (lf 103364831715482) (lf 103364831715482)) (node (lf 12416622757) (lf 9150620983040286703660) (lf 12416622757) (lf 12416622757)) (node (lf 139653010940062) (lf 738678302235164684) (lf 139653010940062) (lf 139653010940062)) (lf 116061638510497148659695712)) (node (node (lf 7084274890716363292816) (lf 9150539907251877609496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 1144031966519083094) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 122056126218266) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457327)))) (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608610) (lf 6346436651858344083484) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472877) (lf 8855446078252865290324) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150634525732254580904) (lf 9445624766435030515744) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 6789194545579406164104) (lf 9298185919634883772444) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602263833815416992) (lf 108863664209932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2007251)) (node (node (lf 10671546503) (lf 1134993977180651550) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446957) (lf 9371981909726180720680) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885333) (lf 17180917811) (lf 8120885333) (lf 8120885333)) (lf 141304224768189)) (node (node (lf 122608365609119) (lf 1026943870007279712) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564839) (lf 8412724202890844700724) (lf 1564839) (lf 1564839)) (node (lf 6913040483) (lf 1044938474622779404) (lf 6913040483) (lf 6913040483)) (lf 9482761497348356702400))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 7822194192156302082076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 8855464099248444571744) (lf 4228341791) (lf 4228341791)) (node (lf 1639378441600794668) (lf 130853695766576) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 783713206245908614) (lf 131951059927107) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3288703013) (lf 900825489194090526) (lf 3288703013) (lf 3288703013)) (node (lf 126458200121478) (lf 1112492472388780058) (lf 126458200121478) (lf 126458200121478)) (lf 8121131093)) (node (node (lf 828750302635278472) (lf 864785696119324716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030833321) (lf 900825490133614636) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 999873890375270408) (lf 6376087579) (lf 6376087579)) (lf 140204578824415)) (node (node (lf 53328528793629) (lf 1144050654458658936) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416622761) (lf 1008916280579457088) (lf 12416622761) (lf 12416622761)) (node (lf 134155788370084) (lf 6493947546356924235790) (lf 134155788370084) (lf 134155788370084)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 7822257242551085383708) (lf 15503581351) (lf 15503581351)) (node (lf 35738356162593) (lf 9298240002412830916708) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957436235950) (lf 140753058660456) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 756688309945958424) (lf 1204243) (lf 1204243)) (node (lf 61027123601455) (lf 8412490009113151242280) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 1112519960582537248) (lf 7449862223) (lf 7449862223)) (lf 9298276040562678857908)) (node (node (lf 2214830107) (lf 1135006071808557108) (lf 2214830107) (lf 2214830107)) (node (lf 417827) (lf 9371900847131911159852) (lf 417827) (lf 417827)) (node (lf 69825364418591) (lf 140746616209416) (lf 69825364418591) (lf 69825364418591)) (lf 70927023743041)) (node (node (lf 106113677910169) (lf 8264916047727113371672) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845873339) (lf 9372026958916594040896) (lf 16845873339) (lf 16845873339)) (node (lf 9076870067985174806694) (lf 8560289127390813863950) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553))) (node (node (node (lf 92918464454791) (lf 3309935) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824421) (lf 1135017067730141212) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 1044933528968298504) (lf 141300197744801) (lf 141300197744801)) (lf 141303419363561)) (node (node (lf 14295670937) (lf 963856091828633628) (lf 14295670937) (lf 14295670937)) (node (lf 16040452263) (lf 1117002670025932840) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1112516663926652988) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664)) (node (node (lf 18144022421519) (lf 126457260146790) (lf 18144022421519) (lf 18144022421519)) (node (lf 16443154597) (lf 9297996778346138517550) (lf 16443154597) (lf 16443154597)) (node (lf 794719) (lf 1044923081459761164) (lf 794719) (lf 794719)) (lf 141304359002337)) (node (node (lf 8265006124671624741008) (lf 9150548914451132366872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95507501207548606221221916) (lf 1135030264822464608) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136904835916005) (lf 8781541976481743814682) (lf 136904835916005) (lf 136904835916005)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 900812294920142876) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905906333) (lf 9298194957620464107604) (lf 139100905906333) (lf 139100905906333)) (node (lf 876643) (lf 6936768495413189017636) (lf 876643) (lf 876643))) (node (node (lf 1206988890263601156) (lf 3383707) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8560118009301034123400) (lf 9298194926834138529820) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 130853897093132) (lf 1630279) (lf 1630279)) (lf 2023635)) (node (node (lf 1253401) (lf 810740301567524904) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 8264925065921484406828) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120885273) (lf 1044943977214443590) (lf 8120885273) (lf 8120885273)) (lf 140754468946108)) (node (node (lf 122608365592731) (lf 1135030261064368224) (lf 122608365592731) (lf 122608365592731)) (node (lf 2023591) (lf 1080973874214862906) (lf 2023591) (lf 2023591)) (node (lf 126459139874978) (lf 15570108428) (lf 126459139874978) (lf 126459139874978)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 8486276978811053899804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 9150621011627589025888) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574767) (lf 127555966140476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95668115988614) (lf 138551887888451) (lf 95668115988614) (lf 95668115988614)) (node (lf 4094009381) (lf 1080973872335814686) (lf 4094009381) (lf 4094009381)) (node (lf 15638012041) (lf 1044933530176258074) (lf 15638012041) (lf 15638012041)) (lf 7852564533)) (node (node (lf 85232590957989897477251082) (lf 1026915282704957484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751733905) (lf 1008916279237279788) (lf 106114751733905) (lf 106114751733905)) (node (lf 8389402653) (lf 6936669400828223897608) (lf 8389402653) (lf 8389402653)) (lf 9445881521099733975230)) (node (node (lf 35736342732825) (lf 7084252369413516525592) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526425) (lf 1117002671636545600) (lf 12953526425) (lf 12953526425)) (node (lf 108203214782563847118798886) (lf 8191075022739054264334) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 9150422815860589019164) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567457) (lf 9298276037806919712880) (lf 70922862567457) (lf 70922862567457)) (lf 1974385)) (node (node (lf 1269907) (lf 109961364504600) (lf 1269907) (lf 1269907)) (node (lf 11142328850567662002214) (lf 900815594260381736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1974473) (lf 11006828580) (lf 1974473) (lf 1974473)) (lf 2040055)) (node (node (lf 33537319477261) (lf 1135009370343440442) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466531) (lf 8855446056262632734764) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 738675003700232204) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590849)) (node (node (lf 88521223381137) (lf 8265006119719660945432) (lf 88521223381137) (lf 88521223381137)) (node (lf 9224227824150620029082) (lf 1008922878186094676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273498665) (lf 87971265249306) (lf 57731273498665) (lf 57731273498665)) (lf 3326241))) (node (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 9150539909450900865052) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557105825) (lf 98415820259340) (lf 106115557105825) (lf 106115557105825)) (lf 141303419363505)) (node (node (lf 954862087519273106) (lf 1116978479159509020) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131403384938639) (lf 8855392010868080934952) (lf 131403384938639) (lf 131403384938639)) (node (lf 958549) (lf 14898937907) (lf 958549) (lf 958549)) (lf 8389615675)) (node (node (lf 52231030448159) (lf 963886878154211412) (lf 52231030448159) (lf 52231030448159)) (node (lf 466967) (lf 1026930677881012270) (lf 466967) (lf 466967)) (node (lf 6510338081) (lf 846766893925957644) (lf 6510338081) (lf 6510338081)) (lf 141304358772929)) (node (node (lf 6644080675) (lf 9298167903037351002136) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187765) (lf 1117018065336205412) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835915945) (lf 90170691190816) (lf 136904835915945) (lf 136904835915945)) (lf 3424565)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 8486258964412544385052) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 9298276022413756923988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8389533797) (lf 122056797306916) (lf 8389533797) (lf 8389533797))) (node (node (lf 9961448981879698046982) (lf 3178881) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550791331) (lf 9298275991627431346204) (lf 12550791331) (lf 12550791331)) (node (lf 98531217821735768159698950) (lf 846775145766289422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056371)) (node (node (lf 3825410057) (lf 963862688898400296) (lf 3825410057) (lf 3825410057)) (node (lf 132503030849709) (lf 8264952087519248678956) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967193) (lf 1153030368271532102) (lf 8120967193) (lf 8120967193)) (lf 70927023726687)) (node (node (lf 8191075032088930599054) (lf 1117018061578109028) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3825639449) (lf 9298113878533520130106) (lf 3825639449) (lf 3825639449)) (node (lf 7047258149) (lf 1071965570347876364) (lf 7047258149) (lf 7047258149)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3342685) (lf 1543577607) (lf 1543577607)) (node (lf 6912598055) (lf 9371720694350722990108) (lf 6912598055) (lf 6912598055)) (node (lf 17114341567) (lf 9298276029010826690656) (lf 17114341567) (lf 17114341567)) (node (lf 110620845065368920025317422) (lf 122059079008326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 97317584773263) (lf 1080987063388209163) (lf 97317584773263) (lf 97317584773263)) (node (lf 12685025453) (lf 8855446048566051340318) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 10737836064) (lf 876623) (lf 876623)) (lf 16712114389)) (node (node (lf 837756402579759250) (lf 1144008873016803372) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7084346957107568115856) (lf 1135017068803883052) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1567320846489042972) (lf 90169080578056) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70927023841401)) (node (node (lf 10625756950164884652056) (lf 900806797093486616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711622809) (lf 8412724209487914467392) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777095) (lf 8191147080333092323342) (lf 131407277777095) (lf 131407277777095)) (lf 3522835))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 8855301932278463594524) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268288241696) (lf 98415417589768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 70926084202601)) (node (node (lf 12147957907) (lf 1116976280136253464) (lf 12147957907) (lf 12147957907)) (node (lf 11879702671) (lf 9297996775047603634216) (lf 11879702671) (lf 11879702671)) (node (lf 1974417) (lf 12013928496) (lf 1974417) (lf 1974417)) (lf 2039929)) (node (node (lf 10805813403) (lf 1008911879311720512) (lf 10805813403) (lf 10805813403)) (node (lf 11363716799950966136882) (lf 8855464070661142249516) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202833862815) (lf 999883785980035084) (lf 140202833862815) (lf 140202833862815)) (lf 70926621089889)) (node (node (lf 123705863938193) (lf 1117002668952191000) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570860085) (lf 1008923977697722454) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 96767358402586) (lf 66528037642341) (lf 66528037642341)) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 3539315) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 8412724189696705167388) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 135800423710732) (lf 141300197695665) (lf 141300197695665)) (lf 16175145137)) (node (node (lf 2080579607) (lf 774706006990356510) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 9150593959243499175976) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 15570108467) (lf 122609976631495) (lf 122609976631495)) (lf 17114816699)) (node (node (lf 88521357615255) (lf 1117009265485086804) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515699) (lf 1135017068938100782) (lf 1515699) (lf 1515699)) (node (lf 8657838113) (lf 1071946878649925644) (lf 8657838113) (lf 8657838113)) (lf 141303956250817)) (node (node (lf 1368227) (lf 9372026936926361485336) (lf 1368227) (lf 1368227)) (node (lf 139100906021045) (lf 1135039060915486832) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835899593) (lf 8560136014899087638560) (lf 136904835899593) (lf 136904835899593)) (lf 3473719))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 8264852999531353325596) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 8265105231896812109908) (lf 106115557138589) (lf 106115557138589)) (node (lf 9150666052579048063176) (lf 130852622024736) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 8486529180390187106332) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545760) (lf 1466380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023669)) (node (node (lf 14429659287) (lf 1008893187614048286) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446959) (lf 8855473075661373751336) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553853078) (lf 15973376110) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067517)) (node (node (lf 122606352326807) (lf 1117010364996714582) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564851) (lf 1080973873812209716) (lf 1564851) (lf 1564851)) (node (lf 17248821409) (lf 1153018270220419084) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171569856))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 6862963500321660567580) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 9372026971011221946454) (lf 4362592287) (lf 4362592287)) (node (lf 1639371844128374828) (lf 108863462883376) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 87420906365063) (lf 85771571191836) (lf 87420906365063) (lf 87420906365063)) (node (lf 12483674274) (lf 900814494077648926) (lf 12483674274) (lf 12483674274)) (node (lf 117661167575174) (lf 1044933529370951694) (lf 117661167575174) (lf 117661167575174)) (lf 2007157)) (node (node (lf 12416458905) (lf 1116985076229275688) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607919) (lf 7822257251347178405932) (lf 132504104607919) (lf 132504104607919)) (node (lf 745555) (lf 1153049059969204328) (lf 745555) (lf 745555)) (lf 141304358887647)) (node (node (lf 1318945) (lf 1135039057157390448) (lf 1318945) (lf 1318945)) (node (lf 3825541145) (lf 9372080998813587701818) (lf 3825541145) (lf 3825541145)) (node (lf 1099005867797004452) (lf 1071984262045827084) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3293535) (lf 4764852231) (lf 4764852231)) (node (lf 11745419427) (lf 9150368772665060474908) (lf 11745419427) (lf 11745419427)) (node (lf 17114325167) (lf 9298194966416557129828) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735727) (lf 130856782774366) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 1135043453861691459) (lf 11879456905) (lf 11879456905)) (node (lf 26941189316623) (lf 900814494748737576) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 1112511164489383968) (lf 6375989319) (lf 6375989319)) (lf 16443547861)) (node (node (lf 1286173) (lf 864790094165835828) (lf 1286173) (lf 1286173)) (node (lf 8855301943827363070096) (lf 8486457131592242069548) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53332690001951) (lf 122054918258696) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609)) (node (node (lf 106113677910173) (lf 900814493674995736) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819341499) (lf 9150620994035402981440) (lf 12819341499) (lf 12819341499)) (node (lf 9076870068535266394278) (lf 127552879132686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440927))) (node (node (node (lf 1188972293469052934) (lf 3211631) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 57728185999369) (lf 1026930676673052700) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744829) (lf 9127780360) (lf 141300197744829) (lf 141300197744829)) (lf 8657969201)) (node (node (lf 14295474329) (lf 864776900026302492) (lf 14295474329) (lf 14295474329)) (node (lf 131404458762415) (lf 1026930677478359080) (lf 131404458762415) (lf 131404458762415)) (node (lf 131956429357200) (lf 12617441340) (lf 131956429357200) (lf 131956429357200)) (lf 141303956185273)) (node (node (lf 1302559) (lf 117661167124566) (lf 1302559) (lf 1302559)) (node (lf 134702591025317) (lf 9298276000423524368428) (lf 134702591025317) (lf 134702591025317)) (node (lf 1144037465621446814) (lf 846764694902669324) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 116061638510497148122693696)) (node (node (lf 8264866511433774596240) (lf 9371900836136794882072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311925) (lf 1026943873765376096) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040680) (lf 127553684439066) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522863)))) (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 6420223628153316507676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 9150593983432754987092) (lf 139101174472861) (lf 139101174472861)) (node (lf 9150666052579047833768) (lf 8781695102167609573408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 122891) (lf 3219847) (lf 122891) (lf 122891)) (node (lf 8560118009301034123428) (lf 9371972895929856196636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 122057803939852) (lf 581699) (lf 581699)) (lf 2007219)) (node (node (lf 14429708439) (lf 1144001176435408926) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446953) (lf 9150666016837537234984) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167513) (lf 17181335680) (lf 5839167513) (lf 5839167513)) (lf 141304224719037)) (node (node (lf 87421577519247) (lf 1035951069262037088) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564823) (lf 8855446060660679245876) (lf 1564823) (lf 1564823)) (node (lf 15504023779) (lf 1071960072789655564) (lf 15504023779) (lf 15504023779)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 7895981168451274506268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 9150612004428334268512) (lf 8523341883) (lf 8523341883)) (node (lf 1957999) (lf 140749300564016) (lf 1957999) (lf 1957999))) (node (node (lf 86871083442310) (lf 1080949679992627228) (lf 86871083442310) (lf 86871083442310)) (node (lf 4094042157) (lf 8265006123018195828766) (lf 4094042157) (lf 4094042157)) (node (lf 15638012103) (lf 12013748250) (lf 15638012103) (lf 15638012103)) (lf 8121131061)) (node (node (lf 1269787) (lf 109962706681900) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 8265006130714777223212) (lf 106114751766673) (lf 106114751766673)) (node (lf 8389402715) (lf 1071931485486940168) (lf 8389402715) (lf 8389402715)) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 1144052853481914492) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416622745) (lf 1026930679088971840) (lf 12416622745) (lf 12416622745)) (node (lf 134155989721252) (lf 6936669404126758780942) (lf 134155989721252) (lf 134155989721252)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 8264979100320919928860) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010401) (lf 9150666050922397696102) (lf 35738222010401) (lf 35738222010401)) (node (lf 139654084812974) (lf 140753461313646) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1812127763) (lf 774702708455473176) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 8486276985408123666472) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 1153019921635999776) (lf 6375989263) (lf 6375989263)) (lf 991351)) (node (node (lf 33537051025421) (lf 864793392700719162) (lf 33537051025421) (lf 33537051025421)) (node (lf 417811) (lf 9150548925446248644652) (lf 417811) (lf 417811)) (node (lf 105785658228184424664186958) (lf 846754799297871884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023611969)) (node (node (lf 123705863954585) (lf 9150359763266782461976) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001394393243) (lf 9298276011418640646208) (lf 138001394393243) (lf 138001394393243)) (node (lf 1908841) (lf 9445777878926756741134) (lf 1908841) (lf 1908841)) (lf 3244321))) (node (node (node (lf 92919001325703) (lf 3408241) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 1144024266984898588) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 1112516660436992008) (lf 106115557171377) (lf 106115557171377)) (lf 16175194345)) (node (node (lf 14295474309) (lf 1008892088102420508) (lf 14295474309) (lf 14295474309)) (node (lf 12819226767) (lf 1135017068535447592) (lf 12819226767) (lf 12819226767)) (node (lf 117661972979858) (lf 13288128563) (lf 117661972979858) (lf 117661972979858)) (lf 1121531563521933496)) (node (node (lf 52229017165847) (lf 131954818285680) (lf 52229017165847) (lf 52229017165847)) (node (lf 9002857885867424759972) (lf 900825490267832366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838175) (lf 1071944679626637324) (lf 8657838175) (lf 8657838175)) (lf 141304359002305)) (node (node (lf 8265006124671490523280) (lf 9371909843336049639448) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899919622172) (lf 1144037464077221984) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108608659625) (lf 8781650062872800903194) (lf 128108608659625) (lf 128108608659625)) (lf 3326257)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 7822176177757792567324) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 9150666041026793046100) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1007723) (lf 96768029491236) (lf 1007723) (lf 1007723))) (node (node (lf 1206988891270258698) (lf 3441023) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8560118009301034107016) (lf 9150666010240467468316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504854511682) (lf 140749501890572) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2023603)) (node (node (lf 18143619768329) (lf 837761899331797032) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333661736) (lf 8412499018511429255212) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967253) (lf 1112516664597741638) (lf 8120967253) (lf 8120967253)) (lf 139105000128700)) (node (node (lf 122606218043535) (lf 1144037460319125600) (lf 122606218043535) (lf 122606218043535)) (node (lf 2023575) (lf 1135017069743407162) (lf 2023575) (lf 2023575)) (node (lf 1876069) (lf 15972810764) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3195229) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 9150666047623862812768) (lf 12953575611) (lf 12953575611)) (node (lf 61030076833839) (lf 130854501072956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520417992841) (lf 1008923970718318603) (lf 88520417992841) (lf 88520417992841)) (node (lf 3020201997) (lf 8855392005370522796062) (lf 3020201997) (lf 3020201997)) (node (lf 127556839325832) (lf 1112516661644951578) (lf 127556839325832) (lf 127556839325832)) (lf 7852433461)) (node (node (lf 85232590957988797898440714) (lf 1080958478233501740) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132504104607913) (lf 1026930677746794540) (lf 132504104607913) (lf 132504104607913)) (node (lf 8389304349) (lf 84671522357256) (lf 8389304349) (lf 8389304349)) (lf 9445881518900173848766)) (node (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711688377) (lf 1135017070146060352) (lf 16711688377) (lf 16711688377)) (node (lf 108203214755541699262988326) (lf 90169483231246) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 9297996768450533867548) (lf 26940786663433) (lf 26940786663433)) (node (lf 35737953509409) (lf 9372063014101892137072) (lf 35737953509409) (lf 35737953509409)) (lf 7584211049)) (node (node (lf 1728659) (lf 963853892805378072) (lf 1728659) (lf 1728659)) (node (lf 11142328850567594819598) (lf 8264925063722461151272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1646737) (lf 16577232932) (lf 1646737) (lf 1646737)) (lf 2089207)) (node (node (lf 2214830093) (lf 109964048859200) (lf 2214830093) (lf 2214830093)) (node (lf 1466515) (lf 9150593961442522431532) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424395685918) (lf 846761396367736844) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889525345)) (node (node (lf 106113677893785) (lf 963880281621315608) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 1080980472224153684) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 8560009910810986151962) (lf 66528037642343) (lf 66528037642343)) (lf 3195173))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 9298113862040845713436) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 98416625664012) (lf 141300197728433) (lf 141300197728433)) (lf 16175194289)) (node (node (lf 954862087250788484) (lf 1134992877669023772) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 131404458745999) (lf 9298113868637915480104) (lf 131404458745999) (lf 131404458745999)) (node (lf 16376307922) (lf 14899634270) (lf 16376307922) (lf 16376307922)) (lf 8523833403)) (node (node (lf 52228882915343) (lf 1008922874427998292) (lf 52228882915343) (lf 52228882915343)) (node (lf 516135) (lf 1035937877135769646) (lf 516135) (lf 516135)) (node (lf 70925010329633) (lf 11006148620) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751809)) (node (node (lf 11208532131) (lf 9371954879332323426328) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 1080990367828803686) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803301) (lf 8781388857392947822624) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 8855193845887406506012) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808193998979228) (lf 9372081013107238862932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7584129069) (lf 127554355527716) (lf 7584129069) (lf 7584129069))) (node (node (lf 9961593097067773902854) (lf 3211649) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 102266259734690) (lf 9372062967922403770396) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023060679) (lf 9529876494) (lf 127008023060679) (lf 127008023060679)) (lf 1859795)) (node (node (lf 10805780631) (lf 1008898685172187176) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783081) (lf 9150395803058917769260) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549291054145634328) (lf 1044957171353976926) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843104918) (lf 1080990364070707302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639541) (lf 8486529196882861523002) (lf 8120639541) (lf 8120639541)) (node (lf 7852564517) (lf 1153030364848504844) (lf 7852564517) (lf 7852564517)) (lf 3227913))) (node (node (node (lf 2617319431) (lf 3162463) (lf 2617319431) (lf 2617319431)) (node (lf 11342766243) (lf 7084333436405832597532) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 9372063005305799114848) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567638062) (lf 127556637229126) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715087) (lf 1080987063388209219) (lf 10805715087) (lf 10805715087)) (node (lf 12684992677) (lf 9371954882630858309662) (lf 12684992677) (lf 12684992677)) (node (lf 745539) (lf 12013797408) (lf 745539) (lf 745539)) (lf 16712114357)) (node (node (lf 86871888846994) (lf 864786795630952494) (lf 86871888846994) (lf 86871888846994)) (node (lf 8855301943827497320616) (lf 1144024268058640428) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1567320846086340636) (lf 96766150443016) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70927023841393)) (node (node (lf 10625756967207516225564) (lf 8264852997332330070040) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9150449853405299277976) (lf 8855446067257749012544) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 131407277777063) (lf 8560081961807954444302) (lf 131407277777063) (lf 131407277777063)) (lf 3162395))) (node (node (node (lf 9740061028098481635332) (lf 3260781) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 9150449837458353291292) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788228421268288176160) (lf 806234502379896840) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 62129856913457)) (node (node (lf 14295441555) (lf 711654512695427100) (lf 14295441555) (lf 14295441555)) (node (lf 16040468655) (lf 900825489865179176) (lf 16040468655) (lf 16040468655)) (node (lf 16175079625) (lf 11812134960) (lf 16175079625) (lf 16175079625)) (lf 8658034793)) (node (node (lf 103914654638235) (lf 1080969473349779520) (lf 103914654638235) (lf 103914654638235)) (node (lf 11363716797751741530148) (lf 9150611975841031946284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202699579551) (lf 1044919782924828684) (lf 140202699579551) (lf 140202699579551)) (lf 70926621089857)) (node (node (lf 123708011454621) (lf 1144024266716463128) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064438813) (lf 1035945575461994582) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454227497) (lf 103364428267546) (lf 62129454227497) (lf 62129454227497)) (lf 3375401))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 8855446047466539712540) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695649) (lf 98417296834572) (lf 141300197695649) (lf 141300197695649)) (lf 17248952497)) (node (node (lf 2080563219) (lf 864777999537930270) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622125) (lf 9298167911833444024360) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 15570722920) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 88521357615247) (lf 1135023663994601556) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564857) (lf 1144024268192858158) (lf 1564857) (lf 1564857)) (node (lf 8657838113) (lf 1153011673150554124) (lf 8657838113) (lf 8657838113)) (lf 141303956119745)) (node (node (lf 1859747) (lf 9372062965723380514840) (lf 1859747) (lf 1859747)) (node (lf 103916399599773) (lf 1144046260170244208) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835899561) (lf 8781496943784004911136) (lf 136904835899561) (lf 136904835899561)) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 9150296715071022415900) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 9150548947436481200212) (lf 139101174472885) (lf 139101174472885)) (node (lf 9150666052579048063144) (lf 140748226822176) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767399558) (lf 3473785) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 8855464061865049227292) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595480224) (lf 974860) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2056437)) (node (node (lf 10671546515) (lf 1080950781652107294) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 9150620980841263448104) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 15972884590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024117)) (node (node (lf 105014166282383) (lf 1135024763506229334) (lf 105014166282383) (lf 105014166282383)) (node (lf 1466535) (lf 1144024268595511348) (lf 1466535) (lf 1466535)) (node (lf 140752589668512) (lf 12616957964) (lf 140752589668512) (lf 140752589668512)) (lf 9482770506746634698944))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 7084324429206577840156) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 9372081014206750490710) (lf 8523358271) (lf 8523358271)) (node (lf 1639378441600843820) (lf 122057602613296) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 96216999387271) (lf 105562780491840) (lf 96216999387271) (lf 96216999387271)) (node (lf 1417261) (lf 7895981169550786134046) (lf 1417261) (lf 1417261)) (node (lf 126457260597382) (lf 1112516660839645198) (lf 126457260597382) (lf 126457260597382)) (lf 8389599349)) (node (node (lf 12416393353) (lf 1134999474738790440) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766697) (lf 9150422824656682041388) (lf 106114751766697) (lf 106114751766697)) (node (lf 1007707) (lf 846751500762972168) (lf 1007707) (lf 1007707)) (lf 141304358887615)) (node (node (lf 18144022470681) (lf 1144046256412147824) (lf 18144022470681) (lf 18144022470681)) (node (lf 8120639529) (lf 954873085050912832) (lf 8120639529) (lf 8120639529)) (node (lf 127558718603428) (lf 1153049056546455564) (lf 127558718603428) (lf 127558718603428)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 15503515811) (lf 9297942725255005323292) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 9371981942711529554020) (lf 17114325151) (lf 17114325151)) (node (lf 140203773452463) (lf 140752387571806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879587985) (lf 1144050653250650179) (lf 11879587985) (lf 11879587985)) (node (lf 61026184060967) (lf 7822194198753371848744) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731143) (lf 1044933530578911264) (lf 7449731143) (lf 7449731143)) (lf 16443547829)) (node (node (lf 18143888236557) (lf 109963243552820) (lf 18143888236557) (lf 18143888236557)) (node (lf 434227) (lf 9150539918246993887276) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 127552476479496) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 123705863954589) (lf 7822194189957278826520) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559963) (lf 9150666030031676768320) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076843046387410583718) (lf 130851414065166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490079))) (node (node (node (lf 1188972293469052932) (lf 3260783) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 89464347826477860678582308) (lf 1080973872201596956) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691323553) (lf 16577003528) (lf 106115691323553) (lf 106115691323553)) (lf 70926084153393)) (node (node (lf 12147957893) (lf 109961632940060) (lf 12147957893) (lf 12147957893)) (node (lf 131403519221903) (lf 1035937876733116456) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 16577429564) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284712)) (node (node (lf 18144022454287) (lf 123158725263456) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685058213) (lf 900818893197967406) (lf 12685058213) (lf 12685058213)) (node (lf 139652943757470) (lf 10737680396) (lf 139652943757470) (lf 139652943757470)) (lf 116061638501487749844697152)) (node (node (lf 8265006124671624773784) (lf 8265105198911463276568) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221912093) (lf 1080987069293920352) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605860044840) (lf 130852219371546) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 6862945485923151052828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 9298185950421209350228) (lf 103915996946589) (lf 103915996946589)) (node (lf 9150666052578913616040) (lf 9445777888822361391136) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 8560081976655523119240) (lf 8855473069064303984668) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 680003) (lf 127555362160652) (lf 680003) (lf 680003)) (lf 2056439)) (node (node (lf 14429642887) (lf 774711504548495400) (lf 14429642887) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 9298239969427482083368) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120967255) (lf 17180917879) (lf 8120967255) (lf 8120967255)) (lf 140754468946164)) (node (node (lf 105014032031887) (lf 1080987065535823968) (lf 105014032031887) (lf 105014032031887)) (node (lf 2023615) (lf 900825491073138746) (lf 2023615) (lf 2023615)) (node (lf 15369789603) (lf 13288128524) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3227993) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 8264916049926136627228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 9298185957018279116896) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574823) (lf 108864268189756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95667176464518) (lf 131954818023435) (lf 95667176464518) (lf 95667176464518)) (node (lf 3288702989) (lf 1008916278297755678) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 16577151002) (lf 13490512009) (lf 13490512009)) (lf 8389566517)) (node (node (lf 32437673631771) (lf 954857688666898476) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 8412580083304722071596) (lf 132504104607917) (lf 132504104607917)) (node (lf 8389402709) (lf 1152996279987568648) (lf 8389402709) (lf 8389402709)) (lf 9445881521099734106334)) (node (node (lf 53328528793625) (lf 5829873772398985314328) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622837) (lf 1035937878343729216) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 84671925010446) (lf 1892455) (lf 1892455)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3457383) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 8412553052910864777244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 9298240003512342544486) (lf 35738221944865) (lf 35738221944865)) (node (lf 1144046262788341934) (lf 9445804931310846591046) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10109185075051814371347) (lf 810731505474502680) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 61026049777679) (lf 9150359772062875484200) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 11006271524) (lf 7449731087) (lf 7449731087)) (lf 1040503)) (node (node (lf 1946378253) (lf 1008908580776837178) (lf 1946378253) (lf 1946378253)) (node (lf 1482931) (lf 9298122878036193493036) (lf 1482931) (lf 1482931)) (node (lf 105784551419033653416149022) (lf 9529573388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889590897)) (node (node (lf 106113677910161) (lf 900815593186639896) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325083) (lf 9372062987713613070400) (lf 12819325083) (lf 12819325083)) (node (lf 62129454243941) (lf 6051252716781923729434) (lf 62129454243941) (lf 62129454243941)) (lf 3277089))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 8412670146501176623132) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115557171361) (lf 1071955126732570632) (lf 106115557171361) (lf 106115557171361)) (lf 132507192074417)) (node (node (lf 810733705035399300) (lf 1026906486611935260) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16040583343) (lf 1144024267790204968) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 13289021510) (lf 1744981) (lf 1744981)) (lf 1153058410315186360)) (node (node (lf 34636831121423) (lf 136352864796792) (lf 34636831121423) (lf 34636831121423)) (node (lf 516153) (lf 8265006131814288850990) (lf 516153) (lf 516153)) (node (lf 6510338081) (lf 1153009474127265804) (lf 6510338081) (lf 6510338081)) (lf 141304358969569)) (node (node (lf 1335331) (lf 8855446045267516456984) (lf 1335331) (lf 1335331)) (node (lf 95509714816837451367415836) (lf 1035953272043389028) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132506789404841) (lf 9445804907121590779930) (lf 132506789404841) (lf 132506789404841)) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 8264898035527627112476) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 9298239993616737894484) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8389533803) (lf 103365099356196) (lf 8389533803) (lf 8389533803))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745468579) (lf 9298239962830412316700) (lf 11745468579) (lf 11745468579)) (node (lf 12027664488512300269574) (lf 693632411363393550) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056419)) (node (node (lf 1677910025) (lf 864783497096069160) (lf 1677910025) (lf 1677910025)) (node (lf 97318524526761) (lf 6862999537914772619308) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510256153) (lf 1071965574978715718) (lf 6510256153) (lf 6510256153)) (lf 140754468896956)) (node (node (lf 122608365592719) (lf 1035953268285292644) (lf 122608365592719) (lf 122608365592719)) (node (lf 9076653869361316282518) (lf 1144024268998164538) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7047258211) (lf 17180917772) (lf 7047258211) (lf 7047258211)) (lf 3383707))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 9150359765465805717532) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 9298240000213807661152) (lf 12953575599) (lf 12953575599)) (node (lf 69826438291503) (lf 140750105870396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97316511015049) (lf 1080981565829988363) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094009357) (lf 9298113863140357341214) (lf 4094009357) (lf 4094009357)) (node (lf 647235) (lf 846775146974248992) (lf 647235) (lf 647235)) (lf 16980582645)) (node (node (lf 102815008792731) (lf 1116987275252531244) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030800529) (lf 1080973873275338796) (lf 132503030800529) (lf 132503030800529)) (node (lf 1567320846489043028) (lf 8781343808202534502408) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 9408965512754617893054)) (node (node (lf 53330676293661) (lf 6346391613663047041048) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416524441) (lf 1144024269400817728) (lf 12416524441) (lf 12416524441)) (node (lf 131407277777123) (lf 8191093037137563779086) (lf 131407277777123) (lf 131407277777123)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 900825489059872796) (lf 57727649128487) (lf 57727649128487)) (node (lf 70922862469153) (lf 9372081028500401651824) (lf 70922862469153) (lf 70922862469153)) (lf 8657969263)) (node (node (lf 10403111059) (lf 1008889889079164952) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 9297942731852075089960) (lf 11879702695) (lf 11879702695)) (node (lf 1974497) (lf 1153019921904435236) (lf 1974497) (lf 1974497)) (lf 2023655)) (node (node (lf 4093911069) (lf 954868683783176256) (lf 4093911069) (lf 4093911069)) (node (lf 1482805) (lf 9298167914032467279916) (lf 1482805) (lf 1482805)) (node (lf 140202833862871) (lf 10334978060) (lf 140202833862871) (lf 140202833862871)) (lf 70926889525313)) (node (node (lf 123705863938201) (lf 1008916277895102488) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 1135023667752697940) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129454243881) (lf 6936714446720102334490) (lf 62129454243881) (lf 62129454243881)) (lf 3227941))) (node (node (node (lf 110512261111941) (lf 3391859) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222821) (lf 8265105201110486532124) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728417) (lf 135800021008396) (lf 141300197728417) (lf 141300197728417)) (lf 17248952553)) (node (node (lf 954862087519223940) (lf 1144000076923781148) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8781505959783715618958) (lf 8412724196293774934056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 14899142750) (lf 1761367) (lf 1761367)) (lf 17114833147)) (node (node (lf 86441664369572614550798358) (lf 1035944472192270420) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516119) (lf 1080973873409556526) (lf 516119) (lf 516119)) (node (lf 1056865) (lf 891802890870751244) (lf 1056865) (lf 1056865)) (lf 141304224686273)) (node (node (lf 1351843) (lf 9298185917435860516888) (lf 1351843) (lf 1351843)) (node (lf 139101174472891) (lf 1117019164847833190) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506789388489) (lf 96767761055776) (lf 132506789388489) (lf 132506789388489)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 9150341751067296202780) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 8486511197877514797142) (lf 1564735) (lf 1564735)) (node (lf 8389533741) (lf 130852890460196) (lf 8389533741) (lf 8389533741))) (node (node (lf 9961593105863866925062) (lf 3277185) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11678351522) (lf 9372080982320913285148) (lf 11678351522) (lf 11678351522)) (node (lf 127007083520135) (lf 12013649934) (lf 127007083520135) (lf 127007083520135)) (lf 1859763)) (node (node (lf 10268893321) (lf 1026913083681701928) (lf 10268893321) (lf 10268893321)) (node (lf 97318524493969) (lf 9297969755648862617644) (lf 97318524493969) (lf 97318524493969)) (node (lf 12691900407449786155032) (lf 1071978769118249054) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843104910) (lf 1117019161089736806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362543145) (lf 9298194943326812946490) (lf 4362543145) (lf 4362543145)) (node (lf 128108474425509) (lf 1044957166320730124) (lf 128108474425509) (lf 128108474425509)) (lf 3260681))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (node (lf 11745435815) (lf 900815593455075356) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 9372081019704308629600) (lf 12819325087) (lf 12819325087)) (node (lf 110621361578709332299202606) (lf 130855172161606) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456911) (lf 1135030259721961539) (lf 11879456911) (lf 11879456911)) (node (lf 103915728511141) (lf 9298194927933650157598) (lf 103915728511141) (lf 103915728511141)) (node (lf 876611) (lf 10738393120) (lf 876611) (lf 876611)) (lf 16980549861)) (node (node (lf 102265185861787) (lf 109962840899630) (lf 102265185861787) (lf 102265185861787)) (node (lf 8855234388183685070992) (lf 7896161321232462676012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1567320846488993820) (lf 7305703361494888349704) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70927023841377)) (node (node (lf 10625756967207516225560) (lf 8264898033328603856920) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1531963) (lf 9150593972437638709312) (lf 1531963) (lf 1531963)) (node (lf 128108608413863) (lf 103363622961166) (lf 128108608413863) (lf 128108608413863)) (lf 3195163))) (node (node (node (lf 1188963496369373188) (lf 3309933) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 57727112224777) (lf 9371810766343270563868) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788228420168508112928) (lf 846775145363636232) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 70926084202545)) (node (node (lf 14295474323) (lf 756690508969213980) (lf 14295474323) (lf 14295474323)) (node (lf 97318524477583) (lf 8265006128515753967656) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101141137) (lf 16577331248) (lf 15101141137) (lf 15101141137)) (lf 113643749955258445950943288)) (node (node (lf 12684861595) (lf 1116998270368809024) (lf 12684861595) (lf 12684861595)) (node (lf 103916265447589) (lf 9298185928430976794668) (lf 103916265447589) (lf 103916265447589)) (node (lf 139653010940118) (lf 1071941381091704844) (lf 139653010940118) (lf 139653010940118)) (lf 70926620958785)) (node (node (lf 106113677861009) (lf 7896161310237346398232) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570860077) (lf 1080981571735781462) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500738601) (lf 8560136011600552755226) (lf 66527500738601) (lf 66527500738601)) (lf 3457321))) (node (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 9150593952646429409308) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197630113) (lf 103366105989132) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011731804336)) (node (node (lf 10268893331) (lf 109961767157790) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688749) (lf 8486529186987256873000) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 15570231400) (lf 122609976533143) (lf 122609976533143)) (lf 1024123)) (node (node (lf 105014166282395) (lf 1144030863249358932) (lf 105014166282395) (lf 105014166282395)) (node (lf 1515687) (lf 9298194936729743179822) (lf 1515687) (lf 1515687)) (node (lf 17248821471) (lf 846773490995822604) (lf 17248821471) (lf 17248821471)) (lf 141303419248833)) (node (node (lf 1351717) (lf 9372080980121890029592) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 1135043458961997944) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474212521) (lf 108862389141536) (lf 128108474212521) (lf 128108474212521)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 9371657643955939688476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557073053) (lf 8412724220483030745172) (lf 106115557073053) (lf 106115557073053)) (node (lf 8855486620552901755048) (lf 8781541979780278698016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 9150611967044938924060) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933327044768) (lf 2023436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2007267)) (node (node (lf 14429642899) (lf 1116979578671136798) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 9298194933431208296488) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272597) (lf 16577839214) (lf 6510272597) (lf 6510272597)) (lf 1024061)) (node (node (lf 122606352326799) (lf 1144031962760986710) (lf 122606352326799) (lf 122606352326799)) (node (lf 1466519) (lf 8265105214304626065460) (lf 1466519) (lf 1466519)) (node (lf 1859683) (lf 891816085010481164) (lf 1859683) (lf 1859683)) (lf 9482770504547611443392))) (node (node (node (lf 89070240841860) (lf 3260747) (lf 89070240841860) (lf 89070240841860)) (node (lf 6641602578041397330052) (lf 900814493943431196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 8486529217773582450784) (lf 4228341807) (lf 4228341807)) (node (lf 1639378441198141484) (lf 127555160834096) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 96217938927759) (lf 123154966773827) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941055082509) (lf 9297942726354516951070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789254) (lf 1153019920428040206) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8121131109)) (node (node (lf 101715631349897) (lf 1144006673993547816) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318390276241) (lf 9297996777246626889772) (lf 97318390276241) (lf 97318390276241)) (node (lf 745499) (lf 9126903816) (lf 745499) (lf 745499)) (lf 141304358756543)) (node (node (lf 35736342749213) (lf 1135043455203901560) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526453) (lf 963880284305670208) (lf 12953526453) (lf 12953526453)) (node (lf 1099005867797004452) (lf 1153052355081388044) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3342687) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 900822190524940316) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9150666049822886068324) (lf 1581121) (lf 1581121)) (node (lf 139654084813030) (lf 130857453863016) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 792721505079378056) (lf 702645114417414168) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 34637904994319) (lf 8264916056523206393896) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 1112516662047604768) (lf 5302181903) (lf 5302181903)) (lf 16443416757)) (node (node (lf 33537319477275) (lf 1080962876280012852) (lf 33537319477275) (lf 33537319477275)) (node (lf 483379) (lf 9298113870836938735660) (lf 483379) (lf 483379)) (node (lf 69825364451359) (lf 130851011411976) (lf 69825364451359) (lf 69825364451359)) (lf 70927023743073)) (node (node (lf 88521357598865) (lf 7895981166252251250712) (lf 88521357598865) (lf 88521357598865)) (node (lf 12685107355) (lf 9298239982621621616704) (lf 12685107355) (lf 12685107355)) (node (lf 9076870068535266164902) (lf 140747018862606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178785))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 1117002669220626460) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197744817) (lf 891811141637423112) (lf 141300197744817) (lf 141300197744817)) (lf 13577380161132323209264)) (node (node (lf 14295441541) (lf 954848892573876252) (lf 14295441541) (lf 14295441541)) (node (lf 11745419407) (lf 1080973873006903336) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 891816092325429308) (lf 14295916691) (lf 14295916691)) (lf 9445854497302812360888)) (node (node (lf 52229017165851) (lf 125357748519012) (lf 52229017165851) (lf 52229017165851)) (node (lf 16443220149) (lf 900822191732899886) (lf 16443220149) (lf 16443220149)) (node (lf 1843297) (lf 999887084514967564) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 8265006124671624773776) (lf 8855401009271242670104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570745373) (lf 1117015866312949856) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860028456) (lf 140747824168986) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3440961) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 7084306414808068325404) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971885) (lf 8855473099850629562452) (lf 139100905971885) (lf 139100905971885)) (node (lf 909419) (lf 9445804910420125663264) (lf 909419) (lf 909419))) (node (node (lf 1206980094170578948) (lf 3359103) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8560118005452542083208) (lf 9150620974244193681436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 811075) (lf 135805256138764) (lf 811075) (lf 811075)) (lf 2023651)) (node (node (lf 7895918115861830975622) (lf 783718703803252776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126824) (lf 900815594528817196) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510272537) (lf 17181892736) (lf 6510272537) (lf 6510272537)) (lf 1153060609606975676)) (node (node (lf 122606218076303) (lf 1117015862554853472) (lf 122606218076303) (lf 122606218076303)) (node (lf 1368215) (lf 954873084648259642) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 14898937868) (lf 15504007331) (lf 15504007331)) (lf 3416479))) (node (node (node (lf 1122437) (lf 3277145) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 8412490002516081475612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 8855473106447699329120) (lf 8523341871) (lf 8523341871)) (node (lf 62129856897071) (lf 122058407919676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95668115996815) (lf 131954818023491) (lf 95668115996815) (lf 95668115996815)) (node (lf 33538124849165) (lf 1026930676807270430) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 1112511164086730778) (lf 128106595147913) (lf 128106595147913)) (lf 7852564565)) (node (node (lf 85232590831888008332066826) (lf 1008900884195442732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030833297) (lf 9298023798844391161900) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256157) (lf 78074452492296) (lf 6510256157) (lf 6510256157)) (lf 9445881521099734106302)) (node (node (lf 53330676293663) (lf 6346382606463792283672) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526441) (lf 1080973874617516096) (lf 12953526441) (lf 12953526441)) (node (lf 61029942616135) (lf 87970459942926) (lf 61029942616135) (lf 61029942616135)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 70922862567473) (lf 9298276032309361573990) (lf 70922862567473) (lf 70922862567473)) (lf 139654017630382)) (node (node (lf 1237139) (lf 864774701003046936) (lf 1237139) (lf 1237139)) (node (lf 61027123585039) (lf 9371720700947792756776) (lf 61027123585039) (lf 61027123585039)) (node (lf 1843401) (lf 12013830180) (lf 1843401) (lf 1843401)) (lf 974951)) (node (node (lf 4093878299) (lf 1116994971833925690) (lf 4093878299) (lf 4093878299)) (node (lf 1532083) (lf 8412724198492798189612) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664186910) (lf 720660604922314764) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70926889590881)) (node (node (lf 123708011454623) (lf 900825488791437336) (lf 123708011454623) (lf 123708011454623)) (node (lf 16845856923) (lf 9372081002112122585152) (lf 16845856923) (lf 16845856923)) (node (lf 66527500755045) (lf 6936696432321592819738) (lf 66527500755045) (lf 66527500755045)) (lf 3293473))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 8855392004271011168284) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728441) (lf 1153019920025387016) (lf 141300197728441) (lf 141300197728441)) (lf 17248952559)) (node (node (lf 954848893111255172) (lf 1080949682140479516) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16040452239) (lf 8265096200508301541416) (lf 16040452239) (lf 16040452239)) (node (lf 696403) (lf 16577511494) (lf 696403) (lf 696403)) (lf 8523849851)) (node (node (lf 52229017165839) (lf 138551888052348) (lf 52229017165839) (lf 52229017165839)) (node (lf 466983) (lf 1008916279371497518) (lf 466983) (lf 466983)) (node (lf 8657838175) (lf 792723697592205324) (lf 8657838175) (lf 8657838175)) (lf 141304358969537)) (node (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899516968988) (lf 1080989268317175908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136904835915977) (lf 6936714450018637217824) (lf 136904835915977) (lf 136904835915977)) (lf 3391797)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 8412471988117571960860) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 9372026969911710318676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8389484589) (lf 108862657576996) (lf 8389484589) (lf 8389484589))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 9372026939125384740892) (lf 12550791341) (lf 12550791341)) (node (lf 12027736546106338197510) (lf 1112477078420455438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056403)) (node (node (lf 2214797321) (lf 109962438246440) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783085) (lf 7084360466799689891884) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120868889) (lf 1112519963132674118) (lf 8120868889) (lf 8120868889)) (lf 2089087)) (node (node (lf 7010483411371519295630) (lf 1080989264559079524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362543157) (lf 8855392020763685584954) (lf 4362543157) (lf 4362543157)) (node (lf 6778806309) (lf 1044943972181000204) (lf 6778806309) (lf 6778806309)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (node (lf 6912548903) (lf 9297933718055750565916) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 9372026976508780085344) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567834702) (lf 8781695117560772362300) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9731956873) (lf 1144031961552699403) (lf 9731956873) (lf 9731956873)) (node (lf 11879686309) (lf 8412724190796216795166) (lf 11879686309) (lf 11879686309)) (node (lf 745551) (lf 1112492472791433248) (lf 745551) (lf 745551)) (lf 16712114405)) (node (node (lf 102815008776339) (lf 1135001673762045996) (lf 102815008776339) (lf 102815008776339)) (node (lf 132504104607889) (lf 1117002670294368300) (lf 132504104607889) (lf 132504104607889)) (node (lf 1567305452923551772) (lf 87970057289736) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 2105473)) (node (node (lf 53330676293657) (lf 7084261376612771282968) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622825) (lf 8265105220901695832128) (lf 16711622825) (lf 16711622825)) (node (lf 128108608643271) (lf 96766553096206) (lf 128108608643271) (lf 128108608643271)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 8265006121918684200988) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288241712) (lf 9372081032898448162936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7584210993)) (node (node (lf 10537345171) (lf 1080947483117223960) (lf 10537345171) (lf 10537345171)) (node (lf 12819243183) (lf 900822191330246696) (lf 12819243183) (lf 12819243183)) (node (lf 1843345) (lf 11811577904) (lf 1843345) (lf 1843345)) (lf 2023639)) (node (node (lf 4093878285) (lf 963875883037933632) (lf 4093878285) (lf 4093878285)) (node (lf 93091568025198314593337380) (lf 8486529189186280128556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025162911) (lf 891797393312530444) (lf 123710025162911) (lf 123710025162911)) (lf 70926889394241)) (node (node (lf 106113677893777) (lf 1080973871933161496) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311931) (lf 1144030867007455316) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500754985) (lf 90170288537626) (lf 66527500754985) (lf 66527500754985)) (lf 3309861))) (node (node (node (lf 92919001391241) (lf 3424627) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 9371909845535072895004) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 98417028366348) (lf 106115288670369) (lf 106115288670369)) (lf 141303419314353)) (node (node (lf 954862087519273092) (lf 756691608480841758) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1450033) (lf 8855446054063609479208) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 16577708126) (lf 6376054855) (lf 6376054855)) (lf 16980598971)) (node (node (lf 86441664369572614550765582) (lf 1080980468466057300) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 93696104730989123072213014) (lf 1117002670428586030) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 794657) (lf 999889283538255884) (lf 794657) (lf 794657)) (lf 141304224555201)) (node (node (lf 15235063971) (lf 9298239960631389061144) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665325) (lf 1117024662405972080) (lf 103916399665325) (lf 103916399665325)) (node (lf 132506789388457) (lf 103364830920736) (lf 132506789388457) (lf 132506789388457)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 9297915703657241051164) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 8855446079352376918102) (lf 4362592315) (lf 4362592315)) (node (lf 8389435437) (lf 140748495257636) (lf 8389435437) (lf 8389435437))) (node (node (lf 9961593105864873598986) (lf 3309953) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483674284) (lf 900812295054360606) (lf 12483674284) (lf 12483674284)) (node (lf 127008023044231) (lf 9530433550) (lf 127008023044231) (lf 127008023044231)) (lf 1728691)) (node (node (lf 88520954929289) (lf 1035920282936459304) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849705) (lf 9371756731943835041836) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549304248956272664) (lf 1153057309192093790) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 115457138711701987074490430)) (node (node (lf 8191210140627843072142) (lf 1135033559599251558) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543129) (lf 9298239979323086733370) (lf 4362543129) (lf 4362543129)) (node (lf 134705812644005) (lf 1071978764487606284) (lf 134705812644005) (lf 134705812644005)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3244383) (lf 1543626759) (lf 1543626759)) (node (lf 11342766215) (lf 8412499009715336232988) (lf 11342766215) (lf 11342766215)) (node (lf 17114325179) (lf 8855473108646722584676) (lf 17114325179) (lf 17114325179)) (node (lf 110621361574202983892762670) (lf 140750776959046) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 97317584773257) (lf 1080989262411497539) (lf 97317584773257) (lf 97317584773257)) (node (lf 103365905588388) (lf 9298239963929923944478) (lf 103365905588388) (lf 103365905588388)) (node (lf 876635) (lf 16577200160) (lf 876635) (lf 876635)) (lf 16980549845)) (node (node (lf 102265051635858) (lf 1080959577745129518) (lf 102265051635858) (lf 102265051635858)) (node (lf 8855301943827497320592) (lf 8265096202707324796972) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 103363220307976) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 10625756967207516209176) (lf 9150341748868272947224) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11585104751533025091634) (lf 9298167925027583557696) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407143526599) (lf 108861181181966) (lf 131407143526599) (lf 131407143526599)) (lf 3277083))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339370061833) (lf 954873082634993692) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421873) (lf 9127223304) (lf 106115691421873) (lf 106115691421873)) (lf 8657969257)) (node (node (lf 10537345157) (lf 774704907478728732) (lf 10537345157) (lf 10537345157)) (node (lf 131403519221927) (lf 8412580081105698816040) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174882961) (lf 12616958003) (lf 16174882961) (lf 16174882961)) (lf 141303956283577)) (node (node (lf 12684894365) (lf 1135012668878323776) (lf 12684894365) (lf 12684894365)) (node (lf 12685090997) (lf 9371972904725949218860) (lf 12685090997) (lf 12685090997)) (node (lf 123160269340830) (lf 1153006175592333324) (lf 123160269340830) (lf 123160269340830)) (lf 70926084087873)) (node (node (lf 123708011454617) (lf 8265096191712208519192) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860061) (lf 1117010368754810966) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 108861986488346) (lf 66528037642281) (lf 66528037642281)) (lf 3359023))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 9298167905236374257692) (lf 128104447385737) (lf 128104447385737)) (node (lf 7121298999747529801888) (lf 135802302988300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1007733)) (node (node (lf 10671562903) (lf 954849992085504030) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 8855464068462118993960) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 16577790056) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056893)) (node (node (lf 122606352326811) (lf 1008923973939626070) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515671) (lf 9298276001523035996206) (lf 1515671) (lf 1515671)) (node (lf 15101321377) (lf 11811553292) (lf 15101321377) (lf 15101321377)) (lf 9482770506747171700960)) (node (node (lf 55528088969251) (lf 7084261378811794538524) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 1144050658216755320) (lf 139100906021021) (lf 139100906021021)) (node (lf 136905372803241) (lf 122056528871456) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p29378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x840554fcb82ae053c6ac4fc98e0e18927e3c02904c2024474b83129e7300a479c4fc585d60e527e1c045005e01f27e0c72505e6192a7dfc79900b93ef636b804d0a053eb621b8fad033d3eee24288e287a30d3c21e83d09a9f05546a74fb985de02c26a7c157029e353a7dbc6950b8a193a7dac96112b21d0c4ae4fb38af214e27d8c34f07a13ebe177829c9f5b0dfc23f4fab8d121a5c389877e9f531574280c6d70a013e9e22683109f4b1e8c44587991f47045c02e4fa183ea0a827cfc6e30f0d1fae40487ea9f3b0d841134f7d80363df27cdc6e307293e661308e8690eb21d43404f97804205027bec023044d3d5e1778f7c90931df451947c590921f1242bc85711163d5a7cac8670f393e4e7c984e109b6254a7c9c95b09ba2eba7c8c11700c53e3e0b385711f1b045c0dc4f61831e3ad23cdc7851ec2192a032c87b0f36018e032800100c53e2e1c5847e9d5f03fc7574f898f4e3d640df4f8783ea08b27c2c045016e02aa3ddc7bb11121f1a7c1c02305353e06177864a8fa320243e84eed8dae3bb27bfc44d03753df6151802301613dee78e83950dc61e227bcc2bf12513dde754828a9eeb07ec1514f2d8b023cb27b9c72b0ac13dc6018812704f6021a7b7c66f05253db635a87129ed707d414d4f6983ea089a7b3c3b108fd3d962b585389ec7048403f4f6185823d7e22383109ebb008c1514f5b808a02dc056480590ce20123d5c8090f551c8633487210c953d6643387cc9eaf1f9c1884f3385463ccc14f4f55911620ca7a9c2ef015d3d461778ec49e9f055429c4f4d808a02cc0554f4980523d227a5c02901213d2625c8f249e8f1b5c36985649e8b1b5c369855c9e87065422180b09e8307d40134f3f870a1a742e14f3d8b7219b43244f3b84f6020a79cc08f0f421e8c444888b0f761e64097800b00bd3cde17280ac8dc31b843504f358052017a3dfc8670f7d3cce0fa82be9e6307d41514f2f830e1582796c7230ac11c26384870b0d413cae12c8e9c9e5319a42dc86469e4f0aec0fa822a9e4b3c640484f23857a0ce2790c707056a055c31287d501253c7e42e88369e3b11a423d83949e370d4c1a880269e331f543124f1784ae081a78ac46f07293c4e01482611d353c4617780ac8fd321143f44f0f850e04940414f0d830206141ca485d908a2172785c3b502513c2608384fe9d9f1b4c21f8ece8e631b4c3984f07876e0a42782c6ef0d9a1cec318871a8f5b1eb444487969e070dfc1bd81a0905720ac2604f0188721202447c87b0f351bb636886ec90df21bc4474eff9116215a742c6d11d093b4e76983589dfb0ee474243c1868e04b41e04efb868e0f0277cc37f06f6065a77bc80b1deb22444474ef38716121a778c81510a93bbe73087a09ddb13942804eeb871e065a3ffc81910f61ec23f8c8830fe11fbe44887fe8f231fc41df879110011e3e3c787ef06b13ba60ce83589dcf1b442fd86e69dcb1af43864ead886e121a738c4430c91099613283771ce21f6a3e1c3771d5a1f0a1acc34506b13b8e36986f50e5921be448887c8fbb21bc3ee4881910622020ceced110fd06660cc838b03393b860dc8edf8f463b7644587c89db71af42d088118d2a1c323c9c79310213b662c585a0909b21bc4264ed78da21adc76a837d0dcd21ce36886bb075a1b9a3cac79510e61a0276ac58b0b893b4e4068ed1911a1fba767c6f90e611fce3ca87f306ed212e448884a90db21bc4364ecd8d320e52765c6f50d410dae1a6836a9d931bc41dfc347077d3b1e37a872e9d8b07d414e47159396144c4e247118e2a1a143884ec38dae040c27284fe9d831b4435b89e49d7f1afc38949eb86ee39c440545ab8da227aa2d2c6d5048a163c2e144898b4a1a1c2d5448589120dec2424ebd978230dc3ad8c3a9d770dec1c4828e9d732f14628873f18a53ade0bf8eb581a204ea759c6c30b413ac61da82909d5f0ec40e4812890a711e423383948f1b1e344294ead91061fda755c6d1076e1bb2754c3af076a07a2753c5e710ae222c42849e98d0a1a5c27947e190de1f82149c7230c950a36146837d052527961db86ea93c327944f089e90a0e27ba752c3b90dd927ae1dc86ea93cb27744f2850913bd2776286851313b9278e4fd89eb0a12278a751c57f0ac53a86124858b0b853a7e35b86e49d3b00b41538e9b81223a661878e978f46222c3f34e9585b61922749c7a7106b219c41a4e91848a090c3244e8f8056097402f47d7908a1f5a1e2c3c502fa04e2746c0431d170b2c04e4769805a1da40484e898e0e189a048c08901213a1e01e805e9d0b1ad4374409d81160272741c2d901593a06011801f1cff0a140404e7d876e0a2273dc08100fe39e61da828a9cef0ec42434e75911a21d240ac889102939ce32b86229ce322443f94e6f84ee0202736c0231cd716e42524e698086027206fc4450dea037a733c7a11ccb22243d64e63823e0e52730c8890f751f5642e88450f511da610587a506eb21ec3ea437186e20dd422c40df8da615643b4873081af035c06f80269cbf1b541208394989710fc37c83d096170ec40ee8128960b2c2c62585db16092c2e2e685d1161539762e68bf69cb709042e14e59864e0afa613ce59184e174c6144e598bb2173c6174e57820613fa72ac28304e20e52729c39707aa115a728c5890b61393e108821b004d) (ReplayFast.packedGroup 6 0x412a867c4c90fed401e055900701593f161738fc4a19b142c0dc50cb832606541ca50078882401a274c4e90a0141c62b69070a1930bfc56340b5816a3a0a863d0c51fd541367f5803d09864132862c7991fb6407a275c0d309f213aa861c217004d43061bd819aa17f059c294812ea17b01340278394a04f13148134fe9831a3fa23ddc52702ca04bc3dd81b8a177149c0b2905b025d42e609283a2a16f07e41ca50b5804608b23f0c7e105a142ce0b78571215a42c60dc8f590f6542be02a8394a15b132c0b7809aa157010c2638165028a42a604d8e67011d40360fa900c9d0f097474350a7875604a2852c1171e11428e2b58534a14316e430347ad8f5a017a2c8c2a7012107ee0fd8590a10b1aec8424087817e021a84fc4f721292f6e2d78bdaa13b00bc03f509b875e0a2a84cc2d50539425e2658173013d1b1e07686c701dd3d360c38f4ca12b13142d78492a04304848105093892e424616085ad0c91423e3d5882aa11b0bbc151508b8ff620f2844c3cf027d421e2658e5ca10b0eb4374507fa0fe3fba07bc4970ffe39a2078c0f7003a03c2841cfdd1e6942060bd9042a0ff3f747a5496389ee258a83ec26f00f941ee01b805ea0f3095c7f750778f121e1c83ac6f50e69213621f86f90e691fd642687f4a0e702ac0268394a08f133482347c190561f0409741338a4e04ca838c5210a6d398e0938e62a0a71484829506f8f56023a836c43b1f6141ae2a690699082206a2f2c5e504021782833c8171fb6023a794c7231e514196025807ea0c71c8c2ae5061872a417e0828109004d4176732809aa0b71efc3d9809aa0b31bfc3318628a0af1a6c2d450558b721282829c5690a6d414637f86630c49413e015825700bd413627b8797102a1252825c8310a6d41261d1807ca08f00dc74545b583ee16d2822c47d017e07a2821c1591d69410634b8500a07f1a0412d87fca07b193c2b185ad09ea126281dc2d9015d40e60f98026a06f149c098489788fa19c41a048039006225a81ac4bf0a7127760ac89dca0671c8c3c25031823e09ba807c033201d40be4348638a05339842939029025d40b629087faa05739842938133205300543fb50278b5e125a812c639204721a440e5021806209dc03e500188ca400280fc029011d407672a8340a03716e4324500b85b20d027dbc03701353cfe1568f4a9e1f046c09183948b6b16742da85909e1300dc02e4e5d806e0272729c0511e21394602880b093bb0344077489f8b76093244ec043112313dc24a488d859639a2445c00b0135222630782cb0c7509be13782810729220e021849490f701440554879806e1e84732809c90ef012c80542658052099243ac68d1f6d219e0178f0e90c314644ee46dd8d9e39422d9c6cf0b6516c636785b08d971b2c36e471d8d9a1c7238fc6cd0e3d1c6e366871a8933122c24c4133811a04ca098c08d0261124e2458492892f122c24b48238b9e3972097c08d025d027e045809e86af0d141ab435b868a0d6a04cc08b0131028604580a08137022c04d449589161252409c41f1ca5023e044808e81270224049409581120252066c8130199200e40988028fc7204c3f148099106208a3dcc8830f711f6640487d88f8320243e047b790121eda3fdc88b0ff51f4e44587d2908b223443a47df91221f7a41dc845113d201e4228806905f219c44e482d90ce20ba414c87b1059206643d88188fef22243fb401991120062413c88910c12096444883a8d0321e4340482390ee1a02260c8270981208641284c08ff7208c26047f9905213023fbc82109810dde3fd83768feb1fe41bb47b98fee0dda3c5c7f506ed03363dc80cc80331e2c00c4e69898e022c7344efd8da23bf2782c42f1e093b9e2748f089d8f1b4c7634ed7876e3b9a2f4c5e91dad3b5636a8ed49d4b1b447524e9f8da23a7a4f2c6d113c93a8636a8ea08e5b1b4c39647358da61cd2397c6d30e5d1bae36886ea8dcf1b4437346e58da21b92399c6d30e651ba636886e88b8b1b542e245c98daa172272dc6d51cb5170e36a85c28b8f1b542e34e578dae395a282c6d70a0913fe36b84fe8a071b5c28146938d263cfa760c5fb1d81406605c901785b205ec057501580a23a0a809c63b0aa22196432884190ce2102808c2b71d89403e1ca812306c203b2806c2b704553efe04887a38f46222c7df500b80623d02804c4f709821254411888b102d401e16e839490d321144345005856e0b6476250038e3218ea800c47707453ffe019822a9ffb1bdc1504ffb81161e643d7805d013604440b181e28747011c1d14ff988ca0b8c1a043a380920e52132cf3500ba0e8c1324ff78a1601723cfc8090f3d021e1428085810a006c0434ff585b60a727f9c4b71fe31c1c29c4fef807a3cd27f6c1170aee06fa7f5c03d1f4539d61bb86811cea1fd2118c27d072908a6118801f04510bc602782f101593fa60c583949fcf0e9c0794fe582c2237a7cac28707291ff61bb88130ff93db63c28f6d0f0d1ef644587bc8f9b3e543e64fe3872a013c17380b09dbb06fc419cedd10653f86306860b0b1617227a9c17b1ea53f3e0c78fce9b9f373c6b181491aa5373e0a9814d1b9d3f7e13080629fbb1e647edc88b0f453f6637f895e9faf3e4c4ac4f9980523e627eac6ff1c69312e1a78c4a9fa712040f44fd18a2a14ea7e7c13b1f9b)) (q (ReplayFast.packedGroup 6 0x48840975225875a1baa911c3ad0d760daa849c4c72125201640287a6a44312dc04d521f911e016a780c3b30ede3c02084c44100fe02040848125047a0e5274bc3111d2e025290ec7270312158290dc7ff204d219631e88650a9548664b692179d4a3aac04251dba3b61532423c7b7108d48562038484a1ab148486a521382a6024a1aec03106ba09ec1135211861e0e741884591805a1642907c2a51ea11eb63d69046a41b0d94114520b872a3f141e1829aa413095c1538312a40f312c2b15205878e04e28a6c15d2299467e01c919ea40700e402d520186ba09f411351ffa08e0b2c8fed10b061d47ee2268feca3f30ed414451f7911e3e428fac05110f6128c0b184f50a9947ce2e789228f1f1e2c358878e9e7700c479d51e1a3c202728f8c04b010147be1e6829aa3db010c81351eb8286024a8f4c2e5227905a601f81690135417682e805ca3cf0a9419c51e582420212363c6c709e603ba8f1c74b176147863da88690c75477e01185a509493a1e0158e86892f131424b5025898a409424b4c31806240325e1cbc30e9630c28eec4ad009612928edc8470f6e026a8ecc52702ca04c28ebc04501593a6674c8092a3ab057c0f551d382aa3dfa8e8c365044d473e15d8ec4a39b014473551cb84d607cc11351c9829a04ba8e3ce930125471613b80bf0685404e05580ad02c60b0480945b38e0e183c78c4589846e16242d951c388121c428e0c16d1f6d46fe1e3829e9107131c44150938086399440a9093013943ce44e804321e6207a8dec03d09ee41ac24a51bb8a4e052409751b982aa15b42908ff0a233058c88c50ef8a422094732856d215a05bc01a90ee9107205473280431106026c8b3c4f522cd46de0fa83c70541125e01e8496a36b0ab404850c78052054c86351b3815607a4026804f1e3946c60a991af8a7241be8378838a35b03142715163a2c602528d5c18710f546a60a991a7a2c6024a0cfc9d9033d42be02990aea34b063c0a051a397622e948d0c5131751467e01d87f2a33b2d4c28b8b3ea33707d411751999f0e0afa8cbc0510945120e1d88482a32b040c280519387160dec09443ef8402080c1f748e991e2239c28488e89f7f00dc7df5191865612128c7c03301e64636012822ca16b42d403e50f9805e43e403e518b898e220a032c0650f490abe1578094a3131afc3864b378ab22cce2228732965f36cc2cc8dc2964312942804b1d89fe218258bcb351666176459b4b15962a2cbc58e83d5164d2c5658a8b2107b22c5a58ac3d707c62c527dfc0291f7d461e625864aa30b11d40f34ba797522ec42868ba681fb040407e8026a3070e8c013518185d20bb41ca517f84b22bfa8bec5991b2145ee899913f03d145e60838026a2ef13fc2544d6f9ade35f2708c2b5056638425efc03701312766220843d0545274e4e98bdf13aa14344ec4bdf8a22143c5f349d397b2274c28c8bdea2eb010c26380a0a2e70ab415482ab1ae143ae35590eaa2e3175c546516f8daa1b4c3234d3d808600dc69e4d6f856235ba610c0530949302e01980ec980b033c0764c038b32333a4f0ce651cd121864f088611806143c2858c0a9807301428a8c2090c3145c4308511180545b601980f101de0d348174ae995d245b45f785dd17ed45b62ed85df17e12ba65738ae90bb22b8a8b5c18f1f0945a615686570c49459e0b1855ea2cb0534293812ea2c73a4c29b51618086125a86ec2cb21b9457e0a282ad0125042608480ff00fd39e603f8081047a39e28aec7190aa1456e1da828e9e333c6404a515982fe157a8abc17b015545560bd8f84a2a704948a8c35f01d941f605f907ca29f00f424a514d81a20f1c09f472d8e661cb41bd86850dd1452e30089e48487009c78d8243072945261dc8128a28f006c011822e85e70bcc8a2c185015d450e257804b1cd545063c387850d6a2792887c02d0b32443a77dc6f31df544fe2198fb0a27b0144056513b8dde1c6a89cc73f226f109422c513588461162899c13507a12b968998ae915ca173c5715133a26617742eb8beca2672fd42e88bf0a2631bd43984f658a423d92897c02d05660242896c001011d44ae2cc8768a22b122c88a45e38bc61e3440e5129888a1cd2893c7f710aa1892873d0e71d69449623e81e8a247013442951218052447e0a9808ea0bb41743cb511d829a149c29b4eb782b23ada88dc6d10c09446616080aea22f11f41a147d98fb2217a88ad0270c1e2082889ceff0c454446014910f8c461f54048510d8a4e1fea885ce650fc93cee0928f3aa21316f41ca51079cca43d242cc85910be223c1ba87eb04160c4c00681b100b543c636290f0a05f033c1ca47f9a05e1fe2882c00d00bd440e845854ca2031bdc7d850ff8056413287ec24f067943ee0c980aaa1f3008407950f790ba1fe287ac043098e026a410c819104143ce3db90aca1e3088c1b550b3822e42ca877c54d09ea128a04fc2cb013d3a2e2668e8aa1db1bfc2bc853ca1d70e6c365443f8df210fc39750e9888e0d02873c43d027d4396416881a93d727ac22b50e38f9a06e273ac5251ce9438641a84c0a1bf41c485687b7107143760b284cd013e436e31c88690f6943662838494a1af05947db50b3806e42ca86ac4f70a99434e0b18eb4a1a3042c2814e738c1e39ca05ac04501693e561398f94a097149c85f856d1cc2) (ReplayFast.packedGroup 6 0x90a9a0c1531f671bfc7d9533f93ae234427089d4a67b1b343678636a67700bc0845339a56201440178f1b02114b461b292d09fef00f47fb533784ae01942c850cd8a0e433299ac145037149c62b69270a66711d40ad81e4a663008400d80f2a65f1bfc78c52918cc64a42996c6bd0b514cae1d38394a6530d3c1a882a2a64f13248a340d381a613ca370c6a10b3e1b823fcc60f0ff14c9678f8628a647058c43d532189ea058c946531f86c203c2893c2ab011a149c893531d8dae1b4c2b1531b85561c1c314531985de4a6a98bcf951cc60212370c39504621b8430253158e0e053c29c531398963cca988c2a3053a0afc987c3f307f607aa941c15b2505106e20d8297082d4a96018812725494c3611e828aa617033c01353098c1e433a96bc70725ad3b762b691b902aa3b72983c02518154c1630784c50fed4c0e30784c50ff54c063be8484a24f1c1c89352ff849e466a97ec1670a52154297dc5c109514be63078624a5ef1c4c3c0464f8da61b54177864ea5eb148490d52e3824a4b8a979c69b0b414bc61f1819c81ab035401352ef86a60d3407952ed800a46ea825c00520954bae1a683510d161a742d0822c84d709ec1358394a5d3057494152e782ba04fa569c30505f62b4a972c0ff07294b8e1b08c0a9f4f0aac7d3519b83ea466a970c43d082d04de01380cf1f8904160828136a3370aec8e8510985763d42433c4af10ce44242524f9d806209ec7ce4f7f8576466a0a3c1471efd4b7e3918f80a5bb0aac7e452db831e3f367e68140a5b30ef481b45378a4e14da96bc1bf106614f2893c60f0cae449a935c7d7111e49aa29bc1490a6d4b5641891b8846309b411852d382ce14a42a652d181a2057460551038a4215b48815147811a451a20cc3c708314b3e21e819aa59b3b5c43b52cb886e11fa964c9d9033504de21e813703354b1e0aa856d237220cc7bf52c5904e2152961c57908a206ea861c04500a212ca112c22521854b064ca89970ba6266295fd25d02c14af67498094a1f7013487d52bb8a4e053429c4f97831e3e5c05852b986ca057c95bc47108354ad60279006a5670b8405752b18daa1b5c02884a89bf7055c6fd52af89ca13ca956c47108fa38d2955c47705060d0a954c6d5095141c60a99070a29f13148a751478a521fda19ac229228e0cd418f80aca54f14a40b381309b9b0d4c1a7813e900b05346e643e9812a20141f452a584f601f2951c5af092d434e0ae90d2a54303440ae803306ca03d2836c2a120da0a7294fc0250271466e019836523354a7681c900ea537061c05752998d8a0daa839cf0d20e54a2e36b810b0729446e36a911aa007132480144fb820e13ea818c0bf2061495e26292568b670ad42d950bb829242ea3ddc1490f7540ae046902aa05302348144eef829a3bba8dec4c3237943ce26390f2a21f0acc887504b8292412a444c65711113c860448f208d8f12c43635231818248c278bc02b1e2d06761cd819ca3b305248ec521d8b024872921c74d24852276263889c9c230ab47085153805e454a066c34b0199494e258928aa49710dc929522d8b9a492a8e5c03123951096212922ca2c3131c8b05229885648a22c4c5d10b1146de15d91b6a293040c8a44efb88563bea94bc17f1e5948ee202923a9dcf040c7764ed78dae3b9a35bc6b71dad18ee431863aa52b26a44b0875113554a4e23883429cdf012c2568e6ea5231154188528f8cae18e2946c5210a994a2e0618e80a51315ac8ae528180664a0273fc16325051b1e0618e7e89f7040c27d86c69cdf00c473751bf8d8a16824eec2db237d0d1e017812113b904ce1a58347026539c67388646a46312c40438679050a48c427152878b1617ac72d52859e1e4542941c0d12409474601991d0a5030d9481c8f0f18153c5e1a483451e2d0f160ad83c4a0634a0403f903101014a0602480471cc609bc042527f85720f0c16b829a821302dc0844e6f818639ba90dc57109ee130c2a64f63818200bc7b14e8d8086131c90d8e8ca4fb1724303527b8206128a7fbcff709293fee01b8ffaa4f30364013527789ea147a93ac037215949ce842860ca4e3148429c526f817a40528fbd1f70f491b9635c86e4a4db424c3cb526b80b6003410550fd858243f2934c66d1d293e660148f991fba46d2933c48b0a42130c3fb52658ab21cc2931c03d1121498601e87a1102a224292fc4cb21dd476e0b784cb0ada14848ed525d81a2050292dc67909c5496627b80430916183c266808b0a4215a441584c10ff61edc42088170a96126431a809ca4af022c0219114a19f148486752558c1e194c31151058f4a223c88251d7854e02527d8c8751f6104260228f850212475a929c1c9090548f621586f3077e200c38d419da47a0674875525181a204e2927c179208540e602a90389123130c448524d85b640426e7c6b106b1353e6a78dcea49708e431786dca4930e94365524782160682922c7ef1d911e46378879106ad490e35285df0d9549063568358a47f17fc755523d8d560d5a91dc3a724731b041b552378ee60ecc74248718f2621c291ac6b50dc948ce77a913aa463077c1a1522f88861cca916c73f24571bbc38e507d8306062483e51e1899a47828e4c44322613bbe29391c91dde024a914c6f30e3943160148037218a017a913c4ab1cd5489635d9224a443))) (q (q (ReplayFast.packedGroup 6 0x163c2e2546782ca43d2a32c0930f521e9c42e8835206b40d4313413783ea04da835c4cb09ee41ac8c55463848a009a978c75125e117ce2f98e9ea5c7034497193c928c200c41d18f4181a23d029e4c6832791518634f868b09e5517e54b8a930e8629eaa2ed45d28be2ef43a48c3aa8bf1d1c3af8bcca8bb1d6c3ac87411781516e0198365045d040607f81010155516639c895ea8af4e9c4c954558dfe3c92a29c0ad088202aaa28c6f3077d513e0a6808e922b1ae4374490f92422454181890ea89b0144252544b869e0d4c0bd815902715126345869f069a0d4c27980f4a8770d3c1a9943aa88f20548b0544586a20d34019822ca88704849774413869e0d3423882bd082551068cf880aa87f0964187543d8ba6177c48f543b82fe0502a1cc2c1265150de1a8834f211926c61a8834f054106964d881ad034a295a4d8c9d1035226c24a5c34f069a250e4a1894b07b2257aa1ad10b1f4d50ce25f853aa7670d441a793b2a20f441c3d05431856e4efaa17c2c105454efe13b93bea64f012c9734813872e0f547698812919b045c46652e7805e3c6a85fc145217d438e8718062a17f39849938015217d0f2e06883cb25cd4ff60aa93fca85b194c790542b8e12509aa14d0cf0f41509e3c487850dc61c9c1ca542589da4a829cbc2b5272d49de2d685d724ee12a2a11c1b9251a20943e3436386c6167c1145421877a4afaa0fd19b1a7d50760688160a7db1c649f6881ca1d3093c874541b80563e8aa0cc18f015d505e417885aa65f19549975415831e157a9d0c2bd2741504e16c82b9078e0a6aa08c3bd02810fb61de83eca81f131427b92630e32503640d88410a95502e0c7813aa813063c92e54078caa1bfc38c8bf91dc62feaa02c0d125cd500e29381491f65500601e9115898a44529ffc48b0a4220864109262a70b063c81d45e38dfe4e1224bc5af0ca609742cc85e3092d4ff6383853ca37b14848de53fb8caa1c644fc53f9817a3a0a3ecc7d90c45154e26287190ade13dc2a942af805a0aba9fbc57109ee30729fad02910614fce2cc8ac896332c645638203169d4fc60818502a7df0ad41598e1498e731d4639839498471c6461153bf80624efa564cb571592175c5ad480582a620128bbc69f0d2645da9f6c8690c6d4e2e36886d50d061a3c9c553eb85720a72766c68d1d994fa60af836508254f9e53285db14214f9620680f2a7c719ec23e939f26b60d0c16b8268a3df133482e426984ea09a41ca51bb85ae47ba445c165111646ea9f0c5db21894f7e02584ad09454f76121824707294f6e02584ad1ec54f660688159027d4f5e0af847103d54f563818f64a7a707e415153d197ca1d545d44fa5806e3e929e7c0d102b203b2949c0c525254f3625784a2a797047482453c98d2213ca8aec4cd0a5205cc8ae5089a1121cc49d65183856e09dc01893bf186207d41138f9d0d8a1684347869520da0a7406882d7230542e601780812172021285bc02f009601f4013811d024a42da9e3c2b705ae0cf29e2c39505be0d049ddc4390c950b7e16f93baa78715f427153c18daa1b4430553bf869a0d4411353bd831e02aa9d0c47327410ce616b845f067147c625691f0a7770b8c1ca53b985b60cf29dbce690c5e45829dad08504514e6e05e82d905724e6a235c46b06814cae1a6932aa7670b6c15153b18f3e3c227d2c1531f4a023a9d7c723275b0b6c32541f780660d9490691d1004a07dc75980f4a757453c9d4c8150f410cee33b833aa74b3b7c0474ff5a74a3fd219dc47306754e9e38b8fb50e8a1d2c4c752f78d061a3436992f6a74b0b941518f8105721be41e853a38d061a3c36885a90c05279683b914113ca1a1439a53a184f219dc1a1539f88fa4e7633d833ea6eb05649ba539b815a4e66011829ca72f1c0497c4f2388e23c8a9cac0b905b24a6a9c3c2b9270d4e4e2dc90551842191c73884ff0d2e1cc29c8c6ff25f14e3e15c8ff4a71b1554323538b8b5218228f0c02323c14e260af9281205f09d4134902ea3c3007c03f44a78096129a2cec6970e1907ee2ce81fa98d71c648f041fb8b6e07ea618c277186131a66358c6907294e1e16a8338a04302fc81052b782be0d9420992b70dee3b967728f7ea70b183c32a8620a707183c3298620a0bb00dc82e464d8da61932983c365260d4e06012801f01e94dfe13c919aa6fb19549bdc6ff134514d625f8534a14312ac8505379896247929bbc6551345493e927937581a2403a983d30723a14dce32a85b2a6e30adc150535b8afe4d6a9b7c57f09c54db6258936b8242021a9b4c361215d4d9e2c98f26a5f3195497c53658b2640329b1cf4b1fba3c229a7c471269d399e36886d30f0d028604a8e6701414d8634785a0a41b0af4906528382fe4a0a132c4cd006e1e843d28e65111e026c04e826500b94d7e9af81eaa6970b6c9a5535f81fe079a9aec6fb0f114d6e0c181e90206157a9a4c67b26b54ae615e92b89cd719dc2dc8e6b18424d2472a535b818a4d62735c6771cd54d662c184e2a6af12c427153558286058c0f35353895e47c29a8ce6320914d3e15e83428b67055c2d95347a68e1af4306534d829a43129a5c2b9067d39ae2dc8e6b0c16308402a86e3072a4d2617187250c994d1e306860b085b162c2d4426581f210b41668264a4d316e493453458582058c04c5343848e) (ReplayFast.packedGroup 6 0x496e021872301ef192c32382c10b5a03da8f5c4ab24b542b6265808b1cca1fdc00790aca2f70bc4179907290cf012c43351698c1e1324947515589164c12899c14d099a059481487a1223e000400290baa24706441e6925ca1ef3adc6ed4fc39e6e0bc48914fa98c1e43dc7394fa18552082a7bbc6ff1d7f15d44c84e9d88aa38d26c1c60f22d12f7632d82cb1e552d6615986550c1e515204fc4cd013d2d3605e80ac93bb0ae44ee4b15818212c4552c67526b1243615d8fa08d23360c32b8da6868f0d341d48f0c855f0c2c48641e18242057c0f0406f80de133c2c18691055e13549ed8aa5016a0d1c58a8e490caa0b6c7234b158582197c6e394a905b6392a1a3c5830182485c2bf8121068e2fdc28889d6954b160c2bf80c1242e27841a384f71c822a9472249e193c2389c32f8e2a954b1b6c5fb49e18cc619847244691855e01bc26784d50afe160c9ed936b0d2236546c78d7f0cc613dc1a34691855e01bc267857f27b603043488cd919ba38940908f6309ee02140228049008e09fc14383950a06521421a844103c2410c0af9499057e2a92348c06f099e15fc2c182c101821a44722866302420214127827f1d3a3862348c2af09ee01bc26784d50afe160c9ed80c102423d8c0428047050e0d1c33186571a16343c8c08e4a868f3d8c023850317b90abe03784cf09aa160c9ed82c10182363471f82af02424dac0428e23049e09fc3318e9d1c2d0abe71f80c1242e38ec0e0c6db0cbe2fda037d3db01820d1c27184b11eee1a4471d8cef00de0704711913323d638b470b870702ae166415787a910ba4e0c16d8e3c838333bc71d82c10cc23cac8f58e1680df4f6c34880c1068e138c2588e3b1eee3d348aa8f85016a38e46ef8e230ad20534156866114f62d440e0806f22660afa348cf7701820d1c27184b127b627847a691551f0a0604281804528a602d47a68121005e3f0c899869100de3c6c11e82bf27de41cc1d783b7075207ac43089e91d7e45ec58a87891c5e3f5427b8b4c80df02d4022806f254a52924f0cf7701820d1c27184b113c22d643d08ca122664c2c6de8db31f0f055c1574b5993c203041a384e30962370c6508f770582209ca508dc51f5236dc15686611f0e2d648f5d13326152d662448b2f18522d642ba82bf08ea371a7c3c12103d63e1c2448b2f18522d642b48575057e37046e3841120653e1e64e94951f0e52927d4c2c11b86209ca5082db1b89278616089e11f5145d601680909f531e847bb80c1068e138c25893db1f5244ce090802f02be525434893d703d6512423694a5261a41227d4c2c1024200bc348930b27de44cc7d4946128853ea60178121293a3ea2899c1e903d6058c0a1815922ea02543d78005005a1ef48b28dd69f53048415f8fa9047a0a2c1d791eb03d53ea60909495005e412403e837f06fa008401182a11f524cac07980ed13d2056489f4fa983d207ac09a91331896068434b8fa8a6170484a4a806f23063e1c98554ab91061e82a51c5010d3617127bbc0c1068e138c25893db1b2236347bb8f4d1f0a02d46c790d11afe15a427b8661183d3dde6c882c11a9a3ddca548d93295600c46418c8705da0ba4a518e631f0f0dfc7c354ab858252a416d8d92a95347b4811d02329413dde6c882c1091235cca54917502c604847bb54a98b320b043d787b50f623bfc4348819294222748c58d931b1e13d416d90631afe365415490589eef36440f48f77208a11dc6ca86ed294f1b6c2ba865f18653dde6c88d730b3235fc12c866115fe08f47bb5167a2ea459c8c554a58d224c2a037c0311e3601bc975530ba92a00c482483a3047a4c2c13545e78a32179a7c3c27b1f0d528e17682e91cc646041d1930b2091528632985af0c1e131431c549f8a4e15a40b9906a8d230e4c34886d127923d1458e549da0020c6c03e549ba0d643e60b190429f0f00c403e804905ea45bc8c0836121f23e1c759ceb30d861a6c279530b86fe0a2c0fa930aa933376471281731b6d525e321947d88861cba7e9d17d1ae53dc635e88110b513aa600e8021010117fe011801f01010d1e09084d127b60304042823d063e52541a385ff0cd60bd47a68f850302140c4e94347818252542688085063e47849ed94970cde190c7b1802f004201140238ea91ee252642ae947d068e03bc0d0815f1fa551f69e4946104d53aa6a3e8ea90752157477680f2a9331b5c042947d006201fc02383a328ff1a7c2804ea9a92a51f41bf83af1d5207ac0d0813502b651fc1505497a7b60304a4a84d1010a0c7c11e82f51e9a3e1402281810a0601fc018947d076e274aa4ac435088207a2a49d48b1d72523ea45948ea91b524c75c948b2919524e3a087490e762f2aa48c69b1cad523e3aa8c56a9171d6c3a2948aa91b1d0439c8bc6a9171d4462a54898e721d0c5df51a1a3422ec2a43c3870d3e13faa42c2b3055a384aa41cd7f055235caa40c5991ae547f68fe809ca8ff0c5415f547d863e4c3290dc23d1e39437e838815321be20e400087ab223d41a64489069243551ee95f813ca8f3399474554778f42513a132c7a11cca411c1325475831e4b6c14b80aea8e7183c32b92dca8e3063c2b0537b8cc64dea819c581206551be15692130f521e9c42e883520a212fc9a051ab817646aaa36c14d203d51ae2428928a8d300a404a458f848a)) (q (ReplayFast.packedGroup 6 0x4e21efca69148e0f74513413986aa04e41ef8b9b86422a3e1958f6a8bab17544378a190ba6286a437c5df22e1175650e8a930baa2a3a0cbc437032d0f7e09c835507be21ba5b1c06d12d1299e369843926552676036849d015e015a1efc99d07be0c8c5928a670bbe175c4cd4a67a87a24824cec3df14ce0c8c592899d0d092c9621a86d504924caa4ceca6706460f7c2e583ab069a2c9449189a10baa2672592c6d505be3a820cbc13f032d2c5e21b8465161349446a74a6786aa04e4437c86f1ed525a60ef812890df0f7c09c85cb07560d3410a8223065a2ba434286d5160249e424e93c50b8d0f7e09c8277214e04e410f833106660f7c1d5834d08ca397c96043df82720d541ef831b064a084c14d482390462fd42ec8bf287cf01e458543df827200cc9b2813887b728442ee8a6682730eac1b586870d06038491d92232532172c1aa834d10de4cac429843902720a941ef83db2962170a1edc685066e0f9c4b48b9b150631046218c4507b61ce471a49699a9626621f3c3e71c6a25a42e891f292d326742ee8b070e722c221efc3ab06d61a1c91192990b960ccc198828f07be01ec4b48ac997e22fb42e98bee92d3208c4b441398756488c94c85cb02720ccc192828f00f62c5a1efd3ad1cb504e607080d9086e04e421c83ab06d61a1c91d92232532172c1ef85c3275a0cb4a5843df88ca172c342832d15920f7c59285991bde35c40a28dd4964b28d42e78a3090df0eac06c80e524464a641aa94af16021a1419683231f0607e493c43df87be173c2ee886e87bf2d8c51a83df16492b1e56385dd16a5283654785d114390f9e6a983dd07ce28342ee8a509aa7354c1ed8a1f0bba2a626a9cb9d0ba22b626a5c5d712392c165448a4d07ba28ba580c245196d2bf618d82a28d0b2bf45828c47160231021aac43307560d541b586830d0a44fc99581f901c2352c0e48eb49a970eac1a68129074649e265bc24b24f12b2e02780ac94eb14cc298897290df286456583e7160d0fa61d2886e86ab10cc1aa8a75075603a423f80e107d240441908a778da21b5c4744a07991e281c6744a75875610cc0fa8a75069a49e41d18eae94eb29d41d5843306aa11fc0fa82b7213129d61d584331d9a44fc0708eb4940f0ad43838a368a0b0ad4383946487d30fa463c815518fd0fa60a98157196d0d560fa81df0392074c07280d907d214145038355140238bc07481df0392074c0ee8eb5227e1bdc53a94c9298929d63838a7e87d310cc98e83e920724caa1aac1c903a60eac21983551d9a52ea1aac35501d2077c0e480d901ca074c0ee81f520723ad489f86f729a20a5ca608a77029e29d47174a77a98e354a53ac14f1a96527c6c3435581d2077c0e480d901ca074c0ee94cf14ea29dc81c83e906aa3ad47e543e99d6e0fa4820913e87d33adc90343558242533c53a83bd088e0d54a6983e90052350aa69c0e903ba074ca678a7703ea0a94a68c29d2987091c93c4a7788664cac36b86d102ae23a253ad4cf03be07240e981f50a7e141450381571401281e62594c324f114160e981c908661b5c282932a940328045038a750a922a02503c5450a8629da500ca031402150450354cf83be0724a688e2f0ad2533aa68ceb718961582a67c0e903be07741b481d311d625cc29994c5299b1bdc38942dd809e02aa054c04f05ba02a2a65d4c511d6532629688e6a98f1c1ca62c8f312f614bc4c854c3804204eaa60c04f015152fe15582ad1b0952f65168a370a5a28a2282c0e501b240e4282869729773ad489f54b9844a4a62a5bc3ab069a0e5411fc23f047649e60729278a95f08fca5746178c2e02528f2c27f23c93e960148fa4a5771bfc4b7486789fa448c43346158c2a49c27e8c5271fa24aeaa5ac5750dfe4aea7b2c6ff1ec9496e263925a81ef010c26380f6a96713dca06889c9f1344840a98f88a9630b6c14f5075843241d2a57c23b004d52b635385d90d9521be3188741085e1b2c437871ea94b1c9c22085609f7b21ec7de80aa841f102c38842098056016a003c20f000e08226f7cdf90b3237baa4ec527011a50029ffd4951c0140d67aa8eff20692b0626193fe954f2afc55386311581526634d868709e52c0e8a08340960317545804afd95fa526457f85cf160552662ee85d7187d2bf62ef85d30bb22bf2a4ac5991be1127e76b8027093e0434281486d8c621c6c333886d112952361018e1a8f9b05243dd8165000a06e43e690a4a917097486250678052419c8b0548982923e3a877c4cb02a643ba8abc0bb22ad4b56290915525a94136014904ca61b1fbc9865455891e07c400c44e789ce04faa28cecf054541d61d492388c8b19147504ec9869a0ea41ca445d888641d222dc4291d910db622e836d08b5510e3a48c3c9dd31aac77490ea9d734e0c75c948b17914f461be838f025135f68b98e111af94e7e12b82611c354e0e38b948ca6e31d14a44433985720ce29acc0c5273d428633590a0a67312b499c4889899a2222873c0d121cd4c36215945086c709f41b1530b83ea4dc2921c6b9255d13a61d29242820f041c27450138992404a940c15f25013ce60468f3890cb13244325305966e48bc05752e3a7a22fa2882d1050ed1487e12b80290b221da43d2800d243d476e2bb91a6a25b034487392e2a1df43bc8ed87a1225902e60bd80b910f5) (ReplayFast.packedGroup 6 0x137c53b43e989be2672112c225141a2a1a112c225142e173c50c42258bae177454142158296038423480a907561b0491c86af044a17541f4898702960eac91c80a9042a0fa62e582131d6201ac93c42158446091c23480e102961b041d5923901521abc11285d515d2085421b8a6707ce0fa447845d58b96087c76c85d4844b1dd4388421581520eac91c814b01c211a41238437083a088c53380e9042a1dd442442158c3e19fc10a86a914de29b42ef821f142508565028a9b14862a1c549854521e2087c3a386310e3a28d450e889505fa08d43f0414b8756085436082250295212624281dd11ce1aa447842258ee61ba20a5c0a9042a1abc36080e101b211a41238437071a299c1a6814b10da3c743ba8849044a14fc5008a331cad08961d59239044a04a2519c6970e25089603c806700ee158472082250c192126074884890db02a410a86af0296038423480e9090a0774424c8eb0a26239a357c1df0d4f1ddc242414b88d203840548a7d0d4e1cdc0a584848d4f11a412380e114ce0d541118215083a29441d592391ed62a6c37980e920ea0c5c0ee91910eea21b230fc6a70d5e29c218bca8f11cd08561aa8223062e02a415f821505450f7602c8128862f0384234822314ce02a41aa8a3f10920c5c53a83dd146e186c54a43dd8c3e28ca18bc0e9062e0f742968513148e2a62514c077025121260748a47149a28dc5148a39146a1ce471a852d0c322122526cf6b1af923d647988f50e7223c2519c619146528fe07084690446299c054835515de28fc523cf6b244528fe71083ab148e293451f8a8b151228bc54382fd05f21ce491e8a8511da285c31a8077052217b45414aef81c211a411183550756291c5824ac98bf24892424c8491459238656785dd16bd236e2ef924890db2a6c5218a93143a0c0443643e991c223d446d88ef11ba23b42ec83e8951f144c4784a7f8e9e1cf454d4a4b8ef618321eeca4b07ba29fa53bc8ed11e2177446e4a7583be4c0246dc8eb11b6151447a43db87b6298a4c3ca7d14f2177450a490b886e4942234c247086e0d540a1925108d1208e4118ac888d311a40ef8d4e88d3050c123843706aa11a45844901920214bc2998be892032f442988bd491ff23fc2978531181923fe603853318591eee0a18a7529891506577853315f511a61aa8a67048e10dc0ee8469210a03a42b0814324a211941b58e570d121a5c387854112e614cc4c845418a8215144d4851312f9150647f8513120d0dae5f8836b1216150448044659f9638ba1b5c5430a8a261a123c22306aa0eac99586831e620daa111c0a906aa03a41d5843508fe07740e481d3086a4cac9288bf514ed085e0e48437033504e621a8247265502a61aa80a900462bf411180a909a20eac036812908fa4214232835526160d3494c836b0d064cac857824b027102a61aa83ab191e1a0c1d58355015231fc09440a986aa038406c83ab04460f9c1a68683200e065c62286c10d761a24054807b194a395c5478a6710a64cac10b843518861eea652c55f0ac2140421c90b6991f4c2c1b54c7f88ca2a3c99541978392065a622c4cf0445310e196829e87bb0f745164bef8e862a725b1ca7d14fe1ce45404a8f85aa4f4a253c05525f5085e50085631c89052e0ee88f08273181425940a98152050c1aa8bee8153085c0548139151e11940ee80e501b2129c58b8ce91966052c6474b1787564caca5b93430679291e7b592988657356c0a78d88842f19e458b814304460d541d5832b0d8a4a6410b85f9148e1a343698b630e261dfc925925117eb2fd40ab8ce497eb0e441c68c73029e31fa5b1c22307562d8c93c4a47962e0eac1959299042e2fd41aa80a9148d2fd6054833d086a530c9954b1782860d541d5834d04f20dac3418b171ca90cae054834d22360cac30292231ffe42140f98852865702a41118b2507ce0cf2054c3ab21e20d5409c832d17ea11940e4847d18860c9484280a9188a053c1d58d5b065631ca622c13918fe3624995832b96021812054cbf506aa0cac23281c918860484152811102ae05346548d31265600a405493631b55310e0a1925097eb050c1aa8d4f17df036409f4a498bfe0a6a111c223094f0d541968323053d0c5e5148a4907ba29ca111c2230d8a0c5c07080d90d7604e41aa84a703ba0cc4195860d1c362fbc09f8a8e97df28445318201144d129e25384e2940f0c6c09444a784461b1407086bb0d060d541a684a70c1a395458b88e4894f04e40ef80e101b20d541d58129016a065c9288a8f11c90c6e13790b8862f0da4111c3ab06d6129c0ee847d210a088c1aa80e10392494423280d901ca04e43888bef062e0c6c5fa932b1966323c0a68a0697eb07cc123822504552fbe1d5836b06aa2fba111c2790c1a182c1118b2506792fc64c9897f0a92240a5f7c2b71ed52fb636886d30efd2e6e3818fd48f77517c3dd87530e762a023ddca990eb229fa253c4a70f75297e52f8a690a5a2982547ca8f1bf205246ee4a8f82aa053c6e947bb87561eec241843506aa0dac54793c68f77120c21a835507560dac1928f6a894f0eac1b584a704ee04a2253c3ab01b2038409c835502222e6c36b86d52782331c09480b5094e04fc6528c8f1a2615dc65990ab000a1eea5cdc3ab06d60d342338355214e2e6c85c4a4786423daa09cc5cb244a)))) (q (q (q (ReplayFast.packedGroup 6 0x18b418b824716fe2c94627431780e601c420283ab062e2df4583821f047a0a2403b899e862f0d345928e5f15a9085e3f78ef5062d085616887710efa1cdc074820100e20fc420283d3066e0cc443e87ef1dea08542998c55062e2e7a10acc17172e1bcc77d9229042a04ac29f821715650cde628853318250cc6168877d00e203a420283ab06620cdc2998af104862f4a19bc77d161a090c5fc433180e21014074877d06620b4423187372492175c19b853308ca303a19bc77d00e2118c39b80e9080a091c60a43318d521a9460a42d18ee21df403884630e6e100420183f1080a0f4c19882d1152e0cdc520923d0c6a1194546433780e20f4c20187370efa0eac20283f1080208043b8833105a22a4c54b8a95261a21f43528b25066e286c1218a64866f21bc92442d1875601c420283f10806100410087370efa1dc419882d1146a28dc51c86a50de210ac19b887d1dea1c6c782862d14422c945184337946a236c5048243144d0b461d5807107a610141f8840308021cdc3be87710662187454e82d110fa0cdc50f824314d10b46379842b0fde3bd4168871b148a18b45928a90866f1df403884630e6e03a41008403080a2a641238a728663288c527861d14a50b4621383be846b0c1c2ef83a5048e21f444287df0fba08d45b48b25173a08dc133805912d108d61838631046a10bc168431780e210141e9842b0de6085477d92290e3604ac29f8217154e2afc592862d1579091e03884050d52236c92485d708ca3132111c6f30fde3bd410a8efb2452088c55a424380f625a2111c12b0a7e085a100c0710da210041f882232109065e21c8730827310d409c8242829710e43b78486821329bc53d852d152901ce07480728153240452f4073832e01cc038836502121004201840507560d3418b82010152052c842824701520c5c0ee8331066e2ba48a68da5047e1bfc544433187b636946c08e1b0dfe0aa45ae414b815211cc231877b07b6052c6c08e1b05522ce45a08533145d08061d5819700e20d9418b80730212100420184051ae645f4100824789c2292c123420188d2080424e424789c249ca0cbc0710806042420281970cfe35920cbc10900e201cc2018c87080a0eac1a681a3048e065c23984630ef61df40a5932b0252364485c82411045065e1d58071080a0fc4201840100e604241b28c8703460d34a02819708be281a0cbcd731aaa36546bf814905521bfc51b410982120eac0cb831783ba28a20cbc07300e2065c08481dd062e100420183ab069a0cc422f833707d22ba48a6823f144d0cc60398071032e042418b840108060fc420283ab069a289c234833107b713845744331829a054c0ee8e011ba2242c0a5419782120c5c03980710802100c1f883ab032e03941b2833107b60acc1f39484866301dc19886ae87cf0d3422f833707d23c9c70d419783ba01c41f88365280a1a12084c3ab0baa077c094807300e21014201840107ce17540ef831707e20eac1a680e501b20d94084819724a22394342c2b310090f9e49b88df0a6624b2084c0b5008a0424231877d07d239e40564109816a121c1c681088297052c1f4431780e60f9c585831687cf1aec039807107564894374831708c61de403b84650c0d0c5e35d86d100e20eac1a692250dd211d42318129265609cc85c407380e210041f883ab00e61b4435d86e90447118c2a0932a80e7088c38e83e700e2100420183f10756077c4b4858500f601cc25884db095a03641b2831708be0cf4592868519fe2c5a18bc487086a448c14d858f0d0a0c5a38ec3e70bab175403840a991fe02a2357c541051119fe0ef824688d352f433f846916a919fe2998531167d089653382252655127633f849d0a6214b4509467f95e62bec2978a1e84470f9c03883ab08ea04a403d82230ba9187e2a08a668bab100c20282468a8307e4150449d8a822852234c52f168d088e038847508c61df4038840108d20d9423286851c36100c1f894050445119636a846488d3181488d846596024caa1f4c60d1cbe180a1efc435053d0f060ef90a6844b4c7411243179c36088e111823f862e356c0a98dd2844b1b4436b836b195e347c11f822486ab0e4495a4317829205346b442478f76532a11fc23f048e04b4475874f11e5091e4a8874f129908fe481874f12110896478894f025a241a111c8dd11da080446f41f38aea15a46d0414b83be1df424340a9951229b42968a7880e301c411f83ab015201c41aa834d0296088c91c80e501b20e2423f81c903a607cc240876b03ba077c1c88027215e08942b0925108c9089629f93f106d5088e0a583ab015201c41c4847f03be03a40ee87ba842b10a41e042138a8a10c4915414b829602a403883ab071211fc0ee81d303be03a418b88ea82970eac05480710712120423f81d303ba0e441aa92230ef21dcc0f99225029649e409c8213159223cc477861911d9084e30390f10425052e0f98cb680e3052c2e592250296172c07080d908d2088c53380a9075601c410a94b9044a0f6c123861f0c95091e2d29278842b299c123846901b203840a580a900e2172c21b8223042a08941ed83e9093a192c2e3421587560d5423480d901c2052c10a80a900e2088c362929921e2084c26885d4842728441ef8a3d144e0be471040718b960eac1458eb100e201ac10980268c3f) (ReplayFast.packedGroup 6 0xc8605d838507060de41c38291066e31a479f83210f410cde1c3869f0a021a2c1bc86eb066e319c13089191236143449143379f323182199c38700a246ac8bb43319906135466c808900e619d434981c90ca20d3c1a992130f420cc405b84df289a08b43078c61066634448aa92670a4e346c8d28cb086673e646764331a4261ea43f4885d0f420cc4681422d845a31b2198c6930d160de41c38d830df60cc402884a9227a21ec8bb86eb0ab60b047af8782866302241908ced0b5e4554295898a8643183c044834f1a22455493385271a364b6c65842d190d25284676426785a2099c66c8d0b28de32ea18bc56d25190b4668584d52652072405d807307061a64397868b05a23cbc3868d1d0dfe15ac4c842d1858207241c1869900e61cbc66c86510c1e0b4443190031e5e33ca168c60f062d099e03983830d321cbc66c81c90ca23244649860f26520b0413382d11e5e322c8018863062f3bfc82842d18c1e15fc6459003258a4e42133c3830d3201cc3978c932652099c66c8379090e31dc64984550d321a2c3868fd884cf01cc64881c909c2029c05d8c77070a0e0c1bc8387069e0d4c0a0856118e6322c0b387190ae62aea121c855104e5282116cd151f323482112cc0319f5087e40a91ec842f3d2c3ea8e72842b1a2c1bc86e884030b2c26691fc839301cc1c1838505ea4ca209cc41103d50396021947881b320341b640a987363ba203dcc03132a24c44cc83290bae02a2039c67319b203643378673286e19ac328838506f201cc03d824f051603941bc83850516093c1a8834f054626c415d82c11d32055c0a98cb481cb0d441a78353192631c463b845506261f9415188771cca0b047348c8880f7194433594370ce619bc06c807306a20d340728031044e08b42c9813906a20d3c1a982a310ee0aec160807b1996346471a94351cd101ee03d8ce7196a39a4885929082730d441a78ca705460aec160807b1931039666786510cd619bc06c83790ce60e0c039848706a20d3c07281390f521fa40e48d23198a50bc94841c986a20d3ca178f2a81cb1a2c34e85a319263234a408c7704b2115456f407380e6093c0728ccf04b233ea09cd175199d01ce06086990d160e0c1bc834d06a600bc09080ed0286057c38684810272324c0398c7c82730d441a7942f1d31039601892ea81b319bc33994370cd6194406c8379070a0a441c18387027203946348c5918de50e4795807b18b6317415d89b081cb0d441a781c91946039463841c986a20d3c0e48c8d1e7e1ea43d0885d1cca080431141c9806e0d441a78261285e47f418784b922261f9a09ccc9d18c20d441a78139191a3cfc3d487a110ba39940e48201897250bc72e41c98272414469141398b261664a228351069e31ec072d42f1e2503663398cd88153248c48f85cf123901ee380844f10ae18a203cc94907aa2542039c44f129501ae0398b0b00e60eac035812880e3263c4c88739132501ae038847508c20724035840108060fc420292510a820892039c12100e20d94038807b08c611cc035820100e61b1420083f1080a0eac1a680790046012402283a314ce1a3c3bf85a70cd20bd414d407980e6036407280270b1a1b142d3807900e60364072802700d601c403d820108020fc420280a90c3e1dfa054c5f70bea17fa03cc0e900e201ac03c8403080a02a203dc07106ca0eac03d821700e210041f8829e80f70eac06c80e500f60804038840107e20d3409c845f042a087c30593c126560e8ca31421f8962085603880730d8a08542c685a6842b10041f882a082730f7c243407b80e60eac10f807700f6099c271806b80e61b14038840107e20eac0ef82150272087c12180e501b20f0403b806b07be009c243858d1d02168a133c3330bee121c1c4828a82730eac0ef82150272085c038840107e213841e084db149104e6039807107560d9409c8969046b12c4244413980e20d9410a81df00e61b141d582670272121c21a842d0469099e34793c10b4504e603880d90756117c072932b02722c0411a42478e72249a11ac20100e601c41f8860b0d8a0d947ba85a2844710d41908486842f10d41918486842b03a4100807108020fc439b877105a2085410b8533044608d436a861d158a2d245a28b23168613a4215862d246621f211ac22305a2085c29982150ee201c4231873701d2080420083f1265608cc1e080590c3a2b145a48b45164613a41d285df0dde10ac43e88851dea1f7438d865704cd088e0ef83ab02520eac0388463069a397c16882170a6603a403b897500e201dc06c80e50756090c23182d1042e08543b8873703be03a41f883d3044652bc99542238a66088c4be8b8f085618b477d88032275088e0a4814d18f1085e10a877100e2118c39b80e907e210141e983ab069a085c5cc8c1b04462bcc72f8c110c5a48f2111c07107a610140ef80e90e6e0b4410b83f117321dc460d82230fb6080460c8401168e085423183ab060e0e942ef812900b2099c119823726561b546084217842a1dc43be807108c61cdc100840107e210141d58217164e2e845d18247046a2b62123c071080a0fc410b83ab04862e4a10bc77100e2118c1008405042e315c123932b0dae1424612424780e210041f88540842f085416887710efa01c423184730e6e0f4c10b887d247a080403884050c62)) (q (ReplayFast.packedGroup 6 0x15647674907a90a520a480c8730dca3a9407948ff9d6e3762479c4451d8d239e4738e2108aa37da473c44f08a237d21f4c39707d123960b190a891c34af429c48dd829a376a46dc16f21511ffe3ff946691b3149c8aa48958f4222167328815276d21e613084e890df4214079486d8a2a145c57c45a18d7a16822a2c013001a3984732854490af0dfc779484980964f3228dd0e50a351c7616d871c900b056c0bf813c81a703c406980ec8a8b059491045438a8615145f048038bbe2f9a3f7c2b51c690abe15789328fc306dc4b247dda4c64ec440f471b8cae0ab410082cb00023a6a38ac2ed05460a741e182be8a6b14d482844e5876a1c6a20fc13f1975107622386510616243a1aec1f505760d7206ac7150a2a14645a24047808e035207cc437086a02ba074ced306d9036e07c84230fe503665ff80d9170a2fac2728beb0a2603a45eb40d997fe2fac06c851317ad03665ff8beb176a1d7428c89db0fba1aac1d080db01c60d645358ed1036a036206dcbff176a2fac28c89db0fba1aac1d083591da2203406d81b501c629aa06dcbb50a32276c3ee875d0742116420e8421083e2dec5ca834f01b60ed45768297060a2cea3eec3e114d6146428989db01c62f5a21ec135087a0f7a3bec40f20e90c961d783250901139628c89da81cf074c7b340db8a2614642868bd713b62f8477386d70206139407380db215e0e54a318b2087331df41cc47dba17a02c23ddd3d307290e661cc9240825b04b40d48dd08f5b077473b477da48a1fb2200c3a708021202124c6d504920e523bdcef925951de632382490c951dd65d78bf907ae2e423b9c58f004d1dbe82382cb099a436a3b5c527029e0ac499285388e3b0a8c9f58c4b1f611c6e11e840289d713ac35046f3986630d43a88bba8de326444c7875112b11bbe23a90328dcf16bc60e46c59cca183c3fb800f1d151aee811909e8d5f1b5c36a84a08d5303148f5469f8df6360a34ec03d1122130c2d793ec8d0b0a9c90f467fa49a375a318cc3b187a1d445e0461f81fe111472f40efa7ca03ba300c433086a0a8a2ffc5210dfe428a2fbc257005613a22fac38906f60a422ebc269068111a630784688bab0ab4739885510be39943d58e8b000246d2257c04b095e020a2e8d19b019e09aa1e4c3c91219173e64b92b11981168e26d84df131d16362938575235d15ce2b98a5b14ba1d0c52b45738ae62a6c3a58a7c8ae71d143ae8a808a83196c13091fe8a67514c0cd452b80aa170425244e9806e1eb224ec2b31e9511a6329910e88cb00dc747445f8036128a02fc03d24da017a216c27f233510ae38391ae884f2374477830b11c504de0198136882f0ecc3bd891488271104830440388824b921f4c6ad07c60d5a086c10d22f101ae07e806a87cf180491243df87fe44021edc28526a50f0607780f306ca0582139c2730092011c98b427380fe02041398e62877f15bca0741c988fa40ca09fcc83044a3184014808919b201cc34c868b027e338438982b50e0e055c04a87a10f4e20d40e48cf3287632ac29394b51fa2342c9b1847d2066327468191ab22aa33b20e4c13f19c2055c1128c6100520ad404a87a7106a1c1c66c80730d320e0c29f852127aa14e4685856708fa3db49d98734827f3364238822518c200a4062813f19e615fc9eb815f0222104c0f381c9030e4d8c64e413f869e0d4c1df8cab02b604fa1dfc14d0a42089463080290ad20efc37d91ae877f3364238834f069a057c20b43ab8e82279a1d2c60f099a20aa112ccd928620e9431580730d3a1a2c2d483ab044a33ec349865323ba30fc2d78cec87571a7434585a919b20e94315802f018601cc34e838509620a148f8927c874b33649d98d02866f424c3d043358dfe5192199c34f06a64692198c52120d10cbe08b88d8865322ec3fd4319896203049b7422da706524c5e7407380e60a944d841c98566333a03dc0291e4901ce0e4867919f6072403d8331065e0c6489e8ced03920cc418c807b169a00d41bc868b0cf61b9c194832d00e61a4c116860f016a194434e84c50b5e0ccc2d18ae509b6409c40e88690c6e16bc19a8599092e310436d8c6e866b335436d8bc28667072415b83318d3a1a2c2d083790d16072433d86e700f601cc34980b5070a0d3419a828f06660cc469193f319a90cce5ad8acd16362d842e8948c8663072403d80b5070a0de41a68335051e0e0c34c80730cf61cbc1988b5f163e2b3c470948c8663072403d80b5070a0de41a68335051e1a2c33d86e7017a01cc349822d0c1e194438c87390e860cc4630833315ca136c5634333869e0d3470d8c8d1a3600ac58c8f1925b615fc11f43318d161a643868b5c80f708b40e480730d3a1a64345838306f201ec33c867b0d261cbc3738331277e168c685822516ae2d7c5ad86350e8a2c4c1918b2c866307241a8834f06320a8a190c2c105a321e47a5407b845a183c03d81c90cf619441a8834f18c2320c64e8d0b00523d2c26680370f423c947328701013a338416082bd053501ee1c281c90cf20de414780730d261a2c33d86e70d3a168c67d8ae509be01ea133c52b22a908b60398d028393072403982670cea0cc41168333197508b613383311976099c641867519b20724039858305a208b402292e685a333640e483211eb63d341608cfb05a22074676909f19e5) (ReplayFast.packedGroup 6 0x2f9a37cc1491499193e32786f893cf0eb44f34b8f82a637ea52dce9f14b51d1e3a9874694ff1d5453f4b7d8da62df21aac38506a91b165f68f7a87b3022c36243c180660f02074c39701d10e9639b8b9a87330f641cc40db873e036a1c7c08b07490d561c7835495bb1a24280493b860224ea531d3e714c52b4e0ab91ae85f32b4c17c8adc970b10cc1924b63803a302a57dc3a70451036606c8afb26e2478a57dcbeb17d21ce45f34a99a33a2722549ca931b8237fc0b28de09527252c6d781671b5929065208a930eaa1d6c4d34a9392ba1d344af4a5b90e63aac1144a3b8ea628ea4d4cfb5274e515c3ae89a88be717cc51c4a599532296c549875d14b1296e3af8a5a953329f453d875b14ad26964d089a50e72268a541cc37186a1cfc5dd4a0792b62a0c4d149418bea0ebc503474592821d143ad874913511d164d08745134929064d189a10ea2256a251c52b094528ee3ac875f1795286e5fe875917f1282e5058a5914360bfc5204a0b94160c0c1808a0e9417282c1858a3a8de71bcc54c8c390eb62efa54cc7550ea61d345de47478ebe1d1c5e74a7f8e761d4c5e04a39a52a28e4a2c895c848f2494123892292872d8c53f8bef153101e603c8942933300cc068903926e918c6318937118721cfc5de49978dae4aa24a1ce35274e4a524a0c95b12ba1d044b045db80663d021ebcafb132e177c2ed899880f3250c03c83d707c62502195c32b02ae05346ee4a07933a281c1484b7f888a11043254a079cbe281a5bec6bf1d952db639185810f0d2da635f92ae8eef517475e8c330e8a2eea116d383045a3ae43bb874d17992d865f4874d17cd2d7e0688033225a03d2251d28b215e128a5aec44522612d6e006904e96af057c9424b558f4a223c83d494d8e062534228816328220faa5a4c14d0a4e3ce25a3c9dd1c5914ce29980aa862f1e9c41a8f590f4220940a9816f09960c5c8384b43801642a244fc89f07292d0601785d0862f433418b4b3f86be0a2a59dc1830ac12ce61bf84fe96070b8c39284671605046e019836502be046c6024b2d87c62fe2593c157029a36aa591cf0303d1202627884ef10112c86a57828a963f149c0a6916296370bbc7c08f1118963d7244fc02f2795021e1428e81010e3fe49e0811f024e398c16f889e949b131c0218a4c94b71d6452d494b82de252a58cc14d1fa1140e0868502962f3e5485c4b1383123dca586c4550af206ea585c25d269929360b28a4c9613058c583c4c309ee15a49464917922e3c1c4b64b0582a6476a580c71701ed2a6e01980f3283a2a6a57ec16101e92bee490891d0bb2248a57cc7230afa1582579c2b5055a3882578c14d1a652bbe0f384e503d52bb60f381eb09ca0cfa56cc27715b107de15e81f695d30d940af8c0a95cb092c2e44adf9d6e378a56cc0bf1e452b560ab814d21ee38ba567d2d11c4117460688026878707d482f410f86ca00cc0fa82bb121a0d748e791cb0786460420983a30ba203f4086810e959b1ca443a4acb9d6e312a564c72901ed2b1e2939314803b00748c64ac589e213bc4224abf88e2078255ed141222d292e6eb8eb71c31017e127805e84e309c41418a4a957745940b18562956b03440794ab39c2a45346eb4aa782ae4f52534c0431cca205404e8a6921e92a762cc8d388cef19dc88b41338266325254dd31f22d92a5e3838e34952b1214543895285f30be45b64a9184ee466c8c14a8f809a04da546c3c725b52a2e0aa91fa95130e244be4a8794da38ac2288e2095071cfc4d24a8185621c1c0aa9034916713dc4594a77820e050253ac4bf0c4929ce6d980b51c2529c63838f4e94df1584945855c94db113474e4a6b811a4432300c2e30c020d0219dc2b9067529a60b182c12079297e8738dd094bb192c053856084cf3c9413387a094a705346e84a5187860bac14f489f8746227a3ecc671275d12f600b84bd0fb2082a527c3e30a710bd62208eeb05e9293682d90368697166412c834a88d70a0c23546f985ca02bc79b802313b20a8c026866d1caa4eb47fa83410df2063c7e181968c9b1b543264a4ba1961f6a524c6ff0ec1291e0148d64948b055c7f8434b8c52001c1f1831286930d241a58018862b08f418a8288948709042f58ed4947f05cc265814d215106960d281af0356069c4d9476b8e0e1daa51cc73f0e8a269a3b7c60f0cae1dba518c043098e42ec00290aa94531cdc742424b848a092c0134a2788864f724cbc9970bba2682511c48b0a424022121c24324a928862d69446943f00848a983a2943b0f1c0ad929f0545286601e852122290fde15183f70539267e1cb899e9427194c7184a0d8cc23f1a02fc02900bd236e0a988da94130afc8364a07847a1922502c37f1f15280633086571c6d01de03b91f893cf0df41d4897c93b706bc89a49b187020e3423f41df83be39da4cfc3e3248126761bf838f0521265602c84b28d671c1c6c24545828a151230fc3b50c3d0d663598358839319c40e4497585ce2b2a4b4c3b112d11dde3a4897484271cf4109414b8766052a107c777041d099601482649317399ca1349878ada508a4bed3c11fc125d6328948e92a31b4497b494f89164c0a4a6c1552585252e0b98dd087e310cc1d383f1090125262ab819a925b111493249278d6a1bd43864919886a4eea415c7d11055242e196829c9213))) (q (q (ReplayFast.packedGroup 6 0x1eea5ccc4cd0c1e29ac6aa4b118f5e205c8b34abf8afe172c24484b326922c44a40857517c50cae6b980c526da4f6c1958d911b1e36342b4852120d60ac40b18abe86574f6c090936d1ae60314266808b1d6e15fc9eb8d8d00860ac46ad8d890656183c5cc42b1a3da205c77f85990ca60ac268fcea70bc52c465888d9a8fef05fc8ac8107052e0502314d1590c5215821f7c49d0f52201c42e82b302ae1c1c862862721d20fba319c48b099a022c293814d289e419c3d08e650fee18cc72e4d1d8a76436429c46598e0e2c6402e45e58cb21b6c2f24d1b9a76317c6318c589a3332f465c8c591be934562fb84691c4d087e10f8e269a2700a47fd8fdb01224fbc23893d703ce04440b18d1180524172439c659188d1b9643986e501e11266317849899a30acc7df4ccd99a2333462c8e1289d34e7c2744cfb99f2316210fc2b30b32495442a821f1c4533a615a809499cf2b8c26f891c8fff1ffc8f64c6b9afe363c6358d9499cb03f40944ad196ea2b441858b6a867b05bc672406b85ee089413b8031056e07d455d8f6906860cf434783a700d610d48244ce582ca356253bc7972836349a314c43f14ed080612c865b055218a4000820099ab355430790dc8c530964165865b055218a2665d4911cb517862f08d94913f07d415b8f9d20220b5c16a889e91e723cc2af4c6b8596183c6354cc79afe17dc6b94cc58a52122c307882093a714044e948479b2a211c6bf4cc185824042423c44f1b0915be2b788468c530804187800d0c521f9a479c8f30ab932de7468d4c98633aec4f24b119a5a125c6bd45e19a9a36448f685af0db620743c685e10b2630c47e942f985f22c42126c1f904992bb623e91171cce2bb265accad039107de0ae81f69967466c579424d8b7a0b541264bed84de0d023e9cf651c6918a63e98bec85631acc6c282b10c5116a6341868f0b52446a0e4c2f7044a00bc0e44cb1a2e635ba657ce3d00863712449c8091125287e0a190e71a9d072605f847103c2057c0908189143e41f209cc67108e207245b681390e1616aa55ec165266904e655e84710392160409c4ca9965a2ff43ad8bb2957b19c423e87230b022af2653cac50f152e4e15e8b92883311c415c8418994b516c94391d0994706541758e50813f399404f4b2b911e14640314b1196562c425adcb5b04151fe629387f8993300d41044b2ba1922caa24dc49b20c5308617b939f051a248227fc5b920aa308427f48658b5a2192366c7ed1b9d18f636686cf0c79325e0c7887a992b395433b466d8cda40724ecc2bd2712474238ec9d90e3930f661e90328cd31c8c334864699270b848a24a278da6289a647c0330ba132369268d389917059485890d69913045c4ea4c2d83ea49fc940902f23352aee80691bf1ed1146e93184f70a3528ce3448a3290231a1c40847bf8b0230b231bd14d1c41130624585270112183c26087bf129e218c40b85af222a425431b800b09ea1c5c55d47bd9fb61ef4976911e8c2b1854638441982b6106263fc26528d931f65358816952f1bfc54b4c7b9e1e46ca63cc2b518cd31de38b93ac97870ad45e14c73a702516a638c521215931be9268e1898db49346d94c699c2e11a471d48679b864e846e347eb8cae51cc165885f0fd63e9a424c867109110ce219843724b92d8e0af8b6298cf3c8425f8bc298bb1c1c3d487a710ba20d4a1992dc98b700c4135807c96c704845b14c59855a00fc0484c5385560ab46c34c4f894e3b5c81c4847908e425a01fc7a9007e1e82626cea5210a3aac74f90b4988f1b6c2cc8c46988b166482c4c438e2230d2611c4f7184531068c091ce96c70d945b14c3f82be1c4261ec4751c4130ee733942a985b05fc9994c2588da11841ca4b43829a3bbc0028b42982f160460b4b998e0e122c2938a6b0fee205c4188b98983b1bec3c24c1788ea305a60dc15f14c930660bf815b03cd305e09091d494d3131c5344c15a30e3cca316c02d23ad124e249862d0a9523760ab88dc9827441c0494c1182ba23ba009c2b300263bba607c6530b6530369cf8ae6807f1fa44348e65007d301e17793131f0130169588cee98070aa41568d72869719841a54821898620825fac2ef20352fc63d780090ff52fbe27680ee813f027c1ec4bc18cc22f022a3c1ed093d0d2e155834a813f22242a3809e97db09642cc8fa097c3465c9908e5097af439c9274bd5a1a23ef2322c6450f012e6e76b8b9b01e92f0e0ab91c714892f062cc917e977f05bc9634bbd822e3efa5d1c60f28512e864a78817213d2e7e2268edc973b14845824b9b9d8603b250ec6570c1e22a486747f582c6287231cc0292361004e00987688b1339042cc8e18828f05940a344af855a09648954237806209fc09084ae807f0ab432b860f059613342ea871b1d162224446809f242218e411b8589007e10c43fa4b99958e436429d4ad38e3617541279366953337cc0a98d7887f31b041fc4a7f94fe510c5df493f82ba29ea381c70315a524ee7c38e93154d211e423915c921f1d84284854a8eef1ddc52040d581aa2a623bbcee30e891c3ea2e87770e1e1d743a58c528e1f1ddca2e8bc90e862f121fcc6f707f21c3a20ec90f127e107449d493f92b60bfc49f4b9784ca3d2a39ccbf717f61ce45fc4b2d975e2cb45c14b95975e1d5c5fc4b9382be04849834a4d8eb6) (ReplayFast.packedGroup 6 0x39405f906c84e72bcc7a540fd8ca6130202bc0fd00ad07ce2908569178502fe56c80bf06ba11c415e827703ea4e1c20981f2843f183c32982b51f9107ce13b80bf05aa0b5c9a88e63206211dc0f484db238905f60ac81e6828303142c1867b15d903960bf8628814303940308df1005a346403081e501ca37c46ff85690a4200b40508d37006e2f0c51f81f31bed02860be84b1050a4e2c03081e502fa12c433c80c309c616141428ea905ee107c0728df1005a13346ff802f21721b1c233803506820d0c160844108760a940a08dd11296053405041f3a29a37420f2c06102fa03946f8802d1a3237c40f282f7083e00b429f84cd0c1e0acc65f8cbd197234dc01b849d05a22d643d487a10f4a1e9c16082cd059e381442e88071cca223c41a857d1f6e058c2b087270abe07cc27e8e5502ea082419d8df702ae1c1c32c86271ba2080c1f6925c82eb046408a83770f721f144008175029a196458c845b205507ce4418dfc83cb0bdc20f86790962030c14284e3271615f401682b30c1e381432a86ff1e32050c0a68a5f217105f603080e51be211a470040e59aca018603080e5043e07940f982cb099a21cc16580c109622c542f28e1919a6333c70f856f1bae00bc821817d04e507ce10f8d730bee2c540f982cb1b1e3654290865d0e320efc38c8521099a363427b854b108621a444443bfa7be12f48ee41e580c203946bf81e51c2600b469d8e25006e14842b48a3f1bb22f0c31b41e5843e2c5471585751c4a148438c81e51c4a133404584f70a96253c41e421f843e0efc10f83ef10b62f742c887a11cca22349ed8e3a90b71eec70c43ef9ae636446c7852107dd087e10f8d7f1a76345470941e5a7b6388a072c06101ca0794432885b05961334439c873005a0a9c1688d1a90e734e40148ccc90cb0b2c060878d896201bc49e41e581ca018420f878d1afe34ec70984cd00523adc6ec944f0f42399472e82c10f4e20d43d2888f006e0534854816319ba15fc3078b590cb240ac7158e21077a11d40af856103ca1c9c9e98f0e8f1b15fc06084b11e8a00bc09082730312158421c81e881cb1e3407283bf90b60efc15382cb099a2f741688d44877f0efc69c485b9ae617de2fb8d2681cb216c9ed88650b222f743d080e51c75219670d8e8d1c2d216e9ed87f79b1a32dc6c8478d80c2087c6bf8e131d6e34ec7138b0b1bb1087e6bf8e1327b6087a32dcbc31c4117962c887a11cca3a2c01a8f6289d3243c2ff44bd89ea21921f7c65b04b2133404582a90b323ea400484bc877f00a4274406185ee107c03085e5077e0fba319c58322490fbe33c80c526da18cc1f785690f1a148401682f7099a022c30782b3093a2d645e182d10f521e8495682c10fae433c1a08017114a093c3b482070b3603a23c6c679018a18ac92c8d4123d612ac2c187f71a92410c38c8655166e2fea1f7c02d018a13346a1860f05660b445ac82c11c8a0fbc9ac82b91c5d18ce70c8d390a4215a401b8029147e2f0c55943bf8bca19e406284cd0a7e15fc18c91eb1d6e18cc01683bf1a82377c1598fbf16862d640888163224a38fa1dfc679063215fc3c687f711060efa3fbc02d1a922bc430782b3265d18ce5258d390c66385a3c6c679018a15fc7a291eb06321334045847d243a4d6c72a8c9506820a9416087f705a22c446998527129d17962f2878c905f058c8218de68f7715a429093db1c2e527c83590f91bad1e36439802d0f1a3904290856924b238ec9ed8d45006e28fc5e18de3229a38c23c6cb990ad21e343dd85690c1e0acc2cc865324aa444442d8d49105e1b6c38c8a488f77122406284cd0c56160c23e867b0f7630c4152834105820b4454e865318511e362b48521005a4f6c3c692571c7e166432986db0e321bfc2f194170ec11e369ed81210ad214840628583208a4f5c0b1906b0f192e6630782b30b32194c311911110aa350c40a93db23da38e2439ce1b1c3214842b4865324ae385c9ed8d39006e00a451f881d98f22aca2f2c53f0afe12245cc802d0afe3adc06284cd011617946f1860f0566149c0a680950f521e8442e915520524e4471d81631c924f6c23e8d4503d204447df45e58afe14fc06284cd17da311c7a285e508e2057c0e493d703ce044475281631a2221cc6a445e5805a2b545f193db0bca1e366078e2c8bcb00b48f685af102e20747ed878d1f0e02542f28e34988f00b475b853f0ca2183c159859924aa444442f87ab012a053456a8cb515e12fb62bf853f018a11f433d8e6726b648744288be302be0ae45764be3805a2b54a458c0f1a7d2e6606284cd1c36292c30786530a4e495c70b93db1a72344c7908abf82be385245fc6ff188e166491a8c4890a303140378bec88bb1e1c22e87888c6700a431947bb818a160c23e8c31222d179e4d0923513450efe3d0849c80c30bdc20f806086570efc6ca40619ae60cac3dd80610bce01846c8867909564d243158d8f280e36522f3c5cb0912172c8be86531a4e097455f8d8f1b2a15a42c1867b185101860628eb70afe47ac6c8848922fa194c69380370056097455f8d950cf622fc6148b990f3221442f38060957f194c36d8d1e8f771eec6938d8d0116183c5608d8e8f77031475b857f157e364433c8d8d1e8a122c5cc88171622462c16084f50abe15740c181891caa0d0423884771896)) (q (ReplayFast.packedGroup 6 0x3554307808b1b1a2b046c791b7099a13046aa80d11b0a0554228816324ba04ec3598033056e07d48dd8f69079e105c1b480e10afa1c4c4f84057809213bc26681170aee13046aa8c8700c2320c16680591b22194c19d93d100ae00cc0fa833904ea339202bc033012e015a277c0611ac9015e0fa80570ba111468588fb6882f1acc6c28d950e22195422889f709062f1a166c097099a012405081170aee130401b80591ae632146408d5514ee00ac0688e65214a47bc0b4809d23821e643ce8163059a04ec7aa8f59229a050c7f684171b0913060a48c8a882f4ff45408a71089613c427785971ce90cee19d89d713da137446b433b8ca24cfc26d84df11a90ce601982b703ea3da42e891bb26d108de33c84b1278208da024c0491a4e320c64382d7818608de13b889e8093018431582370cf2349c6418c87018600bc25882850d8e0f6c271804912fa0ac685c8ea9005e0ce416b92230682105c2198afc846f349c6b98097014215dc01780c31b22321c641862b0562363402593df23ba08dc8f885a509fa09bc2e8927f1aaa0cec6c242b19b22194c0618097056252a42f082b908e60b049ce433b8b32194c3b54339867242e2132c57d1a8507ee0198cdd1bb23884068811b078a4a72035d06f20a501860d1809700c207ec03584cd067609941bb803700520ca42908569147e2f0c26083e50a8113061398e2119be338c01f43e585961302194ccf519e2316471242658676099430781fb00d613340458d8f1a4e35fc2908569006e411c32b8c6b0f5e160c33a8328867709940d1809700c207ec03584cd018a09e433c934f06760f9401483210e221094290856917864df471a44259c5e4dcc72243e5818a01ac6a1856f0b0649648f58d40864311f433b8341054a0c8219dc0c50346025c030826504f219e49a7860f03f601ac0458d8f1a4e361456087071b1a12ac9a48d950e224dda132c60f0346025c03081fb00d60cec1f2842506ee00dc01482651c4a28fc2a0d1b71bb11096266808b1b1e349c6bf8d910a42411c5f8887887cb10941f285210ad20ddc132865a86ef0ddc69d44259a4e35fc6c894bf0a810cee0d1809700c201ac315833b08e20af421292b68bab1bdc38686bf0d7a31ca212c2bd08e203142c1867b26b24d3c16b89e486770cec06281a3012e018403583e50a4215a42128711178638c471a82b70dfe1b6c52d89a68adf352469f8aa71e3e4e5a212c521018a160c33d898d1786284a1f2c60f1c8250b4717433b8c1e068c04b806100d61334045862b1b1e364429085690ca60cec15e83e51b2a296c37f87190db61d8444d87fb11863b8c46243e585ee04fc0af81408677194c0358d8f0ad2148430784cd01161acc6c2833b1b2a1c4438c86db0ec2226c3fd88bd1162136c460433b8a42183c2c1847d0cf62eec45d90cf10aa20c431283e50a7107ee0d1809700c2030419d81a3012e018401880c100d618ac0fd8237895a012c9ef91dd23e2332c03f41fb83f6068c04b8061006201ac2f2856f0a4208dc212456f8ade17522f2cd8d1b2232dc6bf45d59c5e38e472091ed1de2087a2b7cad31c49109671392571c4507ee0d1809700c209dc5c981a3012e018415b923123050796165860f0cae22243129211062244e477b8424817f183c947406b8346025c05f81fb0596079403584cd06ee130615682d086ef183c32b871b1e42093ca0f4265805221e467e8cfa83f701ac0d1809703ca02fc09f81fb0b9607f41bb8cdb19ae34ec1328029289e23fa1bbc1a3012e15fc0f2862b06ed12f615a8b9680d7025c0d1806a813f133404f44a580b23082233c48b1041116e0168b58888300c4626443b898643521f7cea50dc9093602a824c87db50dc327435586fa0d521ecc155129901e63c18078877f130c511438f82b22f5a16ac4cd07b107ee0fd8d3b1c4e00a475b8dd9029a4314127919b181e38820fdc1fd1d6e07ec6a28cf919fa31fc6f141fb899a18ac019857f0a7e07d416a8037005207ec1c78f4520224c2c16b843f13b2158456a88e4871f15fc23e867b1cce0efa0fdc0c50afe07ea16ac2b71d6e15fc6328af1077e296c6a485750dfe1b6c61c8c3f14f907ee259934905aa4dba035c0bf014201ac16580c10f1a00c40fd82378c1e175438d86571e42164c1278b631c5a3a3471841fb818247c4127871a80d70284167841f01423adc9ed806b1c4e3764711852724ad01ae9ed806a817f028405f823707da0e3c25586af1906349c823876f0f5e16b477f84a5094251cc01184f91b0a0f2415d81fb0d42167ca2d438f9b1a349c245838f208d0fb611b8d911a4e21e48238009071f1edc75b8d550a4e0e3a11bc0c1046e0cee25891e4846f18ac3fb82370d26477205fc0a1083e02fc19d83ed1afe15fc35443ed9afe07d415b857f1b22321c1df8d9514b615d437f86db18723b6ca2d8710877f0adc06293e286770cec6bf862b0afe0dde06286791e8a09e415b81f520220b5c84c930b0cee4aac21f8b3b07290cee6bf857f096618ac9a491ad00660b5615b930b202210fc18f85610aba2aec0c1869b0a0102fe20f80a1017e08de11b804b006218ac0608e6f095a4f7c8ee91f1254a4dbc27e8e5f243a19f205fc41f014202fc167c27f01824de205fcd7f00d718ac13b80c10afe00c415b81f500d62aec33d868f0d2a) (ReplayFast.packedGroup 6 0x15dc5188527013a388c5e18111095a012c8a18e21005e020c713824f0026043c70940a1a49a030c33981bf091202840178165028a15dc5188527013a385c71d8bc302220acc2cc8e2d1dde469c49880c917dd0286256804b09c6159c04e81112139004e2cc8012812301041128201014237649268dd7225e0acc01680c30ce6054c2bb83171bc202440df8489056e16644c494650afa1bfc6f34091856612b48a184e31bc615f42cc83351bcd010610080a1008202440c88d3a8123080492682010142010412592690121092e0c88a311a8102460b28145032234e46a2802d056644bc2bb85270f7a46bc54e87a90f421f2404840419bb234cc020867e841b051408b8029274a2af2048c6ff0e0a1f5c0484201814200fc6f28e29007e06446a380c303cb00fc2bb8a31013a38f408884ad009642720c8c1170aee027209dcbc31c5d033677080928143028409d81e5019a3374017822501a215dc0a991b71c422bcc5e19213096e14843d487a10f4e38944038e651eb20f64715857d0e46418c2b0810b02c6064487a81b9013609ac7118111006a12b404141e58276028411281e51c26521401780d10aee054c10084891c4e166428294651c421bfc0ae91531c5623b453c8b210cde1374531420182a615dc89787a7106a3d643d08e650f52201c66b8cdb01a200fc2e591431c4643d40b192e91c422f0c63c850507b24ff429286670b2e2b1443541e5a29a06fc33993ef22de19cc061802f01a20b6c74a93ad049607942c787730b8a011c1519499079a09bc18d83a3068201b47f341e5a4261e8401784ad27be47c4025925f09c6093c2e8855503da16243b48e18837f19cc06184b1050a3a049c58601217104ee0508225007e04ec11b8e288277028401f8e2901863874683857702a60ac472384890b3223b4282815d1c6502860508fa51a75028609d924d014104ee09d80a10ce615dc0a984891f4a351469c8a9d056644bc28294650f421e9c69f86ff106a05746a48a8514f21854132413b814249a433980d102a63e9469c8d41005a0acc89784c70086304c3d487a10f4e236c0b188071cca3d646a1813b24ba39a40ae83bd058234fc38383d907d63524223857d0e461c847b640a1807e3e946a3409f892a206c416851e813b05943de87c9157902460a98e61005a05948ec85450376204c1064061893a3f742324041822e334201fc061007e01040488dd11aca149c156814d01260b543d0409180c200fc0208097014207d401985d1006a3594266808b055a3a2c3d787b51fb63bfc3f48869012602440ab800903ca183c816404180c200fc0208df480af015c26e84e117a5015e60484df17a100fe04e8057008218ac04b809f037e00fc32b82010bca4774256804b23be16b45a08cd484031fac2168d84807f010402b809d013e06fc156803e837f0ddc693409f813a015c02081bf013e300c01f8d730402364204fc04100ae02740df84b10596195c60187eb007e361404f88550fca39cc9c8830f0b26365412786750c0e16b48a68cd4813f320c64384cd1cca3984413809f111a222c6c78d8d1092355201fc6570596133490987a90f4221a4732863d017e223401f85ad23ba33aa0dfcd271a7200b468d41698ca6266a04ec0411afe01040b4804100ae15dc04e80d11a7646dc43b8af31c42388c909889518f10276020809d02d337643079132813b15dc020805719b234ec66e8e130c1e11a48978e270f42027463880431c4a2124711409d9c2644bc3d088151cca116c71584691c4e00b466e815319b2133446d90a90652058c424857d25d2388c04e855f1c4213d424c8c7880af01840b480571ac905a608b80570082331c6bf90470f621ecc4478f5900c62a2c127919b1b09015e0208061099a3e941f28df4809319d49e1404184ea012402b8169008206fc307865322663c8469991b71a7d09d6024805702d201040df860f1a8a09e40a98577226634cc019914d201a34fc2c98504837f06fc02b424d822e15dc7c441bf9f4a0122020c04900823e9402b416980b205a4020416d8faa49520b4c2f7019b089411b404184ea012402b84cd0116183c16682d70cf2054c2bb91331a7200b489782b308b61e843d38c6318be34cc6a48e6518e23d6441a81691a8615f4891914d1a7e1c1c5e193fd28ca12ec292852309e2165c34080cd0672138c12681b9037e05b422587fd03de010400c424d8a16145c598888317d22f645f383271a821ad438984fd0dc6093476643398956220c6a042d784ea3512166c0610c560b3433c82850b520ac606186790962138c14282f7044a0ac2166c04900ae183c2bb80c31c3644bc22d87a118e23924720867b0afa138c4c684ad110a38ea158c02f21720ac48f88a88856f378c8558e3a84eb172c02480570c5609d401782b7009612b48ef85d10c1e11a48998dd6856f01242e5805708d2194c63487ff0aee207213ac4691a71015e0308275012e012402b8e01014232f465c81fd26fe12f46fb427580ae012401b809701420184266860f0ca609d41278f350f2e39946608e5c84eb00cc8cd900d1bee164c15a911080af025c050806100ad08de13b80c3046e2a4202bc2f7083e32fc16b8d3680930b3402484cd190613bc08b85770982321c6aa805704f20ce4030804900ae19e4166827909de133408b85770982))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c07b8151012e0bdc023805900da29b40638069037d01b6337857d018e138c1f2819e808f054407b801305ee025c0418047018e01b42428a050cde1c8c2be906309c6191c28084b30bde3eaa036c19f14da06fc17b8069899e2a52023c15101ee004c17b802f008e1214502866f0e4615f483182931232191c0838eed164a3d9c079404782a203dc009819f14da011c0b08d4f11c6134c52a4047802603dc0a8819f14da0bdc03684d309ae13640239173057e2ca2023c0d1005e07d45a08047006a01a40338205210a2d7c113919901e6050c2f492430c92157c160816301321ecc7ac82158aee06ea102cba723423bb45d2406d833e29b417b912300da45cc7bc406d805e07d45a0804700da257436884410962085458b406d952a133c03689590a32233a0cfc66f0e4615f483185611eda042c820408385ee067c8b982bf0106031c107820481070bdc15f9173005e47749ef804b228612b499386d50b8213f473d84d709b206441ca81250106426c1db80d516d21e245368b28840b29b4a35419f85ee067c0638d3f089a083c242820512a5083e337857d07ca138a102c4cf037f15dc4ac419f85ee47749ef804b228612b499386d50b8213f479d8395143e448c0b0819104d629b47dd41918e56136426b8b7f0ac105be0b08d4f11c5054600980f702de38bc2268151049a363a0b7c1510026045c07b857102de49d43d787b31fb63d640de844d1e7e36120a8c19f01ee004c17b9173057e05446a182f7012e031c0b788f91f5a24a422682cd1a49054600982f701ee0afc8b98205037e38bc2268d8f02a2024c3d487a7100e3d642bb87070322474c1f58163284106fe1668bbf037d081600980f727be450c25682051c5e15dc0aa8d8f0b121412102c4f5177e43bc6c2419f81ee004c0cf8205041e484c18b8d42841f34a45df8d24840b0bdc57982ab1a49067e01980f70026025c102820f0502092c0a181f5008e067c20b92130f520c5c4038e2f089a1c1ca1083ea84970814140809704950a060098281082d092e0fa8033008e067c75a420f8556314c8798e2e840b4b349ef419185ee11343838155144a28dc3538a2c81ef004c17b8097050e031c07b8205229a064419c824b1f4a34ca0c8d46f055a15dc1dd81911a8a3524330866f0afa2632102c0f702a60a1c00982ad01260c5c8a68de10aee08346a140f780260bdc04b8287018e15dc8a6833d041e08143358d8d24b603dc8498d950e2e226422a86ff0cc61d8a102c57709660812107c013050e0bdc04b80c7229a0cf410783398cd60f62107c013050e0bdc04b80c7229a0cf42bb820f040b25942be8d9508aa1bfc4a9896f080a0fd42048edb128a24344958967040a35ca107c013050e0bdc04b80c7229a0cf42bb83e51b2a115437f84d10cc6256c4d185e7131a083c36d823f06710f9633787230afa126c323433d85ee025c063857703320cf420b89030b0a19bc48286611b2212ac47e433991d60ce42be86610cc6369219cc8eb09b623ba143c01307ca0a1c8a6828182a60ab4a3780930f420c5c7328339050205945188eef089638fa140cddf1bce010c140433982a60ce45188e38885b24341a7810e850f0f94009914d085a12c433584171aaa320c0b284651b2a012439182870afa15843bc906308a24a2a225c00b050110b62bb83d3007e105c6aa8d911b1a059423286610df2365491e866f0e4615f461b44179b1e43cc6c643e5802647749ef804b228612b4357852b0b7e0e8c20b83e509f2054c017857705ee0ab404987a7106a10b40b2809d1dde14dc08880c909da020c1e08b3f01e510b60a982ad01261ea43f4946f1bc6379c330866f0e4615f43cd8cab0e1109ae337826a87cb4f7c27a84ad082e43bc04b83a32286004c17b8199290e37840b283e50aee2ab42708e410cc22ac220bc3a3095a450c9ef8013085a105c22544658292500c4198b0c88a313645bf44178aee35540b28d91082e19842ab84d917c9112e02584ad0a560bdc01791431cf61abc993810e885b025c1d193df095a450c00982f70332521c19e83e5082f15dc55684e1156219846c843e5895a14ac3579143009600bc0878e7a874703440ae8dcd22a60e8a1ecc4ab0b7241549c684e287772ef469943a3805e47749ef86d50b8213ec873839486ef137426f8ab88673025c5498c131bbd0cd65638833028d0ca648288f7061623ea143c1250dc60a1c1af846f07750c9e4dd8aab0362280a16bca3912121bc216ac66f24b50b3618b9212859715ec7eb42b7889a4b5a140c57d0e463dbc9a2856084eb13dc04f422585b64fac2c78e948123030c33984ad27be1abc8f884e309fa155414082df0c95004e04880131afd02460488225002609d2158c65f186648d461a4275807e364c3398c87018615dc017804104ea09ac6c7816f21e6363473784ad23e212247e98281155e2dfc25142759b22030c6ca865f0db609942208bf704df133c61942659ae61224132426b8e4615f42b084e30ef2418c25686470216528a132cd911b2a028632f88be8123004c6938117006e00fc6c985770f9a3554050924d1b2235cc0488201a29a3612050c03f1b264934693803f1b2619cc6b9802b014249a46c641bfa1e6361a050d26d1fd502462cc8e8f15021e62020d24d037d004e1008041044a02440508cdd02ca) (ReplayFast.packedGroup 6 0x1b6c5708eab17cd09666c8857f018208346ca85750dfe1b6c18d8d911ae63f4c244825915ea3aac615431b888230e40f0871083af363c2b48d8d113a206c420843b02c6527c6aa9043002505ce0b982651afe0a14693803703ae35cc601833d209e0a1c3cc85931e523bfc82c8d9483af004c1328173190e320c18d84ab244e0ce4077852b0042014c79481910d661c44423900f03ae2eca18dc01304ca35fc0b982851a4e15fc6418d910cc2098418d85751b2a19bc39183e515ce25048a0431b9a4e35fc6c882610cc215fc6438c830636365437f86db03420cfc26f852b15c23c1c5f3433f95ee3aac619431b8afe19bc3918af70526267490d914082e70994142817306360cf20b9c265050a321c6418013067e00cc62781730cd612ac91385b901de011c27f80531ce228cc362417384ca35fc6c78569050a004c19f8d910cc205cc3378d950dfe1b6c1bbc1a109be2fa491a8be68343264491a898e82e7349c6bf8d9104c2025c6c78c8719062f9457b898d0bea26744cc81a11aaa05cc1bb433f9afe160c6ca86630dfe00cc627833f077719ac023433f8b0636546938d7f1b22098436d81d909c2136c48b41d98b06179c0ec84dd07de2fda19ecd271afe36441308d731fa612241468ce7178109966438c83002619cc062833d04ca363419f8d8f26de12cc19a8d950aea3adc6aa83a71b0a2b1c74a8a2110610e9e2bf80c5162611c49eb935b02460b7c3364265802603143398c8303ca36441d3857f041e3654132865f0aea1bfc1718c42874f004c0f28d91067a349c0628673190e320c04b8d8f0ad249346b982651fa6122412e858308fa2c0c57a9141023635540b98ab71e06491c253828e8237056475a8aef03d6187c324406d88e20af408d806c868700cc627838e867b004c06286731906021c6c8833d1b1a0cfc6c7857f041a36541328441294d0cfe26585690a42227427b881b108231dc2a5433d895a39bc9a48264866b11f433485ef16d90c6e2558287059a13fa18bd4612892074497742f98d7a3b6217ac6fb0e0e30f2171c57f0ce63d140628471057a4d6c03642cd8d12415a143c4ab0a5616e433590a11cfa180a142d3db00250a0658a866b096201bc3258ecf0546008c7b1424b80de1922043c6730182021a113c6ff0aea14d2106c0c104190856335831881df00cc08d80ee841b2c5413542058afe2c4a0f0c1210066057c08d836515d2512407880d300424f2435f8c5b08c24b840f041e5818a19cc255833926924e4a043c4b1010d06660af915081df07d415d92011881004e009803f01de380a0b2c4dd15ed054662885a317f9051e0148f3f04c22d52081d4b51ba103be00980ef1c02040c69b80971aca051c6fa80c71e7e1e843d2888f0cd600dc65d8cbf21263cd46fe824f0b72489c25583391ce2182c85784e30dc616120a3c013020634dc0778e010cd649349348df11bfa0cdc24e40ef8026359400981031a6e00dc0308df1249a03bc6fa41038026040c6fa81511c0219ac8a18d651bfa051c6f883370b21051e00981511c02450c6fe81031bea3594156866b066e051a0a8c013020637d433080971aca0ab40a88df1292a16448878f2b095e1ea43d084b9058200340f6885d1cca0a8c14e809b20b20afc70283c71ede2a4a0a8c013020637d46b282ad0cc2051c3d487a7107620d40a8866f1c0a15d437f86db296a1d946e891b711cd05460098d65020637d415681470f4207d48498dfd009612b459a82bb1bee055c6338a6518ba145406b89d6828f32fc0498157085a37da081c0130ce60b6c9d680c30206380492980c9050a12c49c78601010a0d043b884828207004c6b2924d1be219cc9d68cbb197e172c24481470fb21c946ff85690a42040c1128bc31bed040e01780c3095a4f7c0a881030635051e70080a11c0903de37f865f0c4103be79f826121050326061935681331af42c585a680d306944d6806913fd01b619f834305c609a2023c4ab2725004e009803f008e01b404c80c9055a38cc6a780930f4e3d642bb803f028e3792064c03f1aba362c2bb8334813301b40238013007e364c5c7803f1b260ab404987a90f4e201c7ac8099089a03240b18214819349741de809d8e0e0faa04cc03f1c6501b68a6804700260bdc01f8097013203dc0f280c70aee081411381650f7a027451887c9107a2c340dd844700da03247218e3d041a392a064c577013a132c86f850b25a501b601782f703320bd403682ad0a4e15dc7778b05019213b428b80ef01e62d4c17c83e71661089e01f8de4841b15f42568aac840b00fc0238d9283cb03dc023914d007e026400981e50aee0814113820d1a8d089e2bb803f1a6a51bc08b90b31bda23542be8dea840b15dc01f8d5d1a56059408b90b308ca089c46a41e58aee00fc0098047229a03dc0178151040a092c0f28de4849700fc6ae8d9902ca43cc4818465044f367c2be8da6840b03dc0178151008e453401f80990026058c0df81e51bd20ab460941bf807e364a0a8c4ad20c903de023914d0aee044401f8d93013a379204cc14902a63572041c153019901b62be855727be3932034c111036e0c9a023c01305ee025c07b8151008e1214391857d00d21dec2b0406985ee12142be87230cde26c421990631ece11fc1be83a707661dfc5b482f7153645cc15f80d4808f)) (q (ReplayFast.packedGroup 6 0x42448b0409b8afe3d1417b813f1e960e9c69f8f87191901b60098043010e0314339857f0096015c02f8037005201b415282b3011e1e944478f35049e4ee2047c2f7027e14fc047944f15aa0b8c525406d80be00dc0098f4b1f7e1e943d38111111e20d403a8eb727ae026c32f806c813700a46f386591c69017e6a2805f1a91021e06286730afe46b423e83350272083c0cf406d8aea2632025c06d0026010c1068057010e01cc02582a5290a2bcc156803103ea0d741e48ec519ba4604a4b82e908260434751404b80ae010c009857f0182083410a806d010e012c04d89e1013e046c3d08e6514d243d432181631d6e04840f1815f2625046e29f859101262b540a681e11495027e009857f1c4e38ac36d809f0f421e9c40a8835231652d427a91591bb1027e37f857500263adc6ec814d0a4e52d404a88371062001441d8e61102a04bc3b0918b02c61c5c27a8ea2813738ec71f85750dfe1b6c0d0404b80e603042bf804b095a4f7c8ee89970a56081427e86411cc6316c8f09310810f004c021821500da03042bf936f095a01bc125858f05460a7475b8121261e3052036c013008615fc33991ad095a0854125858f00de01b432540759c9252d456f406d844a2b2c151405f8aea0992021c05700da01d4335804300be021c6a18e251c720cdc79f40878cd605cc26580131a82388c01b8029055a3cfc2908569147e0b443d08bc31bbe0b047328e2d0fea026a02fc013050201d2021c01300ea0bdc09f8087018a19ac03680570086350c71c805f1c8a027c050857502750286238934a813f149c6f0815901a2439c844405f898e0314335805f0641010e26580431a8200dc01485210ad228fc5e18b471bbd01d603a806d00ae028404f8d431c4a051c720409f813e38ec7138d45113a4ea479f409f8026046c4f0809f028e35040eb949f0a4231e4699906b1a7e03a60ad8e7e813f132c7158e231a7634f42ba86db293e13dc0308c79013e37640748e128237004c2c1866f023600dc0148061028e384c71185210ad228fc3ee8bc31bb203a60888ace814301d40368013018204840748e251c8219840ec8e45014215d437f81fa83b3160c337898d11ae146428a850f134225dc921898081d3004c06085210ad20764074826f293e2274835881702c63d548218f651bc6050c0cc86db07de168c90c426f81d21bfc2b48013018238ec0cc81fb8db6486426d81a083b3132c00980c10b0619bc0ec87172966388c71d866113190766337806f0c9505ce26580438a4215a427b8043092a206c4208b010a9501d60368057002619cc03a8173096646b203ac013018a19cc03a80a11c763904a4f85210ad2526c6f140a1833239142ba86db0cbe076472284411d3e028470c41998ad203a436d865f0332076613781c08333004c2208e9f01421eea074c5690a42004c71f949f105e41aa03ac2f7027e03143398583269211f4581806f1cce214444b811f00ea0bdc09f80c50ce6160c23e9045160601bc42886490b1e417a036c057002601b4023c4ab09fe1a5c3449055290e489c029801b00421abc29585b90cd6011c80d93931ce2191c51386c51e1e066438940478cd6160c023406d850a01b40748d451c82389c01b80290a4215a479f8a3f17861e946f18e31111e46dc9cf8f3481d303a403682850026076469d81d702360ab4330866f18ce352469f86db0dfe057c0d083ef09be2f9a0ecc013006e051c0148061027e389451f8e130a4215a46ec8bc303b1046e69d81d7055a198463c8b511a7e0aec2448a9d185103a603682850026160c4f080e91a8a390467e8e2719f2392401484cb0dfe0ab479f8fbf05a23c943d38119022a0b0c16386110c2620d43c58ac50bfd03a603680130b0627842b3828501d201cc27084db023600dc0a3802900c2389451f8c791c2637640ecc15903f5046e6a486ff0db625b491a896e81d301b4009858313c20a140748037028e00a4030813f19ba389451f8e1306863762074c0130b06352437f86db03b101b614280130ce603140b9916f01d201b46a28e411c9200dc01485210ad228fc37f87030236378c4c88e3105664f641fe892e80db0ac403685690aea3912158cd4903ae099637f86db056103a614281730026031433982f7034600fc39b847d01d239042908569178626344ac836d10e2199a074c0130ce60314142817322de03a4030806d0ad231ba036c06100260bdc09f898d023638640368e2f15aa4f84282411b805200dc00984cb0a4228fc5e1811b157e344a08dc2f7027e00cc0368c4f071e376a074c01308fa1cdc04b8d4303ae148408d9225249a122469c8a9d17722e240748d3f04b33e1c7498a4481d30bdc0d183d327ae03a435185aa823711f48b782f7027e1e1c9268489153a30a461585df184e2bd42e0915b051e046c59141d78ad2350a0b9c013018a19cc2b3858302e635147208e49006e00a429086ff147e2f0c8d78de31c62050c068847107960fbc1e287310e8905ce00985830ace03143398173099e197c4b5417380260bdc09f8d0f1c8a352429080611786387c0368e3480af004c132817303ae15fc6c68d7f04b219ac16a8ac91b2a198c2ba86ff131a30d438686b50d7e1a2461980570a2e142419d9195183d0966009826502e6075c2bf8d8d1afe364412c8d270966098416a8d950aea) (ReplayFast.packedGroup 6 0x51e290928882772a7c57081af15b504e630782b51d11047e32a900282371f4c717410d8c1e194c34e40f7805a03a2077c157085503a6159859902da0252072d4731e3e29c206dcce91d262b1a04fc5771f1902762d69168812f183c32b8f2080ab095c015888f06ea2d6a021c0db0085014e15c94b0808f19ac91384ab00361abc023803f062e4dba01fc66b244e16e4255802300a60154250804709f23adc2bf936f007e0644323872902b22822048c66b2286489c2dc84ab272645bc06380530942191c73884ff09c6521c3b686030c1608c4166408f805e024203ac4ab0d5e39ac1dd9227004219cc91385b91e7a12ac19c801b00a6128416f8e6b063a182c92183b910dd00fe01f852b0d5e489c736807481173524a378d3680c33ecc25f80f680bf054c5294043901644d201fc673235900de226809c802734ec69c84891a8a0a340258bc10cde3522003c10d00be00fc00380431a8e1bec0148007002600fc01b8e431d6e3794a2787a50f4e223c41a8b191e1100de003803f006e00a42b48521147e2f0c6f2914d1c65017e0868007007e004c06082851c7a017c71482ad013e390c2bf94ab0235017e01f8007050a38f400980c11a06341c0218121013e390c2bf81c90e2219ec23e904526b606244284043807e001c680804300be0434682808f1c7a131c0308e29055a025c6a38f991e7e0b447df808b0f521e8416182c70232045433a885d102a1ff47259161109e1b7482c40978086017c0868007012e00fc0478caf1c7a018400980c1000e00fc07284b1162a25942ba8e4a81cb00fc0038e29055a131c009867d013e390c08d8eb7182e1e843d38de51c662b5440a88350a4e1c1c68e409f800e004c01f85690a42527c83590f91bc9023e3288007002600fc0308e29055a4f6c6a38f3f028e1e843d38e471cca20d433a8e4b0dfe15d4a5a8f4918f237947db80e91c65018601f80070026031433d8f771c95017e021803f000e340400981a3012e01840868d05195e38f4263805f1a8e00a40478e29055a051c79f82d11f7e1e843d287a705860b1c08c81151cca205444788350ffa43d49319161109e05d430885b0811f00fc0038013011e390c75b8de5110651da02fc043007e001c00980c109c612c4723805f1c5219844d1898d0dfe1c1c2b48e4b1c66305c721405f800e010c030810d007e004c06084e30962391c71e8097195e340c683808f1c86027c6f28121039238cc3838237046a38747c385990f4e017c4fa409f82fe0394822847d243a047c428408f800e004c01f85690a42527c4488de5102e10647aa8a451c6501860218007002600fc04f810d1a8e018471481471c8e12ac01491b50f4e20d43d2888f0f423994156803f000e00dc0098fbf20f6413c0888e1d01de390c75b8de5296a1964725808f1c6503be2b4908706022f92030c03f000e004c04f8d47018a47ac72380611c3a4ae47198707056a26447df85190a1e14544d38985248625ea047c47502be0d940478788813f030425684e28087001c009803f0086160c27084db01dd010e04f8007002600fc2bf8583021a010c7148e4b0cc61bfc4d184dd17f1010e0098007007e03147218e3d0272010c6a34139807e001c0098e4b018a04e49b592170382391a09cc03f000e004c72180c509620664723410d800e06fa04fc013013e136c2708583000e00fc077d2bb1c95027e26b809f007e004c00385831c524dec725409f802600fc003857f0b06159c06284cf27b6364c7218e4b1a8e148437f8037005246bc51f8bc30286379471993d9208611c40e582d7210a023e07886b92486117c069408b800e00fc71481471c8d01d60778715003600845ab90ae80db1a242ce405f906a2c6202bc5211785012e1548c44808700dc9318817103e3f6c3cf87b71e963cd484382a521f9001e02b804b00da010c00980070cde19ac03a866b0cde15fc6a28d490db615d437f8376800f015c025806d0026010c2bf805f011e04ec04f87a90f421e9c42e87e90fae20d409c82ad002604e4003801321260432003ce65002615fc09d8029006e3d140458339095616e482a84fd09f2064480d82e90c8e0b043948bdf1cba12d425c834920a2342c6868159050e387c2c982570d0a082c0038627061a07bc4cf80db0fd905662da86e0827734ec6a482ad0cc615d437f8b5118ce30d469f841107fa29ec4028af0811f004c2bf92970e463ca404780370052027c3d287a7111e20d478482d51bbe2c6432c86fb0dde38b2047cd3b15e23504156809314d21e8202fc057009601b400980430afe023c02f8075813e1e9c41a813b0026051c03a413b802604e671594b511fd027e13992830135023e02b804b00da004c021857f013e023c16a8d40813f004c94b803701361e944478f35049e027c6599484813f004c94b809b0f4e20d43d2888f1f7e027c6ec82f51631027e014803700264a5c7df81471bc62c6432c86fb0dde38c204dc029289e3cfc6ec408f8e46004c94b8f451a8a34ec6308af11a660ab433080930a4e1ea43d387e9106a0a4c3bc86470f360b0417685bf0df63cac188830f0b4214ec69c8447049e13b45b692251e1e463a036c0130086021c2bf86730096015c03681e5013e026c1598c8d0052023a04fc0130f4e20d404f810d9c7e3adca5a8dde813f1e8440a8fdb1622))) (q (q (ReplayFast.packedGroup 6 0xc447778b050b2a095422480cb194d0aa60a98c1082d316bc0b4411f85ae02f4154838f0cf6138c1aa8c6518c2047c87d827190a6065480a82d9096609c41a0438f85ae02f41d39015071d0e9e16b9395023d0e3e6a084c509160b5c31580bd023e0aa415b8d33011a3524307817f1a6d0ade96d843f28e10aa616b80bd023e15fc9c28376828f183c6a184c90c560b5c2b385830552352438c86550a42404c00d802300a2140c6a0848b09ee22dc15b411f9a860b5c05e8d27011214841c783a71a82253c0a38583023e35220a3cd430a42349c04484c9071e0e9c6a091551062253c41e82d7017a0eec6a4856f028e3d9423893548777350c2908d2701120e9c6a0894f107a205c16b80bd0cf635046a1852109920b5c5ea84f703ae124c60f438f85ae02f41c783bb1a8634dc2b68d2702a6148404484c905ae02f4315894f25aa455441e8d3f10624d049388d490df619ec23987850e2e213497e85511a66058c7e643bb9a4e34dc6a1852101120ddc1d38d41129e4b5441e8d3f21a64bd21d3d26f05ad0e3e80a8d4086ef349c69b8377074e0e3c69d43a78afa3524699814505ae02f41d38831077613146a0887b0aae133c8cb43bb85ae02f46998527011a183c8aa9029264635020cac19525650e9e699852726810dde6998d271a6e0ddc6a1438f9a6634dc1bb8d430afa51bc6a44377828a159c26481670f7a1f2441e92d3219a412c035431d831e2be20d6c72f032a06b215bd08b0a950aa626b930484cf484c749927084931c8c52e42278cbe493419d84891892028438841e3811250020eec2ad0cae183c044802904ce3cfa0ecc6730681074616f833b24aa0a120e6c4c303b1071e8948735035b110c0574191939e2ea40d68aa88057095c01582a90cae2164739418385620bb419082d509161314893410989122b8a083c5371066522200ac68925e5004600a80112611031e1568af3229a0c72033d15505bd00fe17a84d909ae00fc06382b9020e031406081c703ba074416a82d70abe3cfc3d4885d00ce15d41748f2d05be195c6c186fb0a621e24921810880cf041c06282d505ea030416b8f3f0f4e20d43d288290f52217406382b909ae00fc0e3855f09ea0ab40ee811109b2019c88e851d044e0c8436c82e9252e1e2434f82de820f031c15c803f02220bd426c84d7061a054c2bb8067020e030c16a82ad056e469c04182ed0a4e058c9748320820f0c342bb815305ae448404f824d0f4e058c22388350abe43b429e914926ba0ba2063c03f05ea134c26b856900ce031c1868153173a01ac156802905aa030c16b40c78ad207441c7403f86720cd417a84d909a6135c06380c501820b5416b8f3f0f42205408386610cae198c14282df05d2060c15c9263007e0ac20c1d21d1e5a1c8c1498669039a060c7cf8248820f3cfc3d388350f5221741568375044e0ba408382b90ad22f92083cf3f0a7e041c1768ad518b9041e3df8321029a306a063c2f509b2135c18681530aee031c06182d5055a51bc04982e90f4e20d408390530a7a4ff488e82b90df60bb4190893f066a136426b86610cae0a1416f86690e4606442dd877f0dc629ba083c30d05ea031c06182d528de0ba40a982ad012602241398337066a136426b84ed06ee198432b802f050a0b7c8a182b103c60ae483186690e460a4c0c881070b7615840798a6f02160eb45928786818f0c342bb84d309ae322416b406786ee13b419c833505ea136426984d702220e9c0e8830d00ce0b5406182d7232600a48908f890f4a111c4478feb0562031c1dc83b5077601d4142880315c10eee19c833505be195432982e9050a1e24306860b0f0e41dc35e858b0dea13aa063d193025242bc93d406783a2050c17a808904e60ce419b833509b20bdc15686610cae031c049828505be019c08e81252286035c1588e9103c60e540c882b8874f0bd426984d7071e0c340a98a60871f0bd40e38eb506420534530437789b2134c26b8be506ea15dc297830d03a229921bacbe50a2a275a1b6c2d906aa405474183ed015e008c38e43698ce20b9479b80af1f8601340c685d6825f005425d812e86bb01448094007800e219a1a4c00718d90d0e0038b26867f001c5394133800e04ca19ec0070b9d0cee0038b2e8673001c65042d3800e0b4a0bbc00702ed0cde0038c9e866b001c64e4321800e36b218ec0071b510c6e0038dba862f001c6d9430d800e36ba17ac0071a990bb60038dbc85d3001c6e342df800e371216bc0071a5d0b560038db685a3001c6dc42c7800e36c2161c0071b910ae60038dc08563001c6df4287800e372a142c0071b850a060038db484e7001c64d426f86be3f141fb401d86d20072132c265138e2d2c28b8b3c84cb09944e285111689099628585091395092e4918305126908c64aa895d0a12255a04fd1210f4e3d6404f42058042006c07641fb804642320f2c089012a078e26184f70ad214843d087a7104a499c41a843b0a96184430990531eca14e421888932275015e2b6805682e70ab40b940c98cf2032208fc83d10c6154c88c811e83b313dca06889083830a5401341bf872a2a3c3ed41a18cea1b8c306419f8eae2faa0cccd930b5e36420c4c57d0cf6138a0bfc52721c2500a0bac43508861e1208fc60f023d05ce049816d8faa360a0adcaf10125056670084551c91) (ReplayFast.packedGroup 6 0xb54153831682a3431c002414782be02ec2c188ea819b51bc2b6816722be2e743de8eef019a1e8441e8e6100224a9c91e850b0a9d05161778f11015e008c026914d2591000e383860f0b661894001885482670bbc79980bb1ca60bc4057817b182a312c1e8866b10e900267d783fd2119000e00180092611046637f865f14ea3eca085c66f0491021e2be866f041e021a07ec57d049103a60118205026a423206dd0fb06aa09c2064c08d02fd021e25984e280df13140bf405d89ee234a025c4a909ea44843d28829111e15dc08b8f910a3e49dc2ef8c2e800f001c08582d51d6e012c0858320809715fc08581a30a7e023429382f5029a012c79f80290f421e943d38e61111e20d409994b505d201bc1428675010e12ac158803d22aa196402e82df05da2c6439184751839021e0858085807e0122037cf3f0f4a0cdc44782ad0cc209847ef8f131f8e2d2479a8119022a10840bb803b0f85012e08582f5055a053400382d701824f6c03782850cc2012c18b81e105da060c38382df041a0ba422087110aea1b6c0a8404b821600b4074862d05be1ea4106885d00960ba2037c10b05ea0c6410a8b15059e194416f82e9062e183c37f802d1e31019e26280fc800f042c03382f5000e0014142857f1e8a0bdc75b81c906860c84176806f067e00b4074808705bd01be090806f05ee04fc062902104ee400404284d10681019e003857f0216032416b4007818a15fc085853f000e036c8f582f5011200a415882ed15aa33a43d08eb70642149c043806681b7042c17a810b0052001c062853f050a0bb456a8c0f0e0e0b7c339808706424a5c11382e8810f042c06d85750fb20ba2003c10b05ea00a4044857f018a11c460c83210a4e05340a282b1000e0c5c15980950f421e9c8aa883505be52d404382e8800f042c0a282b10afe03142388c190642149c17a808905ee04fc17182df22aa500441894b5000d051608582f50afe03142388c190642053419c82f7027e47ac142814505be03dc6168316828b03142388673269504c60148004821702ec87d857f235604c408581870ac2157c82081ac8263061c2c08131070e46aca3f855e8263160405d929b294a02ec2c08187263a0b7463d412ba7563cfa085c0bb2631032e35a870c80af014443d919728a6042c4a440138cde0bbc8848c14800b015c0028d4705ae319463080131a6e022e05d82f322f60bc4029c46d0176057c787811f0b0607aa009cd27002600146a382ad0566051a009cd270116350c2b6812b1a6605140b3852900ae032c0028d4705ae3e0488487171a7200b404a87a90f4221747308825026215441de84c300a635045fa80128257015c065808b1a8600146a382d705de3e044ee9109078e1c5c69d8d271a723d5c151852102c605ec0f680231a6e15b42c884af0f42351441292270a9e13dc6a0405785ae04ac05d8d371a7e015c693412b9a7e032c0028d4705ae349c02b8d3702562c6a02bc08b00ae350a0a3cc8d1a7504ae0028d471ea60b5a065c4d1000a351c3378d490ce634ec0658d3f089e1c043358d450ca2022c6a182d70e2215ac095883710ba20ec98d80130eca17741778f511e622ecc5c28aea8257022c6a180051a8e19bc6a48aa71a4d032e0028d470cde0b5c6328c61019634dc05d82f322f60bc408fc46d0176057c787835f01e208144f480ad2312106a065c0051a8e19cc69d866f03ad022e16b808b017a34ec69380bb1a6e00146a3946f0195022e0028d4705ae022c065cd49012f19bc96f408b85ae00146a3808b1a76025c16b80052632351a04bc12b1a6d022e17780bd28320db2002cd27000a047c04b8d3a800b047c69d82d71a7e001405d8d371a4e054c04580cb0cae05cca3782ad1a92484c3d4885d1ce6080c5a882bb1a722a740a38d4484070b5c00280bb1a6e349c08f8d3b055a484c3d0946f1a92195c045808902a634fc2be83771a86056e984815d1155051e15d86fb14f6101c20683fb0f122e2c371820315ee0a2418a823b0545032e16b8005017615dc69b408b89b2001669f811f1a760b5c002808b1a86349c04482ad0196051c69b82550f4242040ad42558c1e047c69d82d7104e499c6a0913d289a0b0404e4147855a02242b682548197047c69d82ad0112350c29084c90c1e0b5c2b381471a6e484c3d0882524ce47d46a0408b9a4e047c69d86570c1e0b5c044808b09c62a346998af10a4e032c69b929b23563cbc1608d410e2e13144a7863a8197149c08f8d3b055a022416b946f22be35243d487a10cea217473091551a8a39cc6a08a9d10f6058c96c890c8117047c69d857f0afa022a002c11f1a76032c0028d430afe15f469b81d79a9204aea378d26800b136c69f80051a66349c29f81471a6e047c69d86570551032e69f811f1a760b5c0658d43000a34cc095817b1a6e15b40eb8d27055a095690988a71745075e0448d268257350c30782d710f602ac6a080351f7a075c45983be800b183c16b808d000a058c43d80ab1a8200d41df40058256023429084c90c1e047c69d8d27055a2bc481487a1012a001400487c081970b5c5468d331a4e0b5c87d8c6518c2032c69b818705ba30940af81e681970534293811f1a760ab4044865718c6317c16b915f02e61ea43d086fd10ba1fa48aa8e731a8244f443d84ab0582058c6a28e992422)) (q (ReplayFast.packedGroup 6 0xc748b58075031e3d1c1998007016239440578f970042008c01a804f009a502c0a183c7079a3f8c7d78485057e1c4426b84d909a60a941b094151dda2a6c08883b90182030c6b68d630e0232a2061ca8723450306002802901431e8ca344091939226d40d789c080eb003c0c78074811f003c05e8188810b003c0c794150aca15f40d64075817a40ea030c4631e29011e7088cb08083301c007403f855a085a01bc4ad0009003e00782f480330594573400f803200fc0078673000a00a401b80c50346060c290856901de0284176403f803200dc0d1808926da4f6c0c18285056214842b48ba105be19cc1a48259044a0bb201bc019006e07f401f8349001d00fe19a8237003100de00c830d066a0c5c0a9802d056602543d2888f006e001400790c7056201d40bb8284806f0c5c0168153056602543d487d710ba1e8419a8019011200fc158848b008e00dc02082df26124e4404282b8808f006418b802d0566054c04a87a910ba1f5c01f82b101861e9c41a8273066e0a1419d81d101ee01840f282e904d60ae201fc0c3005e0c5c19a83db23ba4f7c8f8833b03a2093c105808f0a8d006600c830d00320334048800f000a060c16a83171e7e095c3d0881524c60ac4023833b007d024607d802f01220c3409080c103060ce419a833704e60b5418b82b10a4215a412c82ed02be04540a6832101a20f140879153295e412208ac48b005a02243168ba303c9043e0af80c1024200bc0689043279e0f148a981791d92412207dd3db0619033600c830d019a00640c181f305d9033600380330122057c7bf8365236e466c15d8b9b1d820c840a68a2b146a1444284850d135e2c7c090813081230ab416a4037895612c40a882b080330b540d18091006e054c0448019062e05cca37802d0c5a1ea43d087a710ba20d408780fb067612c433a80850572148493891b9019a045430c82ed02b60c8207dc57702a61414a3280fb05da1bec16f866f022a0ae4391857d0f0a2d3c2038a78822b0b7c1768273066e054c29080cd03ca0c841d182b0821f0c5c31687a910ba00b413983370b261224166823501f6021416f84ff0572079415840378aee0b5408a815303460ab490987a90f4e21744038f59106a043c176803723a62b1c1de816328f60c82087c33506723dfc087859301f60b7a08ac2d503460246002800f2242431c08b87a5111e3f7c00c82b1050a3ca4048406980d2069419381b3036a26da042c08505d103ee1568e72818f0b6ca2893ac807f0acc0149105225d00e635a86ea803351bc174401785fe2b9a007c337001e0ae4003830d05be001400c803905ea00a488f87a7106a1e944478153007e005c60785cb062e09cc176809f049a3e447d18423049e098c0a081f7296a0c8201fc01705a900e600782b9000e0c34142800f00720ae400b800505ea0454174857d007e12ac86382b08073005c007800505ea00a416f86550b6600e4717828105860b4413c8679057a4a4c163911f0f52217407d85e280730b7c00282f5005219542d986ff007205fc88f81530af21ea48d7885d0a4e178c06380fb8b260a1418b8279241a0bb201cc2df0caa1bfc307800500f60bd200cc2df05ea116c007800505ea00a416f8183223e1ea442e8273003204e42cb8273030600a488f87a7106a1e9444781530aee027c7c88fa3049a03bc9fe842304a2096c01c8525194d006600282f5001e005c0c182df049a0bd430782b30052060c88f87a910ba03ec3eb801906e60dbc12881ef08ae3b4c103401985ea060c0a980190846027a08ac1151c5619e414341158cf619d418d40fb8e0a166c313403f807e138a00cc029223e1e9c7ac87a5111e1ea43eb8153056604540b8805b04b6115c407880d0f7215dc0dc80fb00321bf429291ae8033022488f87a128aa054c1598019101246a200cc2b3011212ec291801903e207fc422870528c9060e15c817f800e0c320b8c00d0282096c1cb82068283510422b4115873e044c4f5401785be183c17a800500523cfc15686571e423c943d487a50dfe21743f487d7111e188c0a081711e2e482412b830f05920cdc00b8207001a016c08b8f3f0f521fa432b920904ae1e94447802900b60e7c156830f0592183c3eb8f1702823c9437f8f2108b2203c08a87b8802f00a41cb817f002e1e3a0bfc39708b2203c3f88dce82e30b7c18b82f5000a3cfc3d482ad0cae183c42e86230b263c847bf82ec82d7054c04f4141858a094c18740178226480a007c2df001e195c17a82ad0c1e001479f87a910ba188c2c980890f42433c246848f002e1324434933d0fae1fa40148f250dfa1c14790827305da1e543f68f7f062e482412b899f040d003e16f82f5000a0b5426485210c1e02242b481410f521e843d3883b104a433c41a800f02d60ba437f86550e3213a20b5c521005215a407782ed0112183c23382b10cf605ac1428653117622bc26e88a882d714fc2559349061a054c04f9071284a2a4a007c0890c1e05043d090cf091a003c24787a7106a1e9444787a910ba148423382b104e60cdc014831705664e440e882e909564d241868153022e027c838826700b605c40b584f10dfa094481f41418a4200a42b480ef05da0cd4890830d02820c5c1598095029a4534190414182be11c415e836527d24ae40a085d482ef09747c8830c82e7) (ReplayFast.packedGroup 6 0x3d9472440b98a420cac6c94057801e0b6400780b5000a015c06c80b90cf602f489e806f000e19e408a40d9801e02f464940c9801e02d416c901506820a0c25940b9801e015c17b813f017a0d5405c9073072604e205cc00f00ae01bc00380bd08ee059405c858320ee1b8c0b840b9801e015c00380b902ca11dc03780bd0e221ccc805800f05060edc86181791b2902e69cd800e80df003c05e818680af003c03780bd016a036464180b909c63d1406d800f017a036487d80c91906065403780b91e8a015c0868d950dfe3afc0b4c8f300da1402086c00f017a0d541ca82e50cda11ac241810c8173003c03780c901b20b6405c4139801e320c05e8355190e0e5205cc00f190602f40ca90fb06aa02bc05c810d190e432a086c00f169a02f41aa805d07020a0c235834102c24cac1024057801e02f402e84ab00ae47aa064c00f017a405400780d9016a0324259808e819301bc06c810d1b26183c02e8139091613140b48d691ab603246d24169801e04e405e835500de036408685c702d2364a09cc00f00de03640868d9300ba02d46ab81831b2d043600780bd06aa02d4172808723d23cdc56680af02e224b432540d99b1e14fc06c41098a7e35940b3856d0271036600780bd00ba0b6474180af0046013496782a280df003c05e9015021a19cc33c805d01b235a46d18d5b1b2e183c046848b00dd0366007810d0dfe02f4084819521f619cc039865100ba02d4002818b18ea355c6ae8497254616bc3078d51102e40941348eff058203648f392f88317364c0c1c527011a0014a008d8c821b003c33986790cf6017405a80051abe369c6d2949d1b35042600790050ce619ec02e8679030604342688108821b003c33986790cf6194405e805d016a00146bb8d791aa235846bd810d0c1e1c64294856d06b9060e6ce8d691b4636946ad823f0c1e13240b393f51ec9042600781830cf202d4002859904ba04220c1c00f0cf202f41aa805d016a0c7c1478183015d04366bb8d791c3635ec0868d74830f01741b6418386fe43020bcc73902f230043a08bfc82f31cec3a68bfe82ef1bcc51d81770eae1d3c5e2417794762f1c3ae8c5082b729fc5414131801e0dfc1c5818b0fb504a60078fe90fb504566c88d8f022a365206cc32d01b104566c6810d1b2503a60cc8d8c81b3003c05e835506464cac7be8b4c818f003c05a80051c8a14846ca8e3f03c6392a05cc00f016a25a4785834080bb003c937805c80eb15a4290813080bb003c02e80b90cf602f40bf80b500ea068c785812908f2402a03ac00f018e02e433d8075017a05fc0ad835505ee107c087915702f6160c23e80af01d205c202ec00f018e02e403a80b5000a0364087805d1c72431c6c7405d80ea02e406380d9021e01746c9800f016a00148268e3c80bb003c05a800500ea02e406380d9021e045c05e805d11420224264860f0a42423c890405d801e01d405c80c701b2043c05a8005022e02f45ea805d1b19043e7018dff1bfa003c05a8005007a35943078089077d03a622e8e671f35036600780bd02f618ca063c00f017219ec03a80bd02fe056c1aa80b51e6e47a417280af0c9a058c063885306d219b4087915b1d9203a2063c00f016a001417b841f19da33cc2b891bc8173003c03a80b9017a19cc79b8023018d02e600780bd0172056c03a8173022a19e439980b505b23a0c05780210036008c0bd94130b0a1c4448084b3001e02f4741802305b2242c06c4173a4de003a08ac00f017a405400780751c8a02e433c80bd06aa171c5ea8177022a05e40d1817282f3003c5ea8d9b001e39140bc817b1b4a02bc16086ba82f3391427b85851c1a15a43734115801e02e403a8e4502ee02f45ea867902b61ccc05a8005011205e40c18115143238320c1c00f210238220bcce45034616141b5815302c6027a0bbc00f016a00147269263102e42047ed8e0f2242369a0b9cd9b1b4a35b427b85af17b6136c9fb40b9801e02f480b800f016a05dc03a817302b61ccc0c18005017212ac0bc8e3e8307003c03a80bd02fe02d40c4858502520ee41d8870e82ef003c03a818302ee056c3998173031a420400780b5000a161470181170af6061c4f987410e9227bc1d989d0831b003c03a80bd0caa06242c291eb131a235c5ea850f13010626840800e830f068c08b857b0b0a27b20c1c173017212ac71f800f016a001408a81799c0a431c6ca40b9801e02f403a8e4509c616140bd80b91f7a258c71f4177801e01d40ad873302ee02f40bf8355072a343c00780bd02fe0d5403a815b0e6605dc1ca8179202e1b5c19e8cc3199219546114179801e02f40bc817f801e01340c580aa82f3003c03a815b0e6605dc05e83551d9a0e5400786d10dae056c03a8733016a001408b857b02f233dc00792b10dae1c6468b803d098613dc1d5827482f327e44f189fb0e9a46244fe4177801e02d400282f7070e0de409f841f1a0604a46798d0b022e4fea0b9c00f017a40ec00780bd1d06003c0bd8075017a16140b8c00f2186138a0b2d3f9001d056e00780bd05c2063405741399b1e46f46c641318052238208ad019001d025e04b800e821f003c17281d881f7136c07d85a30a0e25e207dc5090a1a25ca07bc8d7119e0c2c46440cd937e144c4de40c595462ca40d589c28183003c17780c0818743ec28040c1801e)))) (q (q (q (ReplayFast.packedGroup 6 0x498c21d800502c607c2097c1e10ad207b40a081e503c606240e4814d0112148406c80011cc20b0c10b827102c600140978029261203bc0e8808b056505060f081ed028204640024141800220940f8816325ea09c40c3411981b2431c0b5818702c6085a06cc0d9016e00140bc818f03da02ec0f291210f52217410f87a71eb21e94447802902a6075c0ec8fed02d63e4408c84231f46098c39b814082f307b405d81e5016e00140bc90c7030d05e606c860f03da02ec0f280b7000a44843d3883500022094255827302f207842b691b9099242fc15982e703923b5c0ae808e82f312ac14485b70b7a16b413980d90c1e07b405d81e5016e001489087a7106a3d640a98001104e0b0c27c84fd1fda15dc0b5844702c6097416081190afa19d461d856105661c5c7f9863e823302ec0f281ed02a602dc00291210f4e3d647f6883505520b84a5a914d039103660e880d90232061c0a8c4ab04a504660f680bb03ca02dc0a840d983a207b405d81e5016e001489087a7106a1e9444787a910ba054c0c78259030e3a1c0bc80d902320aa416f8097056646e40f0425980a207440f680bb03ca02dc002816b02c60b42000c1ed10621e840f182c30002078400381e52242001412c827104ea07240c3818f28060aa405e857d00ce0742000c1ed011220c43d082ff03ca44840a9800524e207c41388163030e122c19884f70986000430b910285ff14842b48a450566078c161818902be0724a5a82a908ea160c17bc0bb26be079c0f5813902463c3c087804f015909d62588274810715dc89080830f4a058c4478c990155051e8fb8f3e823705840198ab48147028c06b40bd8afa02f202bc029054e046c316404180ae0102007c147001d047e08f800e838f071c0074145828a003a15bc2b7001d06b60d6800e85eb2a34007405380a6003a045c08b001d03f607e800e83f707ec0074133801e015c09940098012003a009c00f00ae004a179cbd5001d0bc6a3a800e84df09bc00741bf837e003a177c0571d59026e02b809a85db328c00742eb992e003a174c05721350b9e5f0800e85cb45ec00742e38a66003a170c057150d0b7e884800e85bb2944007407780ae01da16dc0571409077e02b81de85b3015c47342d780ae0fc216ad471001d0b467dc800e859f015c42b42cd80ae1002073c05701cd0b263ed800e81f303e400742c780ae1eb2162c333001d052e02b814a8587015c66c42bfa2ae003a15ec975001d0ae616e800e8567015c71042b180ae3d9a154c0571c550a461a3800e851f015c483428d80ae2782145d415001d0406080800e851351340074287a896003a142d453001d0a0ea04800e826f04dc0074281a1f6003a13cd3bd001d09de865800e84eb4cec0074273a32e003a138d339001d09ae958800e84d33c440074267a0e6003a12ece51001d096e7a1800e84b345ac0074255a27a003a129d1cd001d0946905800e84933d44007423f80ae485211bc0571e0108d602b9198844f3d84007422585e6003a10bc87b001d085602b8f32841f0bc4007420d9f82003a101cf81001d07fe7e7800e83ef3d5c00741f39e1a003a0f8cf85001d07be02b867c816302c400740a5814a003a027c04f001d0136026800e83db015c6bf41e580ae37d20f1c05719b9078602b8e2483b3015c66b41d780ae336a0e8c0571c51072602b8dd883670b9c00741a585de003a0cdc05708fd066602b8484832b015c243419380ae12020c7c0571c4d063602b82be83170bac007418780ae388a0c2c0570515060e02b82908303015c14440b7816e003a022c045001d05ee02b828c82f3015c70940b38166003a05dc0bb001d02be057800e815702ac00740ad815a003a0b9c18f001d05c60bd800e82cb0604007413f8326003a051c0a3001d04e60c2800e814f029c007405180a2003a08dc7a924d61e92061c00f01862f5207dc0fb12fe25c42898982822b057c8c240cd90da0332087cfc5001d042e02b848514da05ba081c6571c15011e02b804681b7003c027823d01590366907800e8193015c1be8389090d031e1c9838d033502f6007810b00b902d67d7800e813f18c404f874f0e861d745e7409f813e1d2c3ab8c56813f2f2c39e8bcc811f003c0539204810f015c348406f80ae37d41568d6480bb09ac0434057801e0bdc047813f017a0d5406c800700de015c0879073016a0014014805d019205cc029810327de2374259809526921e9c04f883501b6046c55380c6821f003c02b808900ba02d40028cf71a0e32b46628c048207003c04780bd0cf211dc141900a81934014007409f801e02d4002805700521094721408f801e02f481d809f011e01bc701408f801e027c05e8103022a124465f82f7083e19ec1aa862b021e43ec865808f10a6032208ac00f202a37f204fc00f00ba015c081805f017a045480a800f016a001402b91210f4e3d6433d80bd06aa01746768ddf0a4e3e3c04f824d0aee38e40b184470c7243ec055857d0df6262c0b84115801e02d400290c700ad040e00780bd00ae017405a800500be05cc0818e3f218e3812081c00f00ae02d4002808900ba04548908dd11bfa040c293836d106245547014115801e02d40028057005201743d087a50f4e2054447883502064d04a0190ed096e3fdc6ef410380ae0174081410d9cc204bc8a340db9c82) (ReplayFast.packedGroup 6 0x2ecc17e86190cae2eac04386611c924a1c0f18a42810f1924144808720fe3932047c4d709a6039c5d480b702062ec43ac8b6b02122eb408d8bab011e186c594408f81ce134c05b84d71752040c5d88b6b0eb204245d6811b175617643be8b81011e02441e980a88123533410a408f81ce134c05b84d909ae2ea40818bb10efa2e041cd875916d604245d6811b175652b443f8ed104821a2c34386bf174a04a407585c902aa0634020827d011e0242075c0e709a602dc26c84d71752040c5d8877d17020e6c3ac8b6b02122eb408d8bab295a21fc76880eb0f0e1c440aac3d306b104a612084d90b8a170c075864a823717ac17c41098c5e08e42e9800105fa2ca43be8b8121d621f4425922d0b622eac2c3821d2659040e5b580c3175a0004317823905fa2ca40818bb3043e2ed4084922d175608742fd8488821310bc42787e305a5040e00082fd1652042410e8102821301fc2fd81038c322eaa073c4d709a6136405b80bb01ce2dbc0848b7300020c245878103076e046c0c6817b03b20ff41fd8b790a6228f208dc309161e1d7c0fe8219043a2d945b883970d62173408d83570c32195c3f68ed116f2212c77a880d043e1b745bd8373226e15b438f411b87a60f541f18b6716f21ad4a66410380020c245878b730c922dbc3af8b770ba6046c0fe8219043a2d94301819d089a040a08dcb0f0512192403f818d07a6046c5b283f713ce07e40bd411b81522dda084c4d309ae039c5b7875f016e09040618b7702120aa41848b0f023601fc0bd818d0b960ea41e980a916c9046e1548309161e07f410c821d16ca2dc42ec92f1033a2de41e987108213039c26980b701862ddc1d0824109ae2dbc3af84d90f121e1c0008309161e1df45b286ab01d6290c5b885d9295a21fc7688109147a104472c81fd06b504261f0819d0a3207f403b89cc820f10f42088f311cb103ae37a80b709a609cc12e855b2252054403f821b0422127a073c303000103963af8a4c81c305dc3c482a8818717c406140d793ae14645fb401795a2035c00b8bae81af0c041818ada81ab2e543af87531765030e12083b700b1027626f84dd0e1d02463268128811f0f341294085834602140aa8201028102162bb8001016e045c6c7808509da023c6c881c904b2438c3ce81671eb235545458d8502ba4a8403f8a1509ba2842047c1a31b1e02dc0478d55021202440a884c91b25023e04284ed1b1e000405b8117018605446c9808f09920272061cd8f1b1a498c87f881b1ae63d649508a8b1b090276255825d04e6058c27a89868123045c0d1810902ce12ac4c384f504e5023e1608d8f1b26000405b808f0f9e1f1c434881524c63634255809d0511023e05380b715164ba46c240859b1e15dc00080b7022e146c6c6805120a6041c41c8d550fa2034454581b91b0a058c0ae808f016100560728015008a02dc13c401581ca0a0c07281731e8e0b14060800701a2005413c82eb050202bc1e683cf0036043c04280c31dda1a24a6680d50122359206ac3b9075a03ca048c279003605cc15c828101a2089c04882d5056e035453380e701e503563c484d112ca254c0d788fc8123001c2be84d503320b84520808712b50056072822702e6005405282970532035c2e88c8f09ae03ac02382d501aa08dc0cd81170121005607283cd044e05cc7a382c50182097416480b106fa006c011811b01c20ee41da84d309ae136414e855f12fa08d400a91948263182426f8604823703940b98f4702620b141e682c904ba089c00382db031a0d8408d84d71dda157a16dc0e502e64e64058419b800e3592072c0071a9e0584072830d05b606640cd83150afa0c6408b857713650c6600380971ad50ac61588033008e063446f42b181e203b406986c3003a08d402388de8337001c02280b7005e0a14158819b075e01f218bc2691b250c3618c80071aca000400381611a9e0c3418b43198002001c0b08d4f1aca135c18bc57714ae11346c2431587620f72186c57d0215039600080071aca36142bb80e50a4e355213fc031016e09fc15a808085ff011405b80ac8383011401781c101590b46022802f015602b40c1c08109ca00120c0c2bb03ea329202cc059030505ee02c818080ff01640bd400580fe0012040c081000901f603e8004824f049c002411d823a0012092c125000909ee13d800484ff09fc00242b589620012090c121000900be0178004816f02dc002403180620012059c0b300090116022800480a70e04029410b8346042a07dc4db01f5041e2b4810684df0d341374003856a000a0acc15900010a7e252800084eb3c4c00040cf81a2033a138c1c91f21098e2b491bc81fb19bc07e426194020aca12ccfdf0001094e0d2821482630e1c098421f8ece249a0f8c0bb154907b60d2829283c7069480d41e19f32000203fc04500fd0206022808080fb011403e41d983664f4a0ebc1a5053d07460d28f3083930984000418f80a212a20c3c26b19dd05e606482cf04a105066aa81491ac904be1d781948233134414440cf8042033c17140d9966648bc057400181b204bc00381e50002061c10b816304e200140b581ec800304bc000814102e607240468527023245540e84119825e001c0f280d903da0464002804504d105060f88005025e001c0f2811903d904be0008825102a07842b4812f030e)) (q (ReplayFast.packedGroup 6 0x24ba089c0390e6e001c000810912721b4c76780d9044a0b948988937074a11b420a892907520eb43a8824a821304242ba892e8213042449984db1255042639d87410e9224dc49a9237125102d605a802304d1041e0fd8268820700a474b40ff81fe056c3ab874b18a903fe0ad8bc90e7a2f1a079c73d17510106337804081d70ab450640e78b6e0a22072c92f119606dc49440e380620f0a070c0a50eed035e07f83dc81ab00bc03e40cd8a92150c5ec40c581f20652061c039050a4a2c05540a581f204ba051c0bb005e048403e4091817601140558165050a00c401582ff00720af4087928b0da24f24090807d10c2099410c81c501e1001601781210009014e05d80392792014c1334079861e3cd41608035015901ce0c58139015d01368a6801480730b0c0268143007202ec05b807300f2320c65d802900d6093467984550afa342a03cc073007202dc05d8379070e0f74a308cbb00f2045c4ef407386f200e405b838701760f74a3082c30d160e141a6835301e600cc0bd8091014601cc25586eb273e0332039c0a3007202ec05b809106f20e1c1ee82c300e609cca4380a501fa340c32b8374814b00e405d838306f2065400b40a389ae00e2048cc831976431c67640798ad215dc6798007197500e601c8045005e3c6a01cc04d28c201cc34c868b06f20e1c1a7834d06a6024401980f307ba001c143815f03aa074c27180410e26071c01c8078812351841bc8387069a0d4c04883dd01e6006c0558163190605ac65d4091809a057c0038379070a05ec1618c8319e6333c67085691276095c48d85831a150136a30834d289203c40198091005d00e615e80070da201340c581a504ce0d341a783510d3201cc01c868b0542071c8a586eb0dd21e142fc8475046a00cc0c64039857a00e2026c2bd015e4ca40f94039809a059409c86b5246e1b440f98ecd069e0d4438982a10072243420882b503d6024608882c319064cdc667404d8d6a48dc15c80ab015e079c026818b1d9a057c389408f81f211ec133406981b60162015c031024e00aa031c125005709ec03e401789ae134c26c80bb0056000400b80a70146023c034809115b62aa41838b2900c60a5c52a8b8d027a04b2048c30b06122b0c54f8063052e284409e812d15ad023e570830b175101a605d84d3014602dc0348001011e13640158017014e024412f830b04ae2ca45d980a50a622952052caa9052e2e3495f842907a610345c086ad0f21028e26984d9005602dc0008017014e135c05d8be5175e2b9c558839d060a072412b8b3501462fe406a853114ca030c4ed880f014a22045fb86a52491030e14b8774814b1b440538ab1101e202c3f88ef507d2084c5c18bfb069a0eb42068443036606fc0c640a3966a2ac4031829714ca04f40968b9080d300ac26b84d309b201a45f28baf035e2ac40538017000101be1dc83dc80d302ec26c84d309ae00ac0008017014e04ec034830b060e2ea45548b29035229540318bb30a5a038c5d24063852e104495f402b89ae134c26c80b70176093c01580a700de035c03180c3043e158432380a301ce0212051c0010cae380a031c0bb016e136426984d70056029c037824f00c600040528d651e7e195c05187a4814b00043308e0080c700ac26c84d700c61e1c73380a709a601a411e8077076a110c05280a700663c6c0df406980d206444dc81af13a901a60888191036e06ac556406381ae02ec05b84d909a6135c01580a700de018c061821f0c8e000433180ea80c7093c05d80b709b2134c26b802b014e01bc06280d70e2201a400080b70222018c3cc8fdb0cc63cfc6ca40c5816e02ec00086630cc2195c6b68e0d01c20ab483f406980d2064420880e5018a0c2415440d7817602dc26c84d309ae00ac053806f01aa035c1db87890205035e06b80b70056136426984d701aa02ec053810300dd035606a92e282070694075c2a90cae392a06bc0b7005608f40bd80d70176136426984d7014e01bc1278e6702ea000432b81a501ce32440df40e7828e0002070ce0f02a2382206bc0bb016e134c127802b09b2135c053806f0002023c048c0b7000202ec330865701223d2c3d28e010147380c44781511fde37f2048c0bb1ac9023e184861d176501be160824f17ca2ebc55881af00de000418787e71fb6021e7a58d648057135c26984d9016e02ec0438be5175e2dd4015808f05f60002047cb35011e06d40d78a65020e2ac2047c08f0df6093c0488bf70146035c7a58b2b0f49035e6b68d6b052615a46b340a39aca00040b68f4a81232dd412780c3043e19241448bf317f618d4703907f1ad5023e3ae874b17ee087c5fd402b975e2dd42108be517f200ac5fb83b701862fcc00086cf04720bec59a808f031a05ec0ec83fb0a622992047cbf901aa2ebc0fe821904222e0c5968345072e0fa43f68ed10fe620341b8811313b606d44eb8ab101462992015cbf917ca03545ba8baf0db21a9407082fb166a023c120802b00fe08744118090805708ec120823316ea0bec59a83a10db210842e5826d0c061b2c0c6859310fa21fc44381d907ee0f4c3ef8ed10f260fec5c1835708b20b4c0158a64811f1b645fc8baf011e172c048807701ad02460fe821925e22e0a047c059076a035a043c24f09ae134c26c80b701ce2ea45b5810317621d6404780e10f12) (ReplayFast.packedGroup 6 0x74269801900e61cdc0f780e0803303cc39b80711ee201cc00e801909b2134c303934701961bdc00d81d90b91006e0388737268e01b413980710e6e2ce4742401980e20064039802300360274255801d014a13649a340a5803a0ecc00b409d86fe01c400e873709ae05a200cc73700e23dc40398007003a07bc00080a5273e2bfc9ff85790031008e03887370271006e038809d07fa00e400d8023015e043c1514023813a00e401181f904ee0a54058409d8072006c0398071003a1cdc04e80231ee202bc07680f301ea04c40628007003a1cdc05a40f5803e0094572824505da0e52079c0710e6e2042076ca2900e102be057813f0ac1038600080a51819027601c80070e6e05e40388737013a3ff4065409d80e2006c039801d013a03140459346818b007439b81ef018902d617782230161006e03887370dea10fca3e8f7500e21cdc7718ec70706096c00d8021016a103c208806d01932df407a40b58e6e01c476383891dc6096c369838b07060dec011825080e701c439b80731dc63b1c12d838906f605ec02240b387020e440bd407380e6007405983b7076a0dfc05c807f016a17b4062c4d70e1d02d639b80711ee201b400e809d0512180c27089d2816702e40bd823b047a01c414e83fd054501ce39b83af00e603240bd80b880e701c41fa8409075e0074059817b047608f414d4071811601c400e807309ae02d45b08be4816b01c405a40b9816e007205aca1b0ea61d3c5fb408b89b20072039c4d3003901c600e8737016e02ec842808b00e20b3c1d98223062a245499880b080e31cdc038808b016a02bc03940b59d9e07dc396408b803a02ec39b801707660bba039c073003901c639b801d017602bc038801680e7022c26f807280e30b3c1d9814b00e20bbc374856305da2b72039c0af00e5022e04580fe815f135c00e40a58002199432e8e46811719443a3815a80e701cc5d980f3176901ce0398be90e963002039c73f033d01c61d98194803b00741478071011600741528039057a01cc05286d101da099c1db8228814b1cdc00e82a503ea02d405780b9147101c6045801d054a02bc39b807101c2007c05a8a39018a029457d40e180e2022c00e82a5015e1cdc0fa80b50456029451c407181160074152873700e207d4842822e80e31cdc038801f000202bc00e82a50e6e02d4070812d0612281a070c08b003a0a9439b923f2769022e00e82a5015e1cdc0fa80b50172038411080010be6022a076c6d1075a099a070c01d054a03847b480b90e6e07d405a90850235038605c8737003a0a940fa80b5015e1adc51c40b9857a007401c873701f200cc05c80a5075e099c00082ad190d02e639b801d054a07d47b482d7054102d605a843f054102be07680af1aca1cdc01c801d054a0af405c81f502060384000410387160e341bd82510e21038639b81030e2205fc15e801d054a02d405c80af00721cdc1e482f50272032c38683950d7a1b041b1822903de0382081c737021602e41e487371dc903b600e80e3855a000206cc03900630114055803105fe038c031810e81730a3c00e40af8e6e1c4415e8073007204e408f8266813f05346f1408b81da04a2038c3b30189007603881090e6e03e4166801d0002022c33191c3013e02bc1f993d901721b443698c87195a05344a140b988da03e401c82bd04cd02be1668193064a0ec40c481130561027e07c84470002001c0a1840703860c9410b80af014604cc16081031b1e02e46c6408b81f2076c0e781df040a02aa038c01d013e01c426a80010cc6001c01c87371346290450383a50da2022c06c4071803a027c0038737024e01c2096c0ed12bd04a650389250616257a076ca070eaa1cec4b0409f803a00e439b809f0da23a141bd837d023e1c4204fc01d0e6e027c00380ed09aa26a204fc737000e03b43a2401d803a042439b809f025216142ba82d912b104a617882d902dd027e00e81090252453404f812d0276000422a82ca827735945238dd10dfe017c2c6412d8cc6000208dc9a909aa1d1204fc0390e6e011417f80ab050a046c04f86d30ab20b442688177034a3b1a04fc2ff034a1cdc08d812d013e1354116411b805e00e4368811b025f0ad4168412d805e1cdc208840f025a04bc01c8139099e0b4209cc6830d1a1c32097c0390e6e1c3c0f782b51e8a0b42096c6b51dfa034a094c1290e6e16144d480710d6a3bf48428e8508220ff41bf80f1040a0b8c27384f282531cdc093c0d91d9e041a076d1c916ba02ba038c07112c2257c39e895880e301c44d58757132501c639f874b132100760848737047e03e40cc80c5014a0b3420483b30762049c00e80ed0e6e161406a8001048e01c412b857b1be103b60678c0a803b1cdc084823f014a066420480c507660ec409388f503fe03e4166820501e20354000824704ae04b406980ed0d860074094412d8e6e042411f81ff014a066420480c507660ec409388f501aa0004123825701f20b341028033025304a4038805f0af23582094c2691532197426a89a4824f03141d8819907e603e4166823f024e03c44f481070359049e06283b107660b3c2c281970d2e27a458e411b8dda0ee41db807c822723746aa814f1b09042608981091271044e089893309a224aa089c11312521d6c3aa8935043e24da089c113029624d44958759099e))) (q (q (ReplayFast.packedGroup 6 0x11401780390006068c02b837f070204941af82d101a6057417184d1001a15f401c801705a203548a580210006111c3c48411051e039202bc021002e0af4022802f0006068c0c286eb00fa047402b914d05c5015e00b82bd0072011405582ff005e00840c2807d08064f2404080c3001a111c2be80fb1ccd008600b803900663dfc010804505fe09fc03181370d064d82010d19b1efe3b041e481f5057646dc16f8181002e0af4223800d06ca00cc1e980210cea015c2cf85fd01a601240e382a105ba0f7c3c04021802e003400181a3088e016475983b50782008406780ab0afa01944ca818f0ab604648a040658006005c3f088d080af002400686750b96005c000800303fa068c080806f07ba09f4021819d00ab2444185894680870004491830b1341005e2238016806312ac14485bd04e6039c01c84f90e12010a006c05b0012000c01882a9089211342298d0d1a12387c0a982a70b2200b43d487a50fae223c02a80b7022e095c1048057001a467c366820680ab002415480030062387c1538055022e095c041405580120aa4001804b0062387c0d182ff009e0b040ac828d1e55013e01c812e8097002468740318006012c004803900b6343c71f90c7016e00c2025c0090006015414480370956013c01a806509ba36540f780510095019600480550512000c135805105c20aa401c8447015a133c02d82bb233604dc1da82ad01c9016e0048d9480ab000c1708181009f000c16f82e0806b002472440239542029c48d4013822e03da005c70b0d91000e00980230016000c014c0091a1e001c72280bb0312379c0a6804f102a20940148045000a02ac01b8034805300240038e450ad206246f3814d0052498c475806b1c7e13b410b81cb01e2231c842851711e1013e3d0883120a613b480f80bb008a048405180ab01e2036c14840038026002c011815f001238d40038e45000204cc7258657000500d60b18b071c7d002e0098447001600d40af803b800e02ec00282b5014601141428583026613444f24035802602ec0058583088e004609081ea8017004c2c180230176111c027800b002200d40e4803b013d01062b48e40806b160c05d81eb0246044401c805502ca00a40008f3f0f4a223c02d8035007a02b40c3810e8077160c01c86751cce0bda008c0130b06111c05d800b03d60444011901f00760192005c0130176111c2c1804f0046050c0af8001203e1ea442e800b1bb651cc0998de48017004c00380bb088e160c027802300aa058c0a1815f00020ab480f87a910ba1e84730806d0f4e20d43d2888f00523bbc00580110082196471940418026057c22380bb0b06013c020406d80023784717903728e60ef40838e4280ab013c0148001022a07a405582ad0226044401a80a0809f05c40be403b8046004c00080bb114600a40448007088e093c0e48305084e025433786750f42391c9848e408047002400980bb000e36546c785830046014415f8d550ad20c5c00980bb042e058c12a82c10a420004264860f0076229c535403b899220f4431854d017e13d42d6818e804700240098d950b0602ec6c68023001206246aa80071b1e36542b4926304c6205c0b18f55022a2b1c6c240238012004c6c68d950b06001c6c78521190e02ec223804505fe0484051802301560bcc0f5823d052215a427b883d0286057c5c38f55149e3612011c045161202aa009cd650012008c0f28447055a38147a587a90f4221744348815104a004c01d804f1bfa498c6ff80170091013e0048e0504e60a242d681510b7a380c6c186fb008637fc2b484c922d20b0417340438cea00e42be84fd131500ee0f28023055a3d2c3d2888f0f521f5c0148e0103923cd401d800d1be24ffc105401383ca0ab40118f4b0f4a223c0098df104ae01547f78dfd09564ffa009c1e5055a008c7a587a5111e004c01d8e01095637f497f8fee807700240f282ad00463d2c3d2888f197232f400983d30392096479a8111073e00ec9688dd100862d22011c1e51aca02dc01c8013197e0b4400fc2ad05fe0b0415a80371c0237f40d28e030486164c7bf949480270004009801d80123812009c447003a007c6b282ad1bee3d2c3d487a50f4e21743f487d7111e20d40ab94731c06008c700866103c20d2c13a8dfd1be20b04028825d0026092479881ed026a04147278a0a80471c1c6b28157148e05446fe803d00ea19646ff80c11ba1007e3378df70556380ca39885f0f56021a00ecdf7055632fc01780b7008a02ac17f803903060ad400d818d09124ffc498401b805e01140318136801301c439b80090e21006600a8084801300647bf80088033002403887370d7a0f24386400980360064004866b0405002639b80711ee200640048001003a02ec05c807f273e007c0118411142e283c22a93fe804701c400c801f0036002400c8071003a1cdc0eb82030dee0ffc27080cb0ae5006e00c81a50035007e20483f503ad006e00e800109b201c439b806d007203cc5be86f50e1a1b04011821f0012006400f801b00e2007452c80f101be01dc02780b0804701c400e8737081610e416380f0803f282c00dc41107fe075a004c08b00e2006c20781430072006439b806d01e600241018025003e032200dc01d09b200e400c80710e6e01b407981d704060fe45be81432702002200cc01d016e) (ReplayFast.packedGroup 6 0x8401b82b51b1a3644074848b0002364c6aa8661098a02343fc4021800a00540018017002615f47a28080803b004c00180050afa19bc27182b5017900366c780130046005400280010a4200341798d8d09ee2c1c41e883f103206946c9909f129e195c6c88675116900360098003190e00dc03c40099dbe0162002c05b002e000c0098015009600140068009003a059401580648013008c002800d004a15dc02c87c91fb61ef49098021236e01c2002c023004a01bc01682a7012a1e9c7ac8005003a15dc02c40058046004c001806f054e00b401280950f4220940038009160e001401b8030804b002c0a9814d003a0afc010402382c6005a00cc2c10029005e00580130155005600182fe8027000c05b400b808a000e0018001001600540098f3f0f4a223c018907900190056009800b002e005400e815f0051005e00080131e7e1ea4403885d055a002c54b80571b06055c03083bd03a2009200ac0750027016c005c0150afa001c00980bd001500560098003000200540418f3f1c7649847204015802a000c00989951b1a363c01e926304c614842b481f5103e07343cf87170066005c2818d650b06033200ac003002626540008489273e01fc147804715c62b0c7e9818d010601d423a8e008027004c00c820f002a000c04b82f3004635946438d8d1b1e160c03e856909ee010a011c0190006004c00a809705e6000479f87a1102a008c099820f0cea45bc106807300fa014c37180768047000c6fe92631bfd006600a80130006000405d8d651e7e1e8440a8dfd24c603f46ff4015802601d400a80fd010900562bb8075190e00642be80151ede0a0402a846f00d9006603a8117034600046c78b9f028a3612009c6750026006400180011b1e36346c985210ad213dc32b860f08ce22e445688b509ba0bca00cc0030002022479f87a100ea00646fe8e3d1c7202ec50e401980ea000479f87a1102a498c7218dff0cae077405d85831319004e003857d0017002c14580130006000479f87a10112001c03a8e031ba223646fe4013800635946aa8d8d0282364c046852709161314031860f1055002e27a800b000601d40268d8d1b263554245914f098a183c63e400b800e000c0008e031aca04ac6fe40038002002c00c8151002635941568e0300060072009c0190956001c0f880128033008c0058e01004600640288007057e39040208d911bc614845e1814d001e38c2011c00b003207240418d65000e02ec2c18d8f04aa085c2b48163004601541d78068803300d4041805a8027054400580510012007405d82bf042e009402d809b0042058c30784c90f420534086400b80261f247ed8f3f0f96223c005801784e23642005c0130f923f6c79f87cf10d212ac0a8800b0512016c12a85ad00920b046c991691b1d002e135800b00b5004e03a8577022e018c013814902c6085c042804d1aa9002e25582890b7a09cc042800b0031000e307865709560a242de82730cea3cfc01f807b0f52164c37d87e90026005c12782c1034209740358445086e000c3c2401b8072006a001c0031f25020e00180ea810300e40c1407d8072023a03cc03905a100260048e4480ef000c118407580060932039c03905c901c600487ee80df0024154406d80724602035c0392515019601c810e80c7000c7f6406180060faa02cc0030375015e0048e3480ab000c4ac404780062b6a021c003176d00c60048e3e804f000c0de40258012392a010c0091bcd005e00183108027000c189400d8012387a005c03909fa018401840038006002c22680008017004c01780450006068c00b800b01560acc0068447004200940218047019e009c17f8039057a07d4268818301020e040c24047834600540b98153055a3f92021c02f05fe011401c81a3038206340688063057a006c0b08d4f01861b449e488e8804b004c17f81a50016111c0068951002e004c0108261008606340124043802e004c06c4025808e24ca010c67512a2013a009c003002e002c000844d1b0a05ac8638163042e38b2005c017000600840058001002601fc9cf80250ca2122448e8fd322421ea43d287e9111e0a3c03c40258042002c009807f002e000400181a3088e016402b802500d60152012c0090042002c009807f088e005c000841d053e4e7c1e9800d004a010c05485d307ae247c04c8644804b005c0058021002601fc02c8057088e000c000841d273e068c14b891300ca03dc080806e80270094009406b86be103421381a703620ca406b80f680ab015400040258012172c001800b00420f4c00b800d01b605ec371835f076a009405488cc804b002c010801701b605ec1da832f0005004e010800b001a19d40128003002e000422380130012005c005800100da0c2c0068675088e000c20e805900ae0a542e583d303460404137806f00d6251a036c009001a19d422380030016005c000841d00b2015c14b82950b960f4c0d1891300ca03dc080826f00de2444035c0a90085019600b805900ae000c0008449088e06c4213840d082224441cc892480b3000418283091241015e1578000804b02cc2d4400b8042005c006800b0cea013c15a86d52745002e00b8045015600bc17f8021001a00e422382bd0912015c341870b06ce106c02c802501ba104c36f800a80b300bc022802703820a6420a4057802e)) (q (ReplayFast.packedGroup 3 0x4c00180050036160c0038143022611d400840078026000c00280150036001c00c8e190ad2003a00cc00d0026000c002801500360a3c00080070c5a1ea43f480190082003e051800f057a0ba401d401980321984a1f401b801a004c001805f002a0a3c000801b091200249ff801d003f007c03c401d831a05845174009801a008c2bb80090125006e00b8005002a1b5c1c083910da6061400d80c70afa157200dc0030145005600b80030036007400a8cad0042024406340218026001400681870afa01740338d06803b33fc00a401b81c6003200ac0150026000c00d400d800600bc009800b000600640068279003a) (ReplayFast.packedGroup 2 0xb000a176c0048013000e000c006800102a6055c65f80108013003c0098007000600341478001001232fc6f88dff005a14842b480ef0023007c6fb400f800a05cc00b40078312001600280170006004c00382b503e20124063804e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29378 : (runProg 6 (evenMask 217) (s29378,get4 s29378 0) p29378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h54 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z896,Z5065,Z896,Z896⟩,⟨Z1537,(R Z5788 u36 36),Z1537,Z1537⟩,⟨Z2693,(R (R Z7449 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨Z1032,Z5177,Z1032,Z1032⟩,⟨Z1654,(R (R (R Z6061 u34 34) u70 70) u98 98),Z1654,Z1654⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z546 91),(R Z4776 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1208,Z5405,Z1208,Z1208⟩,⟨(R Z2220 u108 108),(R (R Z6561 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u54 Z3173 54)⟩,⟨⟨Z755,(R Z4879 u8 8),Z755,Z755⟩,⟨(R u91 Z1382 91),(R Z5598 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2471,(R Z6978 u70 70),Z2471,Z2471⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z5088,Z925,Z925⟩,⟨(R u27 Z1558 27),Z5820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 (R Z2774 u38 38) 54),(R (R Z7633 u34 34) u98 98),(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨Z326,(R Z3975 u8 8),Z326,Z326⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5201,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6132 u34 34) u98 98),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z602 74),(R Z4795 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6694,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3239⟩,⟨⟨Z776,(R Z4898 u8 8),Z776,Z776⟩,⟨(R u27 Z1401 27),Z5705,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z7030 u70 70),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3754,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),Z5111,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),Z5854,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2839,(R (R Z7759 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u104 Z397 104),Z4715,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R (R u37 Z1888 37) u38 38),Z6316,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4826 u8 8),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1252,Z5475,Z1252,Z1252⟩,⟨Z2388,(R (R Z6839 u34 34) u98 98),Z2388,Z2388⟩,Z3269⟩,⟨⟨Z804,Z4955,Z804,Z804⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨Z2639,(R (R Z7132 u34 34) u98 98),Z2639,Z2639⟩,Z3449⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3818,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1008,(R Z5150 u36 36),Z1008,Z1008⟩,⟨Z1635,(R (R Z5990 u34 34) u98 98),Z1635,Z1635⟩,(R u54 Z2872 54)⟩,⟨⟨(R u74 Z497 74),(R Z4754 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1182,(R Z5375 u36 36),Z1182,Z1182⟩,⟨(R u104 Z2057 104),(R (R Z6494 u34 34) u98 98),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3093⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4858 u8 8),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u74 Z1347 74),Z5500,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6932 u70 70),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3285⟩,⟨⟨Z824,Z5026,Z824,Z824⟩,⟨Z1512,(R Z5767 u36 36),Z1512,Z1512⟩,⟨(R Z2668 u36 36),(R (R Z7357 u34 34) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z5073,Z905,Z905⟩,⟨Z1541,Z5798,Z1541,Z1541⟩,⟨Z2697,Z7460,Z2697,Z2697⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3866,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1036,Z5181,Z1036,Z1036⟩,⟨Z1658,(R Z6066 u70 70),Z1658,Z1658⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z555 91),(R Z4782 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1216,Z5411,Z1216,Z1216⟩,⟨(R u44 Z2226 44),(R (R Z6565 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3188⟩,⟨⟨Z760,(R Z4883 u8 8),Z760,Z760⟩,⟨(R u91 Z1387 91),Z5632,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2490 57),(R Z6988 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,Z5093,Z931,Z931⟩,⟨(R u27 Z1565 27),Z5839,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u54 (R Z2779 u38 38) 54),(R (R Z7650 u34 34) u98 98),(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4035 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u54 Z1108 54),(R Z5258 u36 36),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6252,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z616 u108 108),(R Z4802 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1240,(R Z5454 u36 36),Z1240,Z1240⟩,⟨(R u37 Z2291 37),(R Z6726 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3251⟩,⟨⟨Z781,(R Z4902 u8 8),Z781,Z781⟩,⟨(R u91 Z1422 91),(R Z5710 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2592 u98 98) u118 118),Z7056,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z5129,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1614,Z5858,Z1614,Z1614⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7765 u34 34) u98 98),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z406,(R Z4735 u8 8),Z406,Z406⟩,⟨Z1157,Z5321,Z1157,Z1157⟩,⟨(R u37 Z1972 37),Z6344,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2998⟩,⟨⟨(R u46 Z675 46),(R Z4836 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5480,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2401,(R (R Z6847 u34 34) u98 98),Z2401,Z2401⟩,Z3273⟩,⟨⟨Z809,Z4959,Z809,Z809⟩,⟨(R u85 Z1482 85),Z5749,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2646,Z7163,Z2646,Z2646⟩,Z3470⟩⟩,⟨⟨⟨Z173,Z3824,Z173,Z173⟩,⟨Z1016,(R Z5155 u36 36),Z1016,Z1016⟩,⟨Z1642,Z6014,Z1642,Z1642⟩,Z2890⟩,⟨⟨(R u74 Z501 74),(R Z4760 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1187 85),(R Z5379 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z6520,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3101 u108 108)⟩,⟨⟨Z729,(R (R Z4863 u8 8) u36 36),Z729,Z729⟩,⟨(R u74 Z1353 74),Z5530,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6942 u70 70),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3293⟩,⟨⟨Z828,Z5033,Z828,Z828⟩,⟨Z1521,(R Z5772 u36 36),Z1521,Z1521⟩,⟨Z2675,Z7368,Z2675,Z2675⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R Z5078 u36 36),Z910,Z910⟩,⟨Z1546,Z5809,Z1546,Z1546⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7501,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3881,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1040,Z5185,Z1040,Z1040⟩,⟨Z1765,(R Z6094 u70 70),Z1765,Z1765⟩,(R u121 Z2937 121)⟩,⟨⟨Z565,(R Z4786 u8 8),Z565,Z565⟩,⟨(R Z1225 u8 8),Z5424,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2233 44),Z6586,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z766,(R Z4887 u8 8),Z766,Z766⟩,⟨(R u91 Z1391 91),(R Z5668 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R (R Z6997 u34 34) u70 70) u98 98),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5097,Z935,Z935⟩,⟨(R u27 Z1572 27),Z5844,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2815,(R (R Z7693 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4583 u36 36),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u54 Z1113 54),(R Z5273 u36 36),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u104 Z1863 104),Z6278,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u57 Z2955 57)⟩,⟨⟨Z642,(R Z4807 u8 8),Z642,Z642⟩,⟨Z1244,(R Z5466 u36 36),Z1244,Z1244⟩,⟨(R u46 Z2345 46),Z6768,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3260⟩,⟨⟨Z789,Z4910,Z789,Z789⟩,⟨(R u91 Z1426 91),(R Z5714 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2616,Z7077,Z2616,Z2616⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z5135,Z992,Z992⟩,⟨Z1622,Z5869,Z1622,Z1622⟩,Z2859⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4741 u8 8) u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1170 u21 21),(R Z5330 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 (R u102 Z2049 102) 104),(R (R Z6363 u34 34) u98 98),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z685,(R Z4847 u8 8),Z685,Z685⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5490,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,(R Z6918 u70 70),Z2406,Z2406⟩,Z3277⟩,⟨⟨Z814,Z5005,Z814,Z814⟩,⟨Z1496,(R Z5754 u36 36),Z1496,Z1496⟩,⟨Z2651,(R (R Z7297 u34 34) u98 98),Z2651,Z2651⟩,Z3475⟩⟩,⟨⟨⟨Z181,Z3832,Z181,Z181⟩,⟨Z1022,Z5162,Z1022,Z1022⟩,⟨Z1646,(R Z6030 u70 70),Z1646,Z1646⟩,Z2894⟩,⟨⟨(R u74 Z508 74),(R Z4765 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1193,Z5386,Z1193,Z1193⟩,⟨(R u46 (R u44 Z2129 44) 46),(R (R Z6549 u34 34) u98 98),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,(R u57 Z3112 57)⟩,⟨⟨Z734,(R Z4868 u8 8),Z734,Z734⟩,⟨(R u27 Z1365 27),(R Z5545 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2442 44),(R Z6948 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3300⟩,⟨⟨(R u1 Z840 1),Z5040,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1527,(R Z5776 u36 36),Z1527,Z1527⟩,⟨Z2682,(R (R Z7401 u34 34) u98 98),Z2682,Z2682⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z5083,Z920,Z920⟩,⟨Z1550,Z5814,Z1550,Z1550⟩,⟨(R u54 Z2764 54),(R (R Z7526 u34 34) u98 98),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R Z321 u8 8),Z3887,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1079 85),Z5190,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,(R u121 Z2941 121)⟩,⟨⟨(R u44 Z585 44),(R Z4791 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1231,Z5436,Z1231,Z1231⟩,⟨(R u44 Z2242 44),Z6598,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3219⟩,⟨⟨Z772,(R Z4891 u8 8),Z772,Z772⟩,⟨(R u27 Z1397 27),Z5678,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u54 Z2554 54),(R Z7007 u70 70),(R u54 Z2554 54),(R u54 Z2554 54)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3749,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),Z5101,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),Z5850,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2829,(R (R Z7736 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z387,Z4657,Z387,Z387⟩,⟨(R u85 Z1123 85),Z5294,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1880 37),(R (R Z6309 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z665 u69 69),(R Z4812 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1248,(R Z5471 u36 36),Z1248,Z1248⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6796 u34 34) u98 98),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3265⟩,⟨⟨(R Z799 u8 8),(R Z4927 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1430 91),Z5732,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2626,Z7113,Z2626,Z2626⟩,Z3410⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1002,Z5144,Z1002,Z1002⟩,⟨Z1629,(R Z5954 u70 70),Z1629,Z1629⟩,Z2864⟩,⟨⟨(R u74 Z488 74),(R Z4748 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1177 85),Z5361,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 (R u102 Z2053 102) 104),(R (R Z6454 u34 34) u98 98),(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,Z3052⟩,⟨⟨(R u74 Z698 74),(R Z4852 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1330 u10 10),Z5495,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2418,(R Z6927 u70 70),Z2418,Z2418⟩,Z3281⟩,⟨⟨Z818,(R Z5018 u36 36),Z818,Z818⟩,⟨Z1507,(R Z5761 u36 36),Z1507,Z1507⟩,⟨Z2658,(R (R Z7333 u34 34) u98 98),Z2658,Z2658⟩,Z3496⟩⟩,⟨⟨⟨Z185,Z3841,Z185,Z185⟩,⟨Z1028,Z5172,Z1028,Z1028⟩,⟨Z1650,(R Z6044 u70 70),Z1650,Z1650⟩,(R u104 Z2904 104)⟩,⟨⟨(R u27 Z518 27),(R Z4769 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,Z5400,Z1202,Z1202⟩,⟨Z2207,(R (R Z6553 u34 34) u98 98),Z2207,Z2207⟩,(R u121 Z3144 121)⟩,⟨⟨Z751,(R Z4873 u8 8),Z751,Z751⟩,⟨(R u91 Z1378 91),(R Z5549 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2451 46),(R Z6957 u70 70),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3308⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5053,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1533,(R Z5784 u36 36),Z1533,Z1533⟩,⟨Z2687,Z7440,Z2687,Z2687⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z898,Z5066,Z898,Z898⟩,⟨Z1538,Z5789,Z1538,Z1538⟩,⟨Z2694,(R (R Z7451 u34 34) u98 98),Z2694,Z2694⟩⟩,⟨⟨Z191,Z3861,Z191,Z191⟩,⟨Z1033,Z5178,Z1033,Z1033⟩,⟨Z1655,(R (R (R Z6062 u34 34) u70 70) u98 98),Z1655,Z1655⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z548 91),(R Z4777 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1210,Z5408,Z1210,Z1210⟩,⟨(R Z2221 u108 108),(R (R Z6562 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z757,(R Z4880 u8 8),Z757,Z757⟩,⟨(R u91 Z1383 91),(R Z5613 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2481 104),(R Z6981 u70 70),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨(R u27 Z1559 27),Z5834,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u54 (R Z2776 u38 38) 54),(R (R Z7643 u34 34) u98 98),(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨Z331,(R Z3979 u8 8),Z331,Z331⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5212 u36 36),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6154,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2946⟩,⟨⟨(R u74 Z603 74),(R Z4796 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1236,Z5445,Z1236,Z1236⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6698,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3245⟩,⟨⟨Z777,(R Z4899 u8 8),Z777,Z777⟩,⟨(R u27 Z1402 27),Z5707,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2589 u118 118),(R Z7032 u70 70),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3755,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),Z5112,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),Z5855,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2841,(R (R Z7761 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u104 Z398 104),Z4723,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1154,(R Z5317 u36 36),Z1154,Z1154⟩,⟨(R u37 Z1969 37),Z6332,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z671,(R Z4827 u8 8),Z671,Z671⟩,⟨Z1253,Z5476,Z1253,Z1253⟩,⟨Z2389,(R (R Z6843 u34 34) u98 98),Z2389,Z2389⟩,Z3270⟩,⟨⟨Z806,(R Z4956 u36 36),Z806,Z806⟩,⟨(R u85 Z1475 85),Z5744,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2642,(R (R Z7133 u34 34) u98 98),Z2642,Z2642⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3820,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1009,(R Z5151 u36 36),Z1009,Z1009⟩,⟨Z1636,(R (R Z5991 u34 34) u98 98),Z1636,Z1636⟩,(R u54 Z2874 54)⟩,⟨⟨(R u74 Z498 74),(R Z4757 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1183,(R Z5376 u36 36),Z1183,Z1183⟩,⟨(R u104 (R Z2062 u103 103) 104),(R (R Z6495 u34 34) u98 98),(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,Z3096⟩,⟨⟨Z724,(R (R Z4860 u8 8) u36 36),Z724,Z724⟩,⟨Z1348,Z5506,Z1348,Z1348⟩,⟨(R Z2433 u103 103),(R Z6935 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3288⟩,⟨⟨Z825,Z5028,Z825,Z825⟩,⟨Z1513,(R Z5768 u36 36),Z1513,Z1513⟩,⟨(R Z2670 u36 36),(R (R Z7358 u34 34) u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,Z5074,Z906,Z906⟩,⟨Z1542,Z5799,Z1542,Z1542⟩,⟨Z2698,Z7484,Z2698,Z2698⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3868,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1037,Z5182,Z1037,Z1037⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6082 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z557 91),(R Z4783 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1219,Z5412,Z1219,Z1219⟩,⟨(R u44 Z2227 44),(R (R Z6566 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3197⟩,⟨⟨Z761,(R Z4884 u8 8),Z761,Z761⟩,⟨(R u91 Z1388 91),Z5634,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2516 121),(R Z6990 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,Z5094,Z932,Z932⟩,⟨(R u27 Z1566 27),Z5840,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2806,(R (R Z7651 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4175,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u54 Z1110 54),Z5261,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u104 Z1850 104),(R (R Z6254 u34 34) u98 98),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u57 Z2950 57)⟩,⟨⟨Z618,(R (R Z4803 u8 8) u36 36),Z618,Z618⟩,⟨Z1241,Z5457,Z1241,Z1241⟩,⟨(R u46 Z2332 46),(R Z6729 u70 70),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3257⟩,⟨⟨Z783,(R Z4903 u8 8),Z783,Z783⟩,⟨(R u91 Z1423 91),(R Z5711 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2593 u98 98) u118 118),Z7057,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),Z5131,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1618,Z5863,Z1618,Z1618⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7768 u34 34) u98 98),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4736 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,Z5322,Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z6346,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z679,(R Z4838 u8 8),Z679,Z679⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5485,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2403,(R Z6890 u70 70),Z2403,Z2403⟩,Z3274⟩,⟨⟨Z810,Z4963,Z810,Z810⟩,⟨Z1483,Z5750,Z1483,Z1483⟩,⟨Z2647,Z7169,Z2647,Z2647⟩,Z3471⟩⟩,⟨⟨⟨Z175,Z3827,Z175,Z175⟩,⟨Z1018,(R Z5156 u36 36),Z1018,Z1018⟩,⟨Z1643,Z6016,Z1643,Z1643⟩,(R u104 Z2891 104)⟩,⟨⟨(R u74 Z503 74),(R Z4761 u8 8),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1188 85),(R Z5380 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6533 u34 34) u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z731,(R (R Z4864 u8 8) u36 36),Z731,Z731⟩,⟨Z1355,(R Z5532 u36 36),Z1355,Z1355⟩,⟨(R u46 Z2438 46),(R Z6944 u70 70),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3294⟩,⟨⟨Z829,Z5035,Z829,Z829⟩,⟨Z1524,(R Z5773 u36 36),Z1524,Z1524⟩,⟨Z2677,Z7390,Z2677,Z2677⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z5079,Z911,Z911⟩,⟨Z1547,Z5811,Z1547,Z1547⟩,⟨(R u54 (R u37 Z2708 37) 54),(R (R Z7502 u34 34) u98 98),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3883,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1041,Z5187,Z1041,Z1041⟩,⟨(R Z1786 u36 36),(R Z6098 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2938 121)⟩,⟨⟨Z570,(R Z4787 u8 8),Z570,Z570⟩,⟨(R Z1227 u8 8),Z5425,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2235 44),Z6588,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z768,(R Z4888 u8 8),Z768,Z768⟩,⟨(R u91 Z1392 91),(R Z5670 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2541,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2541,Z2541⟩,Z3339⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3743,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z936,Z5098,Z936,Z936⟩,⟨(R u91 Z1580 91),Z5847,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2819,(R (R Z7695 u34 34) u98 98),Z2819,Z2819⟩⟩,⟨⟨Z384,Z4621,Z384,Z384⟩,⟨(R u54 Z1114 54),Z5281,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6280,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z643,(R Z4809 u8 8),Z643,Z643⟩,⟨Z1245,(R Z5467 u36 36),Z1245,Z1245⟩,⟨(R u46 Z2348 46),(R (R Z6769 u34 34) u98 98),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3262⟩,⟨⟨Z790,Z4914,Z790,Z790⟩,⟨(R u91 Z1427 91),(R Z5715 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2618,(R (R Z7085 u34 34) u98 98),Z2618,Z2618⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z5136,Z995,Z995⟩,⟨Z1623,Z5870,Z1623,Z1623⟩,(R u54 Z2860 54)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4743 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1174 u21 21),Z5333,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u104 (R u102 Z2050 102) 104),(R (R Z6364 u34 34) u98 98),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u46 Z686 46),(R (R Z4849 u8 8) u36 36),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5491,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2407,(R Z6921 u70 70),Z2407,Z2407⟩,Z3278⟩,⟨⟨Z815,(R Z5013 u36 36),Z815,Z815⟩,⟨Z1500,(R Z5757 u36 36),Z1500,Z1500⟩,⟨Z2652,Z7303,Z2652,Z2652⟩,Z3489⟩⟩,⟨⟨⟨Z182,Z3833,Z182,Z182⟩,⟨Z1025,Z5163,Z1025,Z1025⟩,⟨Z1647,(R Z6038 u70 70),Z1647,Z1647⟩,(R u104 Z2895 104)⟩,⟨⟨(R u74 Z509 74),(R Z4766 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1194,Z5388,Z1194,Z1194⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6550 u34 34) u98 98),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R u57 Z3118 57)⟩,⟨⟨Z739,(R Z4869 u8 8),Z739,Z739⟩,⟨(R u27 Z1371 27),(R Z5546 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2445,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2445,Z2445⟩,Z3303⟩,⟨⟨(R u65 Z859 65),Z5041,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1528,(R Z5779 u36 36),Z1528,Z1528⟩,⟨Z2684,Z7409,Z2684,Z2684⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z5084,Z921,Z921⟩,⟨Z1552,Z5816,Z1552,Z1552⟩,⟨(R u54 Z2766 54),(R (R Z7527 u34 34) u98 98),(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R Z322 u8 8),Z3888,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5191,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1799,(R (R Z6129 u34 34) u98 98),Z1799,Z1799⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z592 74),(R Z4792 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1232,Z5440,Z1232,Z1232⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6674,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3233⟩,⟨⟨Z773,(R Z4894 u8 8),Z773,Z773⟩,⟨(R u27 Z1398 27),Z5693,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u54 Z2559 54),(R Z7008 u70 70),(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3750,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z964 91),Z5104,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),Z5851,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2830,(R (R Z7737 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u104 Z388 104),Z4659,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u85 Z1126 85),Z5297,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1882 37),(R (R Z6310 u34 34) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4815 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1249,(R Z5472 u36 36),Z1249,Z1249⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6819 u34 34) u98 98),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3266⟩,⟨⟨(R Z801 u8 8),Z4930,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1446,Z5734,Z1446,Z1446⟩,⟨Z2627,Z7114,Z2627,Z2627⟩,Z3441⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3814,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1003,Z5145,Z1003,Z1003⟩,⟨Z1630,Z5974,Z1630,Z1630⟩,Z2866⟩,⟨⟨(R u74 Z489 74),(R Z4751 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1178 85),(R Z5363 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 Z2054 104),(R (R Z6455 u34 34) u98 98),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u44 Z3069 44)⟩,⟨⟨Z700,(R Z4855 u8 8),Z700,Z700⟩,⟨(R Z1331 u10 10),Z5496,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2427,(R Z6928 u70 70),Z2427,Z2427⟩,Z3282⟩,⟨⟨Z819,(R Z5020 u36 36),Z819,Z819⟩,⟨Z1508,(R Z5763 u36 36),Z1508,Z1508⟩,⟨Z2660,(R (R Z7343 u34 34) u98 98),Z2660,Z2660⟩,Z3508⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨Z1029,Z5174,Z1029,Z1029⟩,⟨Z1651,(R Z6046 u70 70),Z1651,Z1651⟩,(R u104 Z2905 104)⟩,⟨⟨(R u27 Z524 27),(R Z4773 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1203,Z5401,Z1203,Z1203⟩,⟨Z2211,(R (R Z6554 u34 34) u98 98),Z2211,Z2211⟩,Z3158⟩,⟨⟨Z752,(R Z4874 u8 8),Z752,Z752⟩,⟨(R u91 Z1379 91),(R Z5550 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2454 44),(R Z6958 u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3309⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5055,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1534,(R Z5785 u36 36),Z1534,Z1534⟩,⟨Z2688,Z7442,Z2688,Z2688⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,Z5070,Z901,Z901⟩,⟨Z1539,Z5793,Z1539,Z1539⟩,⟨Z2695,(R (R Z7452 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z192,Z3862,Z192,Z192⟩,⟨Z1034,Z5179,Z1034,Z1034⟩,⟨Z1656,(R (R (R Z6063 u34 34) u70 70) u98 98),Z1656,Z1656⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z550 91),(R Z4780 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5409,Z1212,Z1212⟩,⟨Z2222,(R (R Z6563 u34 34) u98 98),Z2222,Z2222⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨Z758,(R Z4881 u8 8),Z758,Z758⟩,⟨(R u91 Z1384 91),(R Z5616 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R (R Z6982 u34 34) u70 70) u98 98),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z5091,Z929,Z929⟩,⟨(R u27 Z1560 27),Z5837,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u54 (R Z2777 u38 38) 54),(R (R Z7647 u34 34) u98 98),(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨Z332,(R Z4007 u8 8),Z332,Z332⟩,⟨Z1095,Z5214,Z1095,Z1095⟩,⟨(R (R Z1814 u97 97) u103 103),Z6156,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z605 74),(R Z4797 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1238,Z5451,Z1238,Z1238⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6720 u70 70),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3246⟩,⟨⟨Z778,(R Z4900 u8 8),Z778,Z778⟩,⟨(R u27 Z1403 27),(R Z5708 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z7033 u70 70),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z5113,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),Z5856,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2850,(R (R Z7762 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u104 Z399 104),Z4727,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1155,Z5318,Z1155,Z1155⟩,⟨(R u37 Z1970 37),Z6334,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z673,(R (R Z4828 u8 8) u36 36),Z673,Z673⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5478,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,(R (R Z6844 u34 34) u98 98),Z2392,Z2392⟩,Z3271⟩,⟨⟨Z807,Z4957,Z807,Z807⟩,⟨Z1476,Z5747,Z1476,Z1476⟩,⟨Z2644,(R (R Z7135 u34 34) u98 98),Z2644,Z2644⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3822,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1011,(R Z5153 u36 36),Z1011,Z1011⟩,⟨Z1640,(R (R Z5992 u34 34) u98 98),Z1640,Z1640⟩,Z2877⟩,⟨⟨(R u74 Z499 74),(R (R Z4758 u8 8) u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1184,(R Z5377 u36 36),Z1184,Z1184⟩,⟨(R u121 Z2093 121),(R (R Z6496 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3099 u108 108)⟩,⟨⟨Z726,(R (R Z4861 u8 8) u36 36),Z726,Z726⟩,⟨(R u74 Z1350 74),(R Z5511 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R (R Z6936 u34 34) u70 70) u98 98),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3290⟩,⟨⟨Z826,Z5029,Z826,Z826⟩,⟨Z1514,(R Z5770 u36 36),Z1514,Z1514⟩,⟨(R Z2672 u36 36),(R (R Z7360 u34 34) u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z5076,Z908,Z908⟩,⟨Z1543,Z5805,Z1543,Z1543⟩,⟨Z2699,Z7485,Z2699,Z2699⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3875,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1038,Z5183,Z1038,Z1038⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6086 u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z558 91),(R Z4784 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1222 u8 8),Z5413,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2229 44),(R (R Z6567 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z764,(R Z4885 u8 8),Z764,Z764⟩,⟨(R u91 Z1389 91),(R Z5653 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2523 121),(R (R (R Z6992 u34 34) u70 70) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z5095,Z933,Z933⟩,⟨(R u27 Z1570 27),Z5841,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2811,(R (R Z7688 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4573 u36 36),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u54 Z1111 54),(R Z5270 u36 36),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u104 Z1851 104),(R (R Z6256 u34 34) u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z2953 57)⟩,⟨⟨Z621,(R Z4804 u8 8),Z621,Z621⟩,⟨Z1242,Z5458,Z1242,Z1242⟩,⟨(R u46 Z2341 46),(R Z6730 u70 70),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3258⟩,⟨⟨Z784,Z4904,Z784,Z784⟩,⟨(R u91 Z1424 91),(R Z5712 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2594,(R (R Z7058 u34 34) u98 98),Z2594,Z2594⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3789,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z5132,Z985,Z985⟩,⟨Z1620,Z5864,Z1620,Z1620⟩,⟨(R Z2857 u103 103),Z7796,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4738 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1167,Z5324,Z1167,Z1167⟩,⟨(R u37 Z1974 37),(R (R Z6361 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u46 Z680 46),(R Z4842 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5486,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2404,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2404,Z2404⟩,Z3275⟩,⟨⟨Z811,(R Z4969 u36 36),Z811,Z811⟩,⟨(R u85 Z1487 85),Z5751,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2648,Z7293,Z2648,Z2648⟩,Z3472⟩⟩,⟨⟨⟨Z176,Z3829,Z176,Z176⟩,⟨Z1019,Z5159,Z1019,Z1019⟩,⟨Z1644,Z6022,Z1644,Z1644⟩,Z2892⟩,⟨⟨(R u74 Z506 74),(R Z4762 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1189 85),(R Z5381 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,(R (R Z6534 u34 34) u98 98),Z2117,Z2117⟩,(R Z3103 u108 108)⟩,⟨⟨Z732,(R (R Z4865 u8 8) u36 36),Z732,Z732⟩,⟨(R u27 Z1363 27),Z5535,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2439 46),(R Z6945 u70 70),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3296⟩,⟨⟨Z830,Z5038,Z830,Z830⟩,⟨Z1525,(R Z5774 u36 36),Z1525,Z1525⟩,⟨Z2680,Z7397,Z2680,Z2680⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,Z5081,Z914,Z914⟩,⟨Z1548,Z5812,Z1548,Z1548⟩,⟨(R u54 Z2755 54),(R (R Z7512 u34 34) u98 98),(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R Z272 u38 38),Z3884,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1069 85),Z5188,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1787 u36 36),Z6105,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u44 Z574 44),(R Z4788 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1228,Z5431,Z1228,Z1228⟩,⟨(R u44 Z2236 44),Z6594,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z770,(R Z4889 u8 8),Z770,Z770⟩,⟨(R u91 Z1393 91),(R Z5671 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u54 Z2542 54),(R (R (R Z7000 u34 34) u70 70) u98 98),(R u54 Z2542 54),(R u54 Z2542 54)⟩,Z3341⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R u27 Z941 27),Z5099,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z5848,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2824,(R (R Z7696 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z385,Z4633,Z385,Z385⟩,⟨(R u54 Z1115 54),Z5283,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1878 37),Z6306,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z647,(R Z4810 u8 8),Z647,Z647⟩,⟨Z1246,(R Z5469 u36 36),Z1246,Z1246⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6777,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3263⟩,⟨⟨Z793,Z4922,Z793,Z793⟩,⟨(R u91 Z1428 91),(R Z5716 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2621,Z7090,Z2621,Z2621⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R Z5138 u36 36),Z996,Z996⟩,⟨Z1626,Z5871,Z1626,Z1626⟩,(R u54 Z2861 54)⟩,⟨⟨(R u65 Z443 65),(R Z4744 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),Z5338,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R u102 Z2051 102) 104),Z6398,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u46 Z687 46),(R Z4850 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1307,Z5492,Z1307,Z1307⟩,⟨Z2414,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2414,Z2414⟩,Z3279⟩,⟨⟨Z816,(R Z5014 u36 36),Z816,Z816⟩,⟨Z1501,(R Z5759 u36 36),Z1501,Z1501⟩,⟨Z2654,Z7309,Z2654,Z2654⟩,Z3491⟩⟩,⟨⟨⟨Z183,Z3835,Z183,Z183⟩,⟨Z1026,Z5165,Z1026,Z1026⟩,⟨Z1648,(R Z6040 u70 70),Z1648,Z1648⟩,(R u104 Z2902 104)⟩,⟨⟨(R u74 Z510 74),(R Z4767 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1199,Z5397,Z1199,Z1199⟩,⟨Z2170,(R (R Z6551 u34 34) u98 98),Z2170,Z2170⟩,(R u121 Z3132 121)⟩,⟨⟨Z747,(R Z4871 u8 8),Z747,Z747⟩,⟨(R u27 Z1372 27),(R Z5547 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R Z6950 u70 70),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3305⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5045,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1530,(R Z5780 u36 36),Z1530,Z1530⟩,⟨Z2685,(R (R Z7424 u34 34) u98 98),Z2685,Z2685⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z5085,Z922,Z922⟩,⟨Z1553,Z5818,Z1553,Z1553⟩,⟨(R u54 Z2768 54),(R (R Z7529 u34 34) u98 98),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R Z323 u8 8),Z3890,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5192,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1801,(R (R Z6130 u34 34) u98 98),Z1801,Z1801⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z593 74),(R Z4793 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1233,Z5441,Z1233,Z1233⟩,⟨(R u44 Z2246 44),Z6682,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3234⟩,⟨⟨Z774,(R Z4895 u8 8),Z774,Z774⟩,⟨(R u27 Z1399 27),Z5700,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2571,(R Z7027 u70 70),Z2571,Z2571⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z967 91),(R Z5105 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),Z5852,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2831,(R (R Z7739 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u104 Z389 104),Z4667,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1132,Z5305,Z1132,Z1132⟩,⟨(R u37 Z1883 37),(R (R Z6311 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4816 u8 8) u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1250,Z5473,Z1250,Z1250⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6820,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3267⟩,⟨⟨(R Z802 u8 8),Z4945,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1447,Z5735,Z1447,Z1447⟩,⟨Z2630,(R (R Z7118 u34 34) u98 98),Z2630,Z2630⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3816,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1005,Z5147,Z1005,Z1005⟩,⟨Z1632,Z5986,Z1632,Z1632⟩,Z2868⟩,⟨⟨(R u74 Z492 74),(R Z4752 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1180,Z5366,Z1180,Z1180⟩,⟨(R u104 Z2055 104),(R (R Z6456 u34 34) u98 98),(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z3074⟩,⟨⟨(R u74 Z703 74),(R Z4856 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1344,Z5497,Z1344,Z1344⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z6930 u70 70),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3283⟩,⟨⟨Z820,Z5021,Z820,Z820⟩,⟨Z1509,(R Z5764 u36 36),Z1509,Z1509⟩,⟨Z2662,Z7349,Z2662,Z2662⟩,Z3512⟩⟩,⟨⟨⟨Z188,Z3858,Z188,Z188⟩,⟨Z1030,Z5175,Z1030,Z1030⟩,⟨Z1652,(R Z6058 u70 70),Z1652,Z1652⟩,(R Z2907 u118 118)⟩,⟨⟨(R u91 Z541 91),(R (R Z4774 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1205,Z5403,Z1205,Z1205⟩,⟨Z2214,(R (R Z6555 u34 34) u98 98),Z2214,Z2214⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨Z753,(R Z4875 u8 8),Z753,Z753⟩,⟨(R u91 Z1380 91),Z5579,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u104 Z2469 104),(R Z6971 u70 70),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3310⟩,⟨⟨Z883,Z5056,Z883,Z883⟩,⟨Z1535,(R Z5786 u36 36),Z1535,Z1535⟩,⟨Z2689,(R (R Z7444 u34 34) u98 98),Z2689,Z2689⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,Z5072,Z904,Z904⟩,⟨Z1540,Z5796,Z1540,Z1540⟩,⟨Z2696,Z7459,Z2696,Z2696⟩⟩,⟨⟨Z193,Z3864,Z193,Z193⟩,⟨Z1035,Z5180,Z1035,Z1035⟩,⟨Z1657,(R (R (R Z6064 u34 34) u70 70) u98 98),Z1657,Z1657⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z554 91),(R Z4781 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,Z5410,Z1214,Z1214⟩,⟨(R u44 Z2224 44),(R (R Z6564 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨Z759,(R Z4882 u8 8),Z759,Z759⟩,⟨(R u91 Z1385 91),Z5625,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2488,(R Z6983 u70 70),Z2488,Z2488⟩,Z3315⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3666,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z930,(R Z5092 u36 36),Z930,Z930⟩,⟨(R u27 Z1564 27),Z5838,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u54 (R Z2778 u38 38) 54),(R (R Z7648 u34 34) u98 98),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z334,(R Z4023 u8 8),Z334,Z334⟩,⟨Z1107,Z5233,Z1107,Z1107⟩,⟨(R Z1815 u97 97),Z6166,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2948 57)⟩,⟨⟨Z608,(R Z4798 u8 8),Z608,Z608⟩,⟨Z1239,Z5452,Z1239,Z1239⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3247⟩,⟨⟨Z780,(R Z4901 u8 8),Z780,Z780⟩,⟨(R u91 Z1421 91),(R Z5709 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2591 u98 98),(R Z7036 u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3757,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R Z5128 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,Z5857,Z1606,Z1606⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7764 u34 34) u98 98),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R Z400 u70 70),(R Z4733 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1156,Z5320,Z1156,Z1156⟩,⟨(R u37 Z1971 37),Z6336,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z674,(R Z4834 u8 8),Z674,Z674⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5479,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2398,(R (R Z6846 u34 34) u98 98),Z2398,Z2398⟩,Z3272⟩,⟨⟨Z808,Z4958,Z808,Z808⟩,⟨(R u85 Z1481 85),Z5748,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2645,(R (R Z7136 u34 34) u98 98),Z2645,Z2645⟩,Z3469⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z1014,(R Z5154 u36 36),Z1014,Z1014⟩,⟨Z1641,Z5994,Z1641,Z1641⟩,(R Z2884 u40 40)⟩,⟨⟨(R u74 Z500 74),(R Z4759 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1186 85),(R Z5378 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2100 121),Z6498,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3100⟩,⟨⟨Z728,(R (R Z4862 u8 8) u36 36),Z728,Z728⟩,⟨(R u74 Z1352 74),(R Z5522 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2435,(R Z6941 u70 70),Z2435,Z2435⟩,Z3291⟩,⟨⟨Z827,Z5032,Z827,Z827⟩,⟨Z1520,(R Z5771 u36 36),Z1520,Z1520⟩,⟨(R Z2673 u36 36),(R (R Z7361 u34 34) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,Z5077,Z909,Z909⟩,⟨Z1544,Z5807,Z1544,Z1544⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7488,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3880,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1039,Z5184,Z1039,Z1039⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6088 u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z560,(R Z4785 u8 8),Z560,Z560⟩,⟨(R Z1224 u8 8),(R Z5421 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2230 44),(R (R Z6568 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3207 u110 110)⟩,⟨⟨Z765,(R Z4886 u8 8),Z765,Z765⟩,⟨(R u91 Z1390 91),(R Z5663 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z6996 u34 34) u70 70) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3331⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3729,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z934,Z5096,Z934,Z934⟩,⟨(R u27 Z1571 27),Z5843,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2813,(R (R Z7692 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4575 u36 36),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1112,(R Z5271 u36 36),Z1112,Z1112⟩,⟨Z1854,Z6276,Z1854,Z1854⟩,(R u57 Z2954 57)⟩,⟨⟨Z640,(R Z4806 u8 8),Z640,Z640⟩,⟨Z1243,Z5462,Z1243,Z1243⟩,⟨(R u46 Z2342 46),(R (R Z6738 u34 34) u98 98),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3259⟩,⟨⟨Z787,Z4906,Z787,Z787⟩,⟨(R u91 Z1425 91),(R Z5713 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2600,(R (R Z7072 u34 34) u98 98),Z2600,Z2600⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5134,Z989,Z989⟩,⟨Z1621,Z5866,Z1621,Z1621⟩,(R (R Z2858 u103 103) u117 117)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4740 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1168,Z5326,Z1168,Z1168⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z6362 u34 34) u98 98),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u46 Z681 46),(R Z4846 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5488,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2405,(R Z6917 u70 70),Z2405,Z2405⟩,Z3276⟩,⟨⟨Z813,(R Z5002 u36 36),Z813,Z813⟩,⟨(R u85 Z1493 85),Z5752,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2649,Z7296,Z2649,Z2649⟩,Z3473⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨Z1021,Z5161,Z1021,Z1021⟩,⟨Z1645,Z6026,Z1645,Z1645⟩,(R u104 Z2893 104)⟩,⟨⟨(R u74 Z507 74),(R Z4764 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1190 85),Z5383,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u46 (R u44 Z2118 44) 46),(R (R Z6536 u34 34) u98 98),(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,(R u57 Z3106 57)⟩,⟨⟨Z733,(R (R Z4866 u8 8) u36 36),Z733,Z733⟩,⟨(R u27 Z1364 27),(R Z5544 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2441 44),(R Z6947 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3297⟩,⟨⟨(R u1 Z833 1),Z5039,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1526,(R Z5775 u36 36),Z1526,Z1526⟩,⟨Z2681,Z7400,Z2681,Z2681⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z918,Z5082,Z918,Z918⟩,⟨Z1549,Z5813,Z1549,Z1549⟩,⟨(R u54 Z2762 54),(R (R Z7522 u34 34) u98 98),(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u85 Z1070 85),Z5189,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1788 u36 36),Z6112,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4789 u8 8) u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1229,Z5432,Z1229,Z1229⟩,⟨(R u44 Z2239 44),Z6596,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3211⟩,⟨⟨Z771,(R Z4890 u8 8),Z771,Z771⟩,⟨(R u27 Z1395 27),Z5676,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u54 Z2548 54),(R Z7005 u70 70),(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z5100,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z5849,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2827,Z7728,Z2827,Z2827⟩⟩,⟨⟨(R u104 Z386 104),Z4645,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1122 85),Z5292,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1879 37),Z6308,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z656,(R Z4811 u8 8),Z656,Z656⟩,⟨Z1247,(R Z5470 u36 36),Z1247,Z1247⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z6783 u34 34) u98 98),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3264⟩,⟨⟨Z796,Z4926,Z796,Z796⟩,⟨(R u91 Z1429 91),Z5725,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2623,(R (R Z7108 u34 34) u98 98),Z2623,Z2623⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨Z1001,Z5141,Z1001,Z1001⟩,⟨Z1628,Z5872,Z1628,Z1628⟩,(R u54 Z2863 54)⟩,⟨⟨(R u74 Z486 74),(R Z4747 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u85 Z1176 85),(R Z5353 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R u102 Z2052 102) 104),(R (R Z6453 u34 34) u98 98),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u46 Z691 46),(R Z4851 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1329,Z5494,Z1329,Z1329⟩,⟨Z2415,(R Z6923 u70 70),Z2415,Z2415⟩,Z3280⟩,⟨⟨Z817,(R Z5017 u36 36),Z817,Z817⟩,⟨Z1504,(R Z5760 u36 36),Z1504,Z1504⟩,⟨Z2656,(R (R Z7310 u34 34) u98 98),Z2656,Z2656⟩,Z3495⟩⟩,⟨⟨⟨Z184,Z3837,Z184,Z184⟩,⟨Z1027,Z5171,Z1027,Z1027⟩,⟨Z1649,(R Z6042 u70 70),Z1649,Z1649⟩,Z2903⟩,⟨⟨(R u74 Z511 74),(R Z4768 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1201,Z5399,Z1201,Z1201⟩,⟨(R u44 Z2175 44),(R (R Z6552 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z749,(R Z4872 u8 8),Z749,Z749⟩,⟨(R u27 Z1377 27),(R Z5548 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z6954 u70 70),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3306⟩,⟨⟨(R u65 Z866 65),Z5052,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1531,(R Z5783 u36 36),Z1531,Z1531⟩,⟨Z2686,(R (R Z7434 u34 34) u98 98),Z2686,Z2686⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z5086,Z924,Z924⟩,⟨(R u27 Z1554 27),Z5819,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 Z2771 54),(R (R Z7530 u34 34) u98 98),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R Z324 u8 8),Z3891,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5198 u36 36),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1811,(R (R Z6131 u34 34) u98 98),Z1811,Z1811⟩,(R u121 Z2944 121)⟩,⟨⟨Z596,(R Z4794 u8 8),Z596,Z596⟩,⟨Z1234,Z5442,Z1234,Z1234⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6688,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3236⟩,⟨⟨Z775,(R Z4896 u8 8),Z775,Z775⟩,⟨(R u27 Z1400 27),Z5703,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2582,(R Z7029 u70 70),Z2582,Z2582⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3753,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),Z5109,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1592 91),Z5853,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2832,(R (R Z7740 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨Z396,Z4679,Z396,Z396⟩,⟨(R (R Z1147 u70 70) u118 118),Z5308,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1885 37),(R (R Z6312 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4822 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1251,Z5474,Z1251,Z1251⟩,⟨Z2382,(R (R Z6829 u34 34) u98 98),Z2382,Z2382⟩,Z3268⟩,⟨⟨(R Z803 u8 8),Z4949,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1469 u21 21),Z5736,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2632,(R (R Z7128 u34 34) u98 98),Z2632,Z2632⟩,Z3446⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3817,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1006,(R Z5148 u36 36),Z1006,Z1006⟩,⟨Z1634,(R (R Z5989 u34 34) u98 98),Z1634,Z1634⟩,(R u54 Z2870 54)⟩,⟨⟨(R u74 Z496 74),(R Z4753 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1181,Z5367,Z1181,Z1181⟩,⟨(R u104 Z2056 104),(R (R Z6493 u34 34) u98 98),(R u104 Z2056 104),(R u104 Z2056 104)⟩,Z3091⟩,⟨⟨(R u74 Z709 74),(R Z4857 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1345 74),Z5498,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6931 u70 70),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3284⟩,⟨⟨Z822,Z5022,Z822,Z822⟩,⟨Z1510,(R Z5765 u36 36),Z1510,Z1510⟩,⟨Z2665,(R (R Z7353 u34 34) u98 98),Z2665,Z2665⟩,Z3536⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,⟨Z1031,Z5176,Z1031,Z1031⟩,⟨Z1653,(R Z6060 u70 70),Z1653,Z1653⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z544 91),(R Z4775 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,Z5404,Z1206,Z1206⟩,⟨(R Z2219 u108 108),(R (R Z6556 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u54 (R u46 Z3172 46) 54)⟩,⟨⟨Z754,(R Z4876 u8 8),Z754,Z754⟩,⟨(R u91 Z1381 91),Z5584,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2470 104),(R (R (R Z6972 u34 34) u70 70) u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3311⟩,⟨⟨Z887,Z5062,Z887,Z887⟩,⟨Z1536,(R Z5787 u36 36),Z1536,Z1536⟩,⟨Z2691,(R (R Z7448 u34 34) u98 98),Z2691,Z2691⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29378 ok29378)
