import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s32004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 130854635823270) (lf 8264898033328603856920) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832804051) (lf 81367081844744) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 8781713113267584204826) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 9298167905236374257692) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 999920069864292360) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607277) (lf 15972810794) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 33537051025429) (lf 878300894658461736) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472877) (lf 9371954891426951331886) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821469) (lf 1071960072789655566) (lf 17248821469) (lf 17248821469)) (node (lf 70926889394241) (lf 130855172161606) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1153002877058211860) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 8707754996888236507156) (lf 68727060930605) (lf 68727060930605)) (lf 3277083))) (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (node (lf 11216124835161333661736) (lf 7895918118056491204636) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 52232641372183) (lf 999883785980035080) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 107763145932836) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638710399003) (lf 8412490003615593103390) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492374438441811996) (lf 81366679191566) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719085) (lf 1071965570347876400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832607389) (lf 878304193461829676) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 9298167925027583557696) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426148) (lf 15972810766) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304358772929) (lf 8781713150650979549278) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503581351) (lf 1117002671837872200) (lf 15503581351) (lf 15503581351)) (node (lf 1646791) (lf 417840) (lf 1646791) (lf 1646791)) (node (lf 1080994218402152620) (lf 9445795896623801139220) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 103915996881045) (lf 7822203199355556839452) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868617) (lf 108856349114376) (lf 16711868617) (lf 16711868617)) (node (lf 974951) (lf 8781713118765142343716) (lf 974951) (lf 974951))) (node (node (lf 10671562903) (lf 878288799225069596) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 8412490009113151242280) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 999883785980035086) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 108864268189756) (lf 2089087) (lf 2089087))) (node (node (lf 4362330141) (lf 954870335063883822) (lf 4362330141) (lf 4362330141)) (node (lf 4362592305) (lf 9298276029010826690656) (lf 4362592305) (lf 4362592305)) (node (lf 61029808365639) (lf 90169885884436) (lf 61029808365639) (lf 61029808365639)) (lf 9482761497348356702400)) (node (node (lf 90067113590792198824411146) (lf 1080981571400237142) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 13289021510) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 990876586591256602) (lf 140203907735787) (lf 140203907735787)) (lf 3522869))) (node (node (node (lf 122891) (lf 3391859) (lf 122891) (lf 122891)) (node (lf 1564851) (lf 8412580074508629049372) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 990895278289027080) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 1071964470836232234) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738707987) (lf 878294296917508126) (lf 50031738707987) (lf 50031738707987)) (node (lf 95509714830349899919622172) (lf 8265006130714777223212) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161129118) (lf 103358119886862) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2105473) (lf 122058944790596) (lf 2105473) (lf 2105473))) (node (node (lf 2885984291) (lf 1026927929504596020) (lf 2885984291) (lf 2885984291)) (node (lf 565315) (lf 120958292295694) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 1062930883168043028) (lf 8255283307) (lf 8255283307)) (lf 3244303)) (node (node (lf 12684992677) (lf 1117019164512288870) (lf 12684992677) (lf 12684992677)) (node (lf 1974473) (lf 15973376110) (lf 1974473) (lf 1974473)) (node (lf 1657395039200722992) (lf 108861986488346) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 62125695688749) (lf 7084360455804573614104) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785941) (lf 999880487445102600) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 11006197796) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 9150666010240467468316) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 1153042459476590600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 1153052355081388074) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241361941) (lf 954870334661230632) (lf 6241361941) (lf 6241361941)) (node (lf 139100905971869) (lf 7822284277342989189172) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 1062957271447273486) (lf 7181475939) (lf 7181475939)) (node (lf 70926084087873) (lf 9445804931310846591046) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8412526037914533249156) (lf 1026927930309902400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 1112496871106445348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314407980) (lf 120956211920916) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 417811) (lf 9297870667660967264284) (lf 417811) (lf 417811)) (node (lf 12618104422856248573974) (lf 1153006175592333320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 108862657576996) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665770) (lf 8855220868584682405918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 990873288056143886) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653501) (lf 1071977664975962160) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6375596059) (lf 963877534184423468) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 9372026958916594040896) (lf 8523341855) (lf 8523341855)) (node (lf 125909316706469) (lf 6936669407425293664276) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224686305) (lf 140753327095916) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 26940786663433) (lf 1144024269602144328) (lf 26940786663433) (lf 26940786663433)) (node (lf 647179) (lf 1112496872717058108) (lf 647179) (lf 647179)) (node (lf 69826572574827) (lf 90170288537626) (lf 69826572574827) (lf 69826572574827)) (lf 3260715))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759972) (lf 9371729701549977747484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 129749620178952) (lf 16711950549) (lf 16711950549)) (node (lf 2023655) (lf 108856349163562) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 878300893853155356) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860077) (lf 8412580081105698816040) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 1153006175592333326) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 122058407919676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6510092319) (lf 1026927929101942830) (lf 6510092319) (lf 6510092319)) (node (lf 8657575997) (lf 3422945288) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526599) (lf 81367082024980) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 90068884532267569981440010) (lf 1026943873429831776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 14765416540) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 1071941381091885082) (lf 140203907735727) (lf 140203907735727)) (lf 3506487))) (node (node (node (lf 1417373) (lf 3539315) (lf 1417373) (lf 1417373)) (node (lf 1564823) (lf 8265096193911231774748) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 990899676335603720) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 1071965570347876394) (lf 8523833403) (lf 8523833403))) (node (node (lf 85232590957988797898440714) (lf 900827138461597726) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187741) (lf 8412724198492798189612) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 122052099260430) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 130855037943876) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1112492471986126868) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 103364025614356) (lf 7449960491) (lf 7449960491)) (lf 3178773)) (node (node (lf 129754989961380) (lf 1135039060579942512) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698586323) (lf 84664140283912) (lf 14698586323) (lf 14698586323)) (node (lf 17248952557) (lf 8191345245313766752282) (lf 17248952557) (lf 17248952557)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 35737416605737) (lf 9371954879332323426328) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416773) (lf 1153002877057400840) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 999889283538354212) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 9372080982320913285148) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 1153043558988234760) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 990899676335603760) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 1035935127954047016) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697948) (lf 9298023806540972556346) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 1153030364848504846) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002353) (lf 129757136912476) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 16577232932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 122055723565076) (lf 139104396091627) (lf 139104396091627)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 1466515) (lf 7084306414808068325404) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 990882084149297160) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 9445723847825856102436) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004373065261234) (lf 9371810767442782191646) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266232520860) (lf 1071938082556772366) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 15972810800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882915343) (lf 1080971124496269356) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 9371954905720602493000) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 8191048004439824875540) (lf 134705543946405) (lf 134705543946405)) (lf 141303956250817)) (node (node (lf 10920724715757726105608) (lf 1035944475614822484) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328519692063621130) (lf 1112511166905303108) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438324271) (lf 882790193923702810) (lf 69826438324271) (lf 69826438324271)) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 417831) (lf 8264979100320919928860) (lf 417831) (lf 417831)) (node (lf 16711852185) (lf 108856349163528) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 129749620228138) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677893641) (lf 954870333855924252) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311925) (lf 9298167911833444024360) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 882795691481792526) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985951) (lf 8117459212916736180292) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6510092313) (lf 1116999921649516590) (lf 6510092313) (lf 6510092313)) (node (lf 141300197728441) (lf 135802839924744) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108016365720846534) (lf 1062930883167993876) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178761)) (node (node (lf 59926672416811) (lf 1135030264486920288) (lf 59926672416811) (lf 59926672416811)) (node (lf 1827023) (lf 16577708126) (lf 1827023) (lf 1827023)) (node (lf 9372026984762365821102) (lf 8117450182627737239578) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3440955))) (node (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023575) (lf 9298113862040845713436) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 1071964470836232200) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 1062970465587003434) (lf 16980598971) (lf 16980598971))) (node (node (lf 981871590655615122) (lf 1008913529518686238) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021045) (lf 8855301942174068244526) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585337444088922204) (lf 120952453464078) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023743073) (lf 9445804930211334963268) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88253503491431971867082756) (lf 954870335869190202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868501719538221060) (lf 891811142442729492) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846266603) (lf 8191237155624174780436) (lf 16846266603) (lf 16846266603)) (lf 3293461)) (node (node (lf 26941189316623) (lf 1144052856904466556) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 103358119657480) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 9445723842328297963546) (lf 1007715) (lf 1007715)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681343016) (lf 6862900449926877265948) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206549) (lf 846761396367736840) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 103365099356196) (lf 8121131061) (lf 8121131061))) (node (node (lf 83417800140907063963435012) (lf 3211649) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416524441) (lf 8855193846986918133790) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 1071986461069115400) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768189) (lf 1071964470836232240) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 8412724209487914467392) (lf 4362592303) (lf 4362592303)) (node (lf 55531981545509) (lf 1153042459476590606) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358969569) (lf 9445795936206219739228) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15503532199) (lf 1008916280780783688) (lf 15503532199) (lf 15503532199)) (node (lf 40136939708425) (lf 107760126033968) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 129752305074196) (lf 132507057823917) (lf 132507057823917)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 9150341751067296202780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868629) (lf 1153011673150554120) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 9445732855025110859812) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 1116999920173121560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 9371954882630858309662) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 84665616777230) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345000124) (lf 107764756545596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552459926) (lf 878300895061114926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 9372081006510169096264) (lf 12819226783) (lf 12819226783)) (node (lf 1099004218327990436) (lf 9445426601454356086804) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9482770506747171700928)) (node (node (lf 11342758052) (lf 1144030866671910996) (lf 11342758052) (lf 11342758052)) (node (lf 1794243) (lf 16577495108) (lf 1794243) (lf 1794243)) (node (lf 110620845065368920025317422) (lf 10335109146) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564857) (lf 9371783744745506291740) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 129749620228104) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 990899676335603754) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393365) (lf 1080971123422527516) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 7084360466799689891884) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 11006148622) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 120959433146436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1297089473536049176) (lf 878307492533633076) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 140750441922748) (lf 135804584968200) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870067985174806694) (lf 891794094777827348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293449)) (node (node (lf 33538393350181) (lf 1117018065000661092) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 1153057309192093790) (lf 16040845519) (lf 16040845519)) (node (lf 62129856946225) (lf 8781532969282489057306) (lf 62129856946225) (lf 62129856946225)) (lf 3326269))) (node (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 9371909845535072895004) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 13288128520) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 1062971565098647594) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 8486511175887282241582) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 130849266073614) (lf 1843423) (lf 1843423)) (node (lf 70926889590881) (lf 9445723866517553774662) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 99517413499043) (lf 1080971125435793466) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276696404162) (lf 12013699092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 9445615752638705991700) (lf 1941613) (lf 1941613)) (lf 3490073)) (node (node (lf 12752117926) (lf 7084252369413516525592) (lf 12752117926) (lf 12752117926)) (node (lf 12544308438262509879364) (lf 114696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023669) (lf 9445732849527552720922) (lf 2023669) (lf 2023669)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 130854635823270) (lf 6420241640352802766872) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916741) (lf 846758097832804360) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 9445804907121590779930) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 9371954881531346681884) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 14764703752) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607261) (lf 17180917802) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 51129237069845) (lf 878304193193394216) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472861) (lf 7084387492795500675124) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 990899676335603726) (lf 17248821469) (lf 17248821469)) (node (lf 70926621089889) (lf 140750776959046) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151028807) (lf 135800021188634) (lf 56630151028807) (lf 56630151028807)) (node (lf 68726792429613) (lf 8781541973183208931348) (lf 68726792429613) (lf 68726792429613)) (lf 3293467))) (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (node (lf 434227) (lf 8264852999531353325596) (lf 434227) (lf 434227)) (node (lf 12618104422856248672326) (lf 10334978056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852564533) (lf 8707745998485074772004) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626131) (lf 878294296514854936) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064422427) (lf 7084333437505344225310) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 81367081844750) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 999920069864292400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341883) (lf 9371954901322555981888) (lf 8523341883) (lf 8523341883)) (node (lf 13134604253569890156580) (lf 17180917774) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141304224751857) (lf 9445795937305731367006) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15503515783) (lf 1135017070347386952) (lf 15503515783) (lf 15503515783)) (node (lf 1646789) (lf 1466416) (lf 1646789) (lf 1646789)) (node (lf 1135039063399415980) (lf 9445804903823055896596) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (node (lf 134702859460773) (lf 8264925057125391384604) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430052505) (lf 120952453414920) (lf 14430052505) (lf 14430052505)) (node (lf 974935) (lf 9445795905419894161444) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 878294296783290396) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504365) (lf 8264925063722461151272) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 10334978062) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 8781541995173441486908) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6509813789) (lf 963877534318641198) (lf 6509813789) (lf 6509813789)) (node (lf 4362575929) (lf 9372063005305799114848) (lf 4362575929) (lf 4362575929)) (node (lf 61029808136231) (lf 8707601874500905631764) (lf 61029808136231) (lf 61029808136231)) (lf 3162371)) (node (node (lf 90068884478223274941366282) (lf 1117010368419266646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 16577511494) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 999883785980215322) (lf 140203907735783) (lf 140203907735783)) (lf 3359031))) (node (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 1466535) (lf 9298023790048298139676) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 12616957960) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615723) (lf 1153029265336860714) (lf 8389615723) (lf 8389615723))) (node (node (lf 85231410240267290920763402) (lf 783713201077731358) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 95509714830349899516968988) (lf 9298023798844391161900) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918370892693662) (lf 107756703268878) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841401) (lf 8707863109667572662340) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235063971) (lf 1035935128759353396) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 1466382) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1071938082557001748) (lf 7315742763) (lf 7315742763)) (lf 3260687)) (node (node (lf 130304812884133) (lf 1135033563021803622) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974497) (lf 17181335680) (lf 1974497) (lf 1974497)) (node (lf 141303419363565) (lf 8707755000186771390490) (lf 141303419363565) (lf 141303419363565)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3539285) (lf 548871) (lf 548871)) (node (lf 35737416622121) (lf 7822284261949826400280) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 9932275720) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 1153011673150603300) (lf 1859795) (lf 1859795))) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953526453) (lf 9372026939125384740892) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 14898937864) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 882808885621522480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6241624093) (lf 963877533915988008) (lf 6241624093) (lf 6241624093)) (node (lf 139100905906333) (lf 8265006135112823734324) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 1071964470836232206) (lf 15504023779) (lf 15504023779)) (node (lf 116061638510497148659695712) (lf 122060555403356) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 8412526040113556504708) (lf 1035935129564659776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 11006271524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 8707854076080038838292) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244321))) (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1482931) (lf 9371657643955939688476) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 90163174998024) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 8191345250811324891172) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136316053) (lf 900827138058944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 7084387480700872769566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 999880487445102606) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 14898937904) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080563215) (lf 1008913530458210348) (lf 2080563215) (lf 2080563215)) (node (lf 12953575611) (lf 9372062987713613070400) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 7231817312605183361044) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224686273) (lf 140753461313646) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 26940786647049) (lf 963886881576763476) (lf 26940786647049) (lf 26940786647049)) (node (lf 745539) (lf 12617932860) (lf 745539) (lf 745539)) (node (lf 69826572574823) (lf 8707601877799440515098) (lf 69826572574823) (lf 69826572574823)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 7084360458003596869660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 130849266024456) (lf 15101239449) (lf 15101239449)) (node (lf 2023639) (lf 120952453464106) (lf 2023639) (lf 2023639))) (node (node (lf 14429708439) (lf 878304192388087836) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860061) (lf 9298023796645367906344) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 90162772344846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711701987074490430) (lf 129754989428796) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4362313753) (lf 1035935128356700206) (lf 4362313753) (lf 4362313753)) (node (lf 4362543153) (lf 7986348040) (lf 4362543153) (lf 4362543153)) (node (lf 131407143526567) (lf 990873288056324116) (lf 131407143526567) (lf 131407143526567)) (lf 3514795)) (node (node (lf 1417261) (lf 1035951072684589152) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 16577691740) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 7231970438291049119770) (lf 140203773452463) (lf 140203773452463)) (lf 3522871))) (node (node (node (lf 11544002692) (lf 3252619) (lf 11544002692) (lf 11544002692)) (node (lf 2023615) (lf 8412670146501176623132) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 999906875724562440) (lf 6241869907) (lf 6241869907)) (node (lf 17114833147) (lf 1153030364848504874) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590957989897410068490) (lf 954870333990141982) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139101174472891) (lf 9298185928430976794668) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338141) (lf 344078) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808625) (lf 140750642741316) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 55528357437477) (lf 1144021519816441908) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 882803943187972116) (lf 1859779) (lf 1859779)) (node (lf 8255266859) (lf 8781496937186935144468) (lf 8255266859) (lf 8255266859)) (lf 3195157)) (node (node (lf 1433647) (lf 1144046259834699888) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 90162369511432) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541484) (lf 120956614574106) (lf 140753663541484) (lf 140753663541484)) (lf 3293509)))) (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (node (lf 62125695672361) (lf 6198817663272125448220) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295802005) (lf 738675003700232200) (lf 14295802005) (lf 14295802005)) (node (lf 8389599349) (lf 11006246948) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 6420223629252828135454) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 15838576648) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 999906875724562480) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 1080971124227833896) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808193998979228) (lf 9371846811632964010042) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 999920069864292366) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 130856648556636) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1153019921904435236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639781) (lf 8707863083279293595668) (lf 139104127639781) (lf 139104127639781)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 7822176177757792567324) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 999889283538255880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 122056797306916) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957885309074) (lf 1026927927625547800) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150620029082) (lf 9371846796239801221150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 1153002877057400846) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104127525053) (lf 17180917808) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592731) (lf 1116999921515298860) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 9371972920119112007752) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 84672327663636) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956119745)) (node (node (lf 10920724719606218145800) (lf 1080980471888609364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695939) (lf 13153894451) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 891797393312661530) (lf 69826438291503) (lf 69826438291503)) (lf 3309873))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 516135) (lf 8412553052910864777244) (lf 516135) (lf 516135)) (node (lf 16711950537) (lf 120952453464072) (lf 16711950537) (lf 16711950537)) (node (lf 1693419988264583224) (lf 882808885621522474) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825410057) (lf 1008913529384468508) (lf 3825410057) (lf 3825410057)) (node (lf 35738221912093) (lf 6862972516317008347180) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 891802890870751246) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985919) (lf 108864805060676) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1297071879068287000) (lf 1135014320159031342) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 106115624304824) (lf 120958292295688) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720846502) (lf 1071938082556952596) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211529)) (node (node (lf 33538124898341) (lf 1144037463741677664) (lf 33538124898341) (lf 33538124898341)) (node (lf 1958095) (lf 1062971569863491678) (lf 1958095) (lf 1958095)) (node (lf 9372022478413690945710) (lf 8191237158922709663770) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3522875))) (node (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361316282518) (lf 9371900838335818137628) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107586587) (lf 1153029265336860680) (lf 6107586587) (lf 6107586587)) (node (lf 17114816747) (lf 1071977664975962154) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983952629915) (lf 1026927928028200990) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399599773) (lf 8855337970971087274030) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 122052099309582) (lf 15101321437) (lf 15101321437)) (node (lf 70927023743041) (lf 8191345269503022563398) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88255274414894044227608610) (lf 1008913531397734458) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940559313576148996) (lf 891794098066341908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943843) (lf 107762072190996) (lf 16040943843) (lf 16040943843)) (lf 3326229)) (node (node (lf 34637904994319) (lf 5829873772398985314328) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132995625029) (lf 107756703039496) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 122056126218266) (lf 1007699) (lf 1007699)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (node (lf 11216124826914795126824) (lf 7084261378811794538524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002017000365523092) (lf 882790193923571720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 7305793448880598712356) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980732527781374738436) (lf 3309953) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622825) (lf 6420241643651337650206) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 1153051255569743880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 990900775847247920) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684861589) (lf 783720897659125804) (lf 12684861589) (lf 12684861589)) (node (lf 4362592287) (lf 8486511185782886891584) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 14898937870) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358969537) (lf 129757271130206) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745419427) (lf 1026930679290298440) (lf 11745419427) (lf 11745419427)) (node (lf 180324806475784) (lf 135802839924784) (lf 180324806475784) (lf 180324806475784)) (node (lf 139104396091565) (lf 130851816718356) (lf 139104396091565) (lf 139104396091565)) (lf 3375401))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337364) (lf 9297915703657241051164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150809) (lf 3221569544) (lf 14430150809) (lf 14430150809)) (node (lf 9298276040562678857908) (lf 129753378816036) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 6420241649148895789096) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701915) (lf 846761396367736846) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513899808129212) (lf 8781532987974186729532) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122058542669978) (lf 864786790463569966) (lf 122058542669978) (lf 122058542669978)) (node (lf 17114325167) (lf 9371954913417183887446) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 7231862348601457147924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9482770506747171569856)) (node (node (lf 12349415590) (lf 1008923977362178134) (lf 12349415590) (lf 12349415590)) (node (lf 1925315) (lf 1062957276212330564) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567638062) (lf 1062934181702877210) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3424565))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515687) (lf 7379562406379015110684) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 130849266073608) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018041) (lf 999906875724562474) (lf 17249018041) (lf 17249018041))) (node (node (lf 101165338640532) (lf 1116999920441557020) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570810909) (lf 9297969755648862617644) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 1062939679260966926) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106302) (lf 8707854102468317904964) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089473536032792) (lf 900827139937992756) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 140750441922744) (lf 417800) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925227) (lf 990873288056373268) (lf 1925227) (lf 1925227)) (lf 3326217)) (node (node (lf 59926672416805) (lf 1135032463510175844) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695945) (lf 15838576691) (lf 1695945) (lf 1695945)) (node (lf 70926084202545) (lf 9445615755937240875034) (lf 70926084202545) (lf 70926084202545)) (lf 3350935))) (node (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 3825639449) (lf 8412724189696705167388) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 1062958370958917640) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 1071978764487606314) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378261) (lf 1144021518340046878) (lf 1946378261) (lf 1946378261)) (node (lf 106115557138589) (lf 8855446057362144362542) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821471) (lf 882808885621522446) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590849) (lf 122059079008326) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413531813) (lf 1116999922454822970) (lf 99517413531813) (lf 99517413531813)) (node (lf 954873085387358340) (lf 9933086740) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792478821) (lf 8117459186528457113620) (lf 68726792478821) (lf 68726792478821)) (lf 3162395)) (node (node (lf 130854635823270) (lf 8264843990133075312664) (lf 130854635823270) (lf 130854635823270)) (node (lf 12544200348022960848916) (lf 130849265795080) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056437) (lf 129752707727386) (lf 2056437) (lf 2056437)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 26941189365801) (lf 8264925054926368129048) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 882786895388639240) (lf 14295916693) (lf 14295916693)) (node (lf 2023603) (lf 882795691481841700) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 9298185919634883772444) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 1062970465587003400) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 1071986461069115434) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569883) (lf 878307491728326696) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 9297996781644673400884) (lf 103915996946589) (lf 103915996946589)) (node (lf 2105569) (lf 999906875724562446) (lf 2105569) (lf 2105569)) (node (lf 70926621089857) (lf 8781713137456840015942) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8412526040113757855906) (lf 963877535526600768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 882803943590625306) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788193594314408036) (lf 9445624759837960749076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326235))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 8412426952121298173980) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 1062934181702746120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 8781532974780047196196) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 67624059232283) (lf 7822203200455068467230) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103322218709) (lf 846758097832804366) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 14764703792) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9150666030031676768320) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 1153051255569743886) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751841) (lf 9445804944504986124382) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8486285992611741450374) (lf 1144024264971190283) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 974896) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 738675004505620506) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460757) (lf 8855220867485170778140) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711868569) (lf 122052099260424) (lf 16711868569) (lf 16711868569)) (node (lf 2040055) (lf 9445804912619148918820) (lf 2040055) (lf 2040055))) (node (node (lf 10671546515) (lf 878296495806578716) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504349) (lf 7084387486198430908456) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 1062934181702746126) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747998) (lf 120958896275516) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4362330137) (lf 1008901980485607470) (lf 4362330137) (lf 4362330137)) (node (lf 4362575921) (lf 9372081019704308629600) (lf 4362575921) (lf 4362575921)) (node (lf 13208400242012121219110) (lf 8781388850795878055956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195139)) (node (node (lf 90068884532267570048622602) (lf 1135024766928781398) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 999920075568562268) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 10335158298) (lf 132507192058031) (lf 132507192058031)) (lf 3408183))) (node (node (node (lf 352267) (lf 3473779) (lf 352267) (lf 352267)) (node (lf 1466519) (lf 8265042150715703230492) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 1071960072789655560) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615675) (lf 13288128554) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590831888008332066826) (lf 878300893987373086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187765) (lf 9371846803936382615596) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 108856349114382) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841393) (lf 8781650085962545086532) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351717) (lf 1080971125033140276) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 2023438) (lf 1614019) (lf 1614019)) (node (lf 7449960547) (lf 7231970434992514236436) (lf 7449960547) (lf 7449960547)) (lf 3293455)) (node (node (lf 15906218149) (lf 1144040762276560998) (lf 15906218149) (lf 15906218149)) (node (lf 131956429406408) (lf 17181892736) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194349) (lf 8781541976481743814682) (lf 16175194349) (lf 16175194349)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 62125695688745) (lf 8265006119719660945432) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482325) (lf 1062930883167813640) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 882795691481890852) (lf 1859763) (lf 1859763))) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416622761) (lf 9298275991627431346204) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 1062971565098647560) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 12616958000) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 1008913530189774888) (lf 51131384569877) (lf 51131384569877)) (node (lf 7084401006900703232156) (lf 9298023803242437673012) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 13288128526) (lf 15772459235) (lf 15772459235)) (node (lf 116061638501487749844697152) (lf 8707863122861712195676) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 8412526040113757855876) (lf 1080971125838446656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768159698950) (lf 12013830180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314358828) (lf 8781641052375011262484) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 1532083) (lf 6420223628153316507676) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 846766893925957640) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 120957285662756) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136348821) (lf 954870333587488792) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001394393243) (lf 8265006123018195828766) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 9932275726) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664527069) (lf 1062971565098647600) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4228112399) (lf 1026927928967725100) (lf 4228112399) (lf 4228112399)) (node (lf 12953575599) (lf 9371900862525073948744) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 7305604288900155785236) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224555201) (lf 9445804952201567518828) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31339370061833) (lf 1008922877850550356) (lf 31339370061833) (lf 31339370061833)) (node (lf 876611) (lf 16577429564) (lf 876611) (lf 876611)) (node (lf 62129856897071) (lf 9445471640749164757018) (lf 62129856897071) (lf 62129856897071)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 140746078633992) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 122052099309610) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 9371846801737359360040) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 90163174998030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457101795695841518534718) (lf 130854501072956) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509797401) (lf 1080959575597277230) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 135802302988296) (lf 8657575985) (lf 8657575985)) (node (lf 127008828350631) (lf 999880487445282836) (lf 127008828350631) (lf 127008828350631)) (lf 3547567)) (node (node (lf 26941055131685) (lf 1080987068958376032) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731087) (lf 14898937907) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 103364428267546) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359035))) (node (node (node (lf 9961448981879698046982) (lf 3375481) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1368215) (lf 8855392004271011168284) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 13153894408) (lf 8255152219) (lf 8255152219)) (node (lf 16980599019) (lf 999920069864292394) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665325) (lf 7084387489496965791790) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838175) (lf 107756703318030) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 8781713136357328388164) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894308389) (lf 878307492936286266) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1112496870032703508) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 7305793440084505690132) (lf 16040960235) (lf 16040960235)) (lf 3227925)) (node (node (lf 26941189349391) (lf 1135043458626453624) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 2818686984) (lf 14430134419) (lf 14430134419)) (node (lf 1007733) (lf 8707854079378573721626) (lf 1007733) (lf 1007733)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446957) (lf 6420178592157042720796) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416725) (lf 84665214124040) (lf 16443416725) (lf 16443416725)) (node (lf 8121131109) (lf 7231970443788607258660) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 7084306415907579953182) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 15972810760) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768237) (lf 13153894448) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12684861595) (lf 1116999921246863400) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 14764703758) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 140752253354076) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6912598055) (lf 954873085252239432) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 1466410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639725) (lf 8781650059574266019860) (lf 139104127639725) (lf 139104127639725)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 33538930286613) (lf 8264898035527627112476) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101255893) (lf 11006148616) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 8707863092075386617892) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 1035935126880305176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126003273486450842) (lf 8412724190796216795166) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232471708) (lf 738675003700232206) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345131228) (lf 7305793462074738245692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 104464276209814) (lf 1135014320024813612) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819325087) (lf 9371981927318366765128) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 8707556838504631844884) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141303419248833)) (node (node (lf 101166412513444) (lf 1117009268907638868) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794255) (lf 13154803780) (lf 1794255) (lf 1794255)) (node (lf 61029808201775) (lf 990876586591207450) (lf 61029808201775) (lf 61029808201775)) (lf 3326257))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123072213014) (lf 9150422815860589019164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 122052099309576) (lf 15101141145) (lf 15101141145)) (node (lf 1693423836756623416) (lf 12616957994) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10330428896601853558792) (lf 1026927927893983260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311917) (lf 7084333445201925619756) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 990882084149297166) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 8707755023276515573828) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1297089471254331416) (lf 1144021519413788718) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1153027620231151800) (lf 135804450734088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108012517094375590) (lf 1153002877057581076) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227913)) (node (node (lf 59926403964965) (lf 1035953271707844708) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 1112518865231642718) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 107762474844186) (lf 1974385) (lf 1974385)) (lf 3178813))) (node (node (node (lf 81605370723245044522893318) (lf 3473785) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 8255135771) (lf 990900775847247880) (lf 8255135771) (lf 8255135771)) (node (lf 17114816731) (lf 1153042459476590634) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983818403986) (lf 1080971123556745246) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021037) (lf 9371846805035894243374) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 393230) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 120959567364166) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88255274378863047984037892) (lf 1026927929907249210) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 990890334245060628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846282987) (lf 8707745989688981749780) (lf 16846282987) (lf 16846282987)) (lf 3375385)) (node (node (lf 61026184060943) (lf 6641530511643681980440) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327672045637) (lf 120952453185544) (lf 64327672045637) (lf 64327672045637)) (node (lf 811091) (lf 8707863086577828479002) (lf 811091) (lf 811091)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 11216124835161333678124) (lf 7379409283991684235292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 891797393312530440) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8117450188125295378468) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840616371656237074) (lf 107213926793227) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16711622809) (lf 7084324430306089467934) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 1153052355081388040) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180221) (lf 13288128560) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832345237) (lf 878297596391964716) (lf 14832345237) (lf 14832345237)) (node (lf 8523358271) (lf 8855446067257749012544) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 1153043558988234766) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358904033) (lf 130856782774366) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 135804450734128) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 140747421515796) (lf 139104127590573) (lf 139104127590573)) (lf 3408169))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 93091568007182266614972436) (lf 9371702679952213475356) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950551) (lf 103358119886856) (lf 16711950551) (lf 16711950551)) (node (lf 991351) (lf 130852890460196) (lf 991351) (lf 991351))) (node (node (lf 5838675991) (lf 1144021517937393688) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 6862963506918730334248) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690034719) (lf 882790193923571726) (lf 53332690034719) (lf 53332690034719)) (node (lf 9335178535360133824700) (lf 9445615774628938547260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122058542669974) (lf 878307492130979886) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820014244) (lf 7305649324896429572116) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 9482770506746634698944)) (node (node (lf 12349415588) (lf 1026938375871692886) (lf 12349415588) (lf 12349415588)) (node (lf 1925339) (lf 1071964475467087940) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332299202606) (lf 882790193923751962) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3473717))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515671) (lf 7822284264148849655836) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 882808885621522440) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153058410315284664) (lf 13153894442) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 7084387488397454164012) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 1071946878649925646) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099733975230) (lf 8781641078763290329156) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 140750441906360) (lf 1466376) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449976939) (lf 999880487445331988) (lf 7449976939) (lf 7449976939)) (lf 3162383)) (node (node (lf 59927477755949) (lf 1144039662764933220) (lf 59927477755949) (lf 59927477755949)) (node (lf 1974479) (lf 15839158380) (lf 1974479) (lf 1974479)) (node (lf 70926084186161) (lf 8117459189826991996954) (lf 70926084186161) (lf 70926084186161)) (lf 3440961))) (node (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 8120639541) (lf 8855446047466539712540) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 1071965570347876360) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 1153043558988234794) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878299) (lf 878296496611885096) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 9150593962542034059310) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 990895278289027086) (lf 17248821471) (lf 17248821471)) (node (lf 70926889525345) (lf 8781650087062056714310) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125905692598437) (lf 1135014320964337722) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 16577101844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 8191246162823429537812) (lf 68727060930661) (lf 68727060930661)) (lf 3195163)) (node (node (lf 15973343398) (lf 7084261376612771282968) (lf 15973343398) (lf 15973343398)) (node (lf 12544308438262509879316) (lf 140746078404616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007267) (lf 130852219371546) (lf 2007267) (lf 2007267)) (lf 3260747))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 35737416622125) (lf 9297942723055982067736) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785989) (lf 990873288056143880) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056419) (lf 999889283538305060) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 9371972895929856196636) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 1071977664975962120) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 1153051255569743914) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4093878293) (lf 900827139132686376) (lf 4093878293) (lf 4093878293)) (node (lf 139100905971885) (lf 7379562419573154644020) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 13153894414) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 9445795924111591833670) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56629748359175) (lf 10335182874) (lf 56629748359175) (lf 56629748359175)) (node (lf 13429734148749317144620) (lf 8191345242015231868948) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 8855148809891132719132) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 1071941381091704840) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 9445615761434799013924) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 878300893584719896) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576050203) (lf 8264925058224903012382) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890928797) (lf 891794094777597966) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 1062970465587003440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080595983) (lf 954870334929666092) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 9298239982621621616704) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 693635709696950292) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 130857722298476) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1384489) (lf 1144024264971190339) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 882808893070671932) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 7231862351899992031258) (lf 1957999) (lf 1957999)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 9150368772665060474908) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101239497) (lf 344072) (lf 15101239497) (lf 15101239497)) (node (lf 2089207) (lf 107756703318058) (lf 2089207) (lf 2089207))) (node (node (lf 14429642899) (lf 878297595318222876) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 8265006128515753967656) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 1071941381091704846) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 8781641074365243818044) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6509813785) (lf 1008913530592428078) (lf 6509813785) (lf 6509813785)) (node (lf 70922862567473) (lf 9372063014101892137072) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400238163494748198) (lf 9445471637450629873684) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227907)) (node (node (lf 90068884532266470469812234) (lf 1144031966183538774) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302181903) (lf 1112511168515915868) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 1062934181702926362) (lf 140203907735759) (lf 140203907735759)) (lf 3424567))) (node (node (node (lf 1417349) (lf 3506547) (lf 1417349) (lf 1417349)) (node (lf 1564839) (lf 9371846795140289593372) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 891820483057057800) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 1062958370958917674) (lf 8523833435) (lf 8523833435))) (node (node (lf 85232590957989897477251082) (lf 878307491057238046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187757) (lf 8412670155297269645356) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 120952453414926) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 129755526299716) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528894275619) (lf 1116999922052169780) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630403) (lf 135799618535444) (lf 1630403) (lf 1630403)) (node (lf 8255299691) (lf 8117414150532183326740) (lf 8255299691) (lf 8255299691)) (lf 3326223)) (node (node (lf 15906349229) (lf 1117024662070427760) (lf 15906349229) (lf 15906349229)) (node (lf 5839167571) (lf 81365202747400) (lf 5839167571) (lf 5839167571)) (node (lf 17248952559) (lf 9445624763136495632410) (lf 17248952559) (lf 17248952559)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 62126769446959) (lf 9371846792941266337816) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832803989) (lf 1071938082556772360) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056518695862450) (lf 891802890870849572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 9372062967922403770396) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 1071978764487606280) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 891820483057057840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361557) (lf 1026927928699289640) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808194401697964) (lf 9371846808334429126708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 1062958370958917646) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 9445732885811436437596) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 11006828580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057873125) (lf 9445723839029763080212) (lf 132507057873125) (lf 132507057873125)) (lf 3326241))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 6862945485923151052828) (lf 1466531) (lf 1466531)) (node (lf 14430134423) (lf 882795691481792520) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 8781641061171104284708) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 963877532842246168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855787295844221082) (lf 8855301933377975222302) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008927827197329564) (lf 1062930883167813646) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664527037) (lf 15838576688) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6375596047) (lf 1035935128222482476) (lf 6375596047) (lf 6375596047)) (node (lf 12953575583) (lf 9371909869724328706120) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 8117261028144852451348) (lf 130307497435301) (lf 130307497435301)) (lf 141303956250849)) (node (node (lf 10920724719606218145828) (lf 1026937276360065108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 999906881429028932) (lf 876635) (lf 876635)) (node (lf 69826572574767) (lf 84665616908314) (lf 69826572574767) (lf 69826572574767)) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 7084387479601361141788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295834777) (lf 107756703318024) (lf 14295834777) (lf 14295834777)) (node (lf 1693423836756623476) (lf 393258) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1677910025) (lf 900827138327379996) (lf 1677910025) (lf 1677910025)) (node (lf 35738221977629) (lf 8412724196293774934056) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424395685918) (lf 846766893925957646) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358985967) (lf 140750105870396) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6510092317) (lf 1080971124630487086) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 107764152565768) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143297191) (lf 9932455956) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)) (node (node (lf 33538393350187) (lf 1117015865977405536) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695943) (lf 14899634270) (lf 1695943) (lf 1695943)) (node (lf 8855513644349823500462) (lf 7305793443383040573466) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391803))) (node (node (node (lf 9961593097067773902854) (lf 3408249) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023591) (lf 9150539909450900865052) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 1062957271447273480) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 14764703786) (lf 16980599003) (lf 16980599003))) (node (node (lf 837756402579759250) (lf 1008893184392585246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399665309) (lf 8265006131814288850990) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838173) (lf 108856349163534) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808577) (lf 9445795923012080205892) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894341157) (lf 900827140340645946) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 891794094777851924) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726115) (lf 8117450179329202356244) (lf 15906726115) (lf 15906726115)) (lf 3277077)) (node (node (lf 61026184060971) (lf 1144050657881211000) (lf 61026184060971) (lf 61026184060971)) (node (lf 8043744303020015894674) (lf 3221340168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 8781641055673546145818) (lf 958547) (lf 958547)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 62126769446953) (lf 6641539521041959993372) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 84665616777224) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131093) (lf 7305757420083579682852) (lf 8121131093) (lf 8121131093))) (node (node (lf 46732801122309) (lf 3539327) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711688377) (lf 8412471989217083588638) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 17180917768) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 1062957271447273520) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14832345243) (lf 1135014319756378152) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 8265105220901695832128) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 1071977664975962126) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969585) (lf 8781713149551467921500) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11745435815) (lf 963880284506996808) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 107756703342640) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 9445732846229017837588) (lf 139104396091621) (lf 139104396091621)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 33538661720085) (lf 8412471988117571960860) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150857) (lf 1071946878649925640) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 8781650068370359042084) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 1080971123154092056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078618) (lf 8855446048566051340318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 84665214124046) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 8117450201319434911804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122056462254230) (lf 1144021519279570988) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325179) (lf 9372026963314640552008) (lf 17114325179) (lf 17114325179)) (node (lf 1062975421309026468) (lf 8781343814799604269076) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 9482770506747171700960)) (node (node (lf 101166412513444) (lf 1135023667417153620) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925327) (lf 13154312260) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567834702) (lf 999883785980166170) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3375413))) (node (node (node (lf 108862792450183) (lf 3342703) (lf 108862792450183) (lf 108862792450183)) (node (lf 1515699) (lf 9297996768450533867548) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 393224) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 891820483057057834) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 1035935127148740636) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311901) (lf 6862999537914772619308) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 999889283538255886) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 8191345268403510935620) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1297089473536049180) (lf 878304193998700596) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620231151800) (lf 122057803939848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 882786895388868628) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260681)) (node (node (lf 59927477723179) (lf 1080989267981631588) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714439) (lf 1153043562411065438) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202605) (lf 8707745992987516633114) (lf 70926084202605) (lf 70926084202605)) (lf 3195197))) (node (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 9298122869240100470812) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 999907975236206600) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 14898937898) (lf 17114816699) (lf 17114816699))) (node (node (lf 981886983952621714) (lf 1116999920575774750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021021) (lf 8265105211006091182126) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490653) (lf 129749620228110) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590897) (lf 8707854103567829532742) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88255274414894044227608580) (lf 1035935129162006586) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910645915652) (lf 9932529684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1126030764565946594) (lf 8781532965983954173972) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3408153)) (node (node (lf 61026049810447) (lf 6862891440528599253016) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995510293) (lf 122052099031048) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 8781650062872800903194) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 11216124835161333678120) (lf 7822131141761518780444) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 52232641470535) (lf 990876586591076360) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 8191237164420267802660) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840616371656237060) (lf 107215269134347) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 693635708220506126) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067049149) (lf 1062958370958917680) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 878300894926897196) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341807) (lf 9150593972437638709312) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426180) (lf 15838576654) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304358904001) (lf 140752387571806) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11745419399) (lf 1080973874818842696) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 135804584968240) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 8781713109969049321492) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424553))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 101716973625493) (lf 7084333436405832597532) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255833) (lf 107756703268872) (lf 15101255833) (lf 15101255833)) (node (lf 1040503) (lf 140748495257636) (lf 1040503) (lf 1040503))) (node (node (lf 5838725143) (lf 711654507528044572) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026781) (lf 7084324435803647606824) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 990876586591076366) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8117459208518689669180) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2080612377) (lf 900827139535339566) (lf 2080612377) (lf 2080612377)) (node (lf 1581121) (lf 9372026976508780085344) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8117306064141126238228) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392)) (node (node (lf 32438747504683) (lf 1035945575126450262) (lf 32438747504683) (lf 32438747504683)) (node (lf 128657491869890) (lf 1112519962998456388) (lf 128657491869890) (lf 128657491869890)) (node (lf 132507192090855) (lf 891797393312710682) (lf 132507192090855) (lf 132507192090855)) (lf 3506485))) (node (node (node (lf 9740205152082650513412) (lf 3359091) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2023609) (lf 8265006121918684200988) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 891816085010481160) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 1062957271447273514) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 1144021518205829148) (lf 32437673631771) (lf 32437673631771)) (node (lf 95507501207548606221221916) (lf 9297996777246626889772) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194654) (lf 3221569550) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881518900173848766) (lf 9445723865418042146884) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2617548835) (lf 1008913530995081268) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 2023432) (lf 1597507) (lf 1597507)) (node (lf 7315742819) (lf 9932505108) (lf 7315742819) (lf 7315742819)) (lf 3211535)) (node (node (lf 59927477723173) (lf 1080990367493259366) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843401) (lf 15972810803) (lf 1843401) (lf 1843401)) (node (lf 1657395039200723052) (lf 8191246166121964421146) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3522881))) (node (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 9150593952646429409308) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 1153030364848504840) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 15838576682) (lf 2072701) (lf 2072701))) (node (node (lf 6241361947) (lf 878297596123529256) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 9298167915131978907694) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843421) (lf 12616957966) (lf 1843421) (lf 1843421)) (node (lf 70926889525313) (lf 129755660517446) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125906229469349) (lf 1144021520219095098) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 1153002877057654804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722662957) (lf 108861583835156) (lf 62129722662957) (lf 62129722662957)) (lf 3244315)) (node (node (lf 15973466287) (lf 8264852997332330070040) (lf 15973466287) (lf 15973466287)) (node (lf 12544308438262509764628) (lf 81366679191560) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007251) (lf 140747824168986) (lf 2007251) (lf 2007251)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p32004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e1b483bea12313e41f2508f86ca01141be508d869a3b3a75eceb70d0a3af279dc22d1e75422e4c389930dda263a40fc81f10a61fa2844c675055d421e3458588a10b36641fb8ee6a0d30a5483480da856708b419a82b2964f0f8c5935083874a1a24840c4ef093941fe3448a62a0fb08b4159507b89de2c8283cc6870d16346283bc60f20b60dac1df50758f1a054a839c77b013621ec3b45071868a0872170c34705c120fe439883e8f6b1f6c3da4ff989e63fe2430c8610bed41be8158a62a0db00ec087807f016d41ae0108186a07b3d243ea4847908e21f481e476b90fa1daa834c26906a51db6435876ca0cf1dec43d87e2902321cc40842b1845a0ac2832c0d11ffa418e0a990618ef621ec3c350378daa40da82fc50109611e3e3ed878ea0bb0efc82dc5750ae6183a81ac34502ad1ea681a82a30f521e04073505985160d4a82bc0790131415601383bea0a7033405850518c4e1af2827c671056141361df904b86d6183a824c1ed1cc9411e15182e09ccf07b473347d790fa1f5a822c29506a5410e1498354a06b0ea41d39034847f08fc05a50419eea21127fec3a9074a3ff281fc0cd015d1e36429878ca07b1ec410e47a38f4621ec3d7503b90fa206a81cc83f10e6224281bc4fb09c140d615181c4a067042c24e503180fe1afa817c34d043940b602c815aa05701a457150298c96191c27250278c96191c26d502584c618342a94f978c8e196c7cb502381620bec05a478190a61e0234cc6990d4a183a810c1f90ba5407e32d8462a03b08c4117802aa03706ac0b8484d905621342c450198e82172439d47b390561eca80bc01900d54056021841706f5404e0c98f2e89c720ac42644df89c60ed426f4f91876e0ef426e45c78b8e17041df46dd8c8e0cdc7c842af8c8e1b72124c22d05da092c12482af008205e403f802aa0230a6c0dd500f8cc218fc37285af0d8d403611580a5051e092a7e0c22d1f811d763ae887b0ea1200640083b09f830cd4157475590d61d52445cfc11115402e3af900990fa211a803c3310e3e0d6a802c0ff05570894155500384ba096409a488d911a222a800c471026203927ffc26906b53ff603c80e49ff71d7c3f2c87d0fc93fe620784ae9fef0bf40574ff58fe221ac3b047df8fbe1f8444447bb90e61eea7f9c09304751f3644687cc8cab18f432a4ff1867207e27f7c5070a3d3fb60cc85549fd7024c6b94fe9817e0f9c2134fe79f5e08ea7f2c30b0b41216e322885a9fc706dc133835a9f63088c30c8fb09fc310c426e4fdf8532036a7eec4010c1d3f6e31785970d693f66197835a9faf065c0fc4fa185263e827d8c63d04fa3ec27eac33b0b92080e0cb82029fa7182435c4fd18c8a0a6c42d4fcf8676173a7e6c26704b206ea7e5c2931f930cc41aa465d8c8a0a6c32e4f538c8a1972406c63d0c2e3d043298fc110191f0612a8f530f351d363a687c08477088c11d4fc78c8e19ac36c4805910620127e2c22b05fa0a2c319824a9f2b19247ca4f9380b23e4a7e1c64709f23df27e0c88d10d91e8642e87a09f7f166c35d4fbd812a124c06f8d2e8fbb1f74438c87310e13eee1668fb2849f08ac1274fb98b9207f27dbc22b0516092a7dac64706621b6a7d9c2870c7a088c30c81691f63194c11c8faf8f7221ba7d6c33d026904ee20780b6826f04dc134813a9f5721f43c44fa98c5e165c2998fa78c0e1ad27d2c6330d713e8e3a687de9f430cc41ad4f9f89fe12ba420c4ff0959204e409885d10813e762488ed89f3719143148f9504b6197242fc6450c5a0a4432e474f8e9e217c2fb4f999f0e1dd23bbc7b90eed3e5e12d82590db6181c2a94f958a1615527c9c38518f11ee644187b89f2319dc36e47c38e9e1f0c12a479f90e61e7a41dc88d10753e3e02c8c0a9ebb0f9c7ae8f4090b7189c32e477990ba216a3a5c74b0ef13cf61168f3c9f1b08b432386770c1d3e2e1158248849b08ac1264f899d2e1a14748431f863e06fc33282a9844a0aa279ec6771e79310662081ed18a13e1e446880c83ff19ac36d41fd83fa099c0ff4f8581361fa43b7c8530edd1afe23e80f08d771afc2fd86ba9f0708b433882b49f0308b4157453d8c621af229bc649033a14442a9435d8a6e17f429e435986ba09641ac4b3f96462cfc3828b429eff18d42994f7d8e420cc436e4f7b853206ea7bcc43107211f9e424886b0fcd3dde13383548853190c2144557807e0df21c9c367072506f60cc8556837306e412d81bc838701940e14f7590f61e8a7b9c28b06ad3dc6429881e8f570d8428e803906e51d263a487aa9edf1fac3cbc82b0f2d3db62f2856d0b411e9643e87a49ed707d403847919e961e427b4c0711e8b3d143d24f6789060efa7b2c03903560e64025805e9ec715a40f781c280e301840384f61852a0d6a7afc4251ebb17dc4078f5b910621823f7c87b0fdd3d662ec85869eaf158c2c34f5584aa1edc7a9c88d0f853d4606881549e9f01440384f3f867a19ac79f4f4d80ca01c41d381c29e9721ec3ae4f4990f61dea7a3c77d1e8b21f43af479390d61e4a7a1c4910c3a1a3a417c831105d3d061f384249e7f191c26987130db93cf619b82b69e770cdc33b82b28b97191c2e58f398342156279bc4330186119279ac5070a413cce13b822302de0b3411c4f3184ee0aec1a74f2f8a0e1512327c63d0c9d) (ReplayFast.packedGroup 6 0x4636003805ca31701e48ab51898cee0cdc36d5187809200dc857d129215e43e28c2c33501e943e601b90f8a307218c346518183ee01d28bfc0550aa60e3a8bec12f09d645028bdc487090a45e23b9c773100145e6292852b0c1d45de87391350ece208a8bac5b910aa1d9289cc049227145ce017804922521d4c3a8877d1e9644e28b8c3c722df049c800516d873e42528b5c51d1eb145a627984aca1db3d248ab4f598aba3d62826c47709e612bc258840d08021a6c88d904c87d343b41f4516787921f1a8b2c28f0495458e3b98822a2c30dbc4c4515f88420ea2873c4eb21cd4576089915b80fe03d28acc3bf01ea19e4158487f90fe1a328abc12922ab11c407247ff8a0212b211fc0d9047d11d62b481c288e711cc23a83fd10121ffa8a9d11b077d45461f3842507fa20144074413882642528a7c46f024e03948308154a29b11bc09390d901c9452e0108188a2931f0c3cd81b2a28f416c7b3514581b2035c13951439e8a01ca890c3672241450689a913f82aa44f63c68762a27701541395135879644d289cc1271ffa01ba89bc079013544d6097806ea26710ac1f751318ada3d9a897c4b301ea44b619a87e0a257012402e512981a20172893c38b1fea01ba892c4e909313d360f681611e99448e0f2803d00d544862b690aca23f0f2c0988072a23b02bc31c80b0a23715c42b7860ea23302bc05886391f15445e31b824ea22b060c0c3852d0495444e1c581eb0a7e173a85ac56902c242d2888d09f0c1e15c41df510f8ad21fda886c7f7104d442e1b283bea21342e43ae805aa1ff0f2c87f51078a5e423a853d0a7049502e61c58ff51e9d02ce05c801901654416242860ea207167c849c6ad0d36427c849860ea2030ccc3f050ff826201ba1f4c36506fa42541df85250a560fa4240860ea1fb0fdc04d50fb8d4e167a87cc3f706e143de33f859ea1eb142c2a947fb8a4220dc3fd50f383da3d3a878c70f0d7142e61e690b8a1df1e041d850ed8ae215bc875c4030822183a874c46f01d1439e234849aa1cb18c435c50d1a1a24372871c00900d9438601d80b6a17b00dc85e50df8daa136a86ec07902060392062c0c5019200aa86dcf4b00dd43663c0876300dd01d603a8f450385435e34290d58bba1632869c6350a7543468339064a19f05840e14f6787b23d9a866c6350a69432e34285dd0b114326218838ea18f07b4862875f00e143163d280610ac607b43fb80130385430e8578372a18307b47b48f78a17742ec0e150bf9032126a85ec5870fce419285dc7ad100142e60248f6aa16f218441e50b583ee070a859c469100142c623780e6912f1f4c44b50838a5214c4307506587ee0dda3a2c7451121413e03c80e8a04b14fc36085b6a02701fc0785001809201ba7f4c04900e13de62b18f6383da07127a0c677066e0ac279bc1f51e9d3cc6098886b1e5f001c037489b8aba07d42dd4883801201d2440c0fb20c921f63258f3690f7042c84148738c863fa2435c063200121a6320901290cf0f547bc41c180ca07020e3c065038d21963208f2e8a8f19042a345458c8215121b8c36106e1072603281c8838b01940e2485d80ca3d8a1bac36106e90dde1b0837686e70d841b944238c86108a212c643084920c63218f408ca318f432846538c7a194a213c643084d1b2631f86c88d9718fc36546c58c7e1b12366c63f0d991b1e31f86c6871b0d8c1c640eb80c603aa071c06301c503a603180e881cf018c073438b86c60e2a072c06301c901ce03080728473088c11c423d844608f2036c06100d901d6030807480df0184037438986c60e223fec3171e611f86116904e8fa71f843e947db90e61ff23a2c8730e891f663ed87d88f5b1f6c3d647998fb61e623c2c7db0f091dce3ed87728ecf1f6c3b347f790fa1fda00ac87d002920564188814901320c4404483790ba20da3fac85d0fe92186441886090c7220c4404835910620d23e7c8830f9d20ae415889a8e8f21ac3a347f190d61fc23e3c87b0f8d1d0e43d874290a321ec428482590f620922fbc8690bed1ffe43385f68ffb218c2fb47fb90ca17da1d8c7fd07611fe63fd83b08fef1fe41d847c98ffe0ec23e3c7f7076109563e482548e8b1f1c12a40158e8a00523a3c74700291d0e3a180149e9f0f1c0308f4ea01f0c9c8074fed8c923fb20ffc64703fd3f2e38f8fca9efb191c7be41bd8c9206f21cac36707290e3e1b3838e8db3191c36c42b7845a0ada15ac22d05691b6e32386da87df0da41f746df8c8e1b7a043c231010d092e115824a8aab19242aa4f398c923ce22acc6490ab1154632485509e67188c79945538c92154a1c8c3670721144e1b5851286f30d941bc437f86ca0dfa1bec36506f910ce32584328c0b1814812501586ca4052429c7231fa1155e1b285569053214c41450af8fca1d4a856c3d7077d427e23d909e9fc30f547f050ab876a12ba42ac82b10a942a636185baa14f01040c34f5b8fce161a3adc7db0eb51f1631786b686f70d94205804506f51ea6345849c875309542fb8f5b0f8906361d483a50f5106160c6801b0309429631786bca1470a2c14a80aea1430fa4244509f88f2183a3bdc77b10f642763c38156a1371d243c147cb84aa1f843e550518e7a414439f477d90fa1df284cc29306a5425e44888710c9d3eae0ad881b9f56206a84ac36506f5)) (q (ReplayFast.packedGroup 6 0x1d9c41652a188de0a8c950909b24414b4617f8358a59f01cc8ed821ca59b43cc72f52cb82424aca964c11700d54b1e0b0885ca58b1ac430752c388ee0f4495f52c180f602ec07252bf89ea138295ed0b903ea4ae2440c101024e0d140688880a4db0f2c93652bb83da4a7495cd1db04354ace01e92b2a56f183c82d836b241522064408153227a400295ac3bb0ba54ace0f0806a9ea304247a852218ad24882958c26d03694abe1ea90c8a5574aac03852ad886249f2026c04d025601ba86dc62d2019017686d805ca0d7005c83552ab8eca21542dd4021804214dc1c952a989da04bc3618ab890af16e43d68856a54f142c2a852a5905a1d9c03743ad88de049c07343ab875600441d692a105461e0c951c749038d4a86151810501d101b609381570f121e1c3be8f4b00e601b41d2800701c94a7e0859034a53b07b4038529b8a5a149c307529984fa08f2190c22506421f2a94bc1930a0e151a94ac3010d754a4e0978adaa0ab121c1569054a523009c07a528f878e1372889c55d0ace1fea3e4c0511e961fbc88980708763018c2b181d705460ec43e487810e9203a4007922aa51b11bc07f80e48f53042c27584690f5142de2838561216e21928d1c469104a3d2c2759135025e011c8d144dd8fde3d2c028923700de107426e528b89fe0f921c5c04b07154a267aa921690cf182c2fe850b06fa106a2f7c4fd0bd20f921ffc36710cd0fee1ff85ef07f54a1e05f8830a50b1984362513b80a644ea8fcc11723f14a0e7ef928184da06ea93fc3cf07a210ca93ec47707aa136a93dca5114be0aec526437f807e0dfa584c3a1161149be43e845aa15b012c1cc805c87130f141c44b098862116a530c3e707f928269378a090122023c5844a09941227e2505c367215927d6068823713e9282650480951415297628383a894b7296c52e836f14c149e60c481e8a0ab415407a514b802e452a93bcfaf047949d60688152a4e71074938c3c7246d49be4fc8a4b01262972936c131200149ae35986b10a6549a608f80b2a4cf185c3285265894a18c435a526389a60cf436f4ae399b2341c28e8d1e95bb04840354adb8092436c02f413b845608c409d4ad795ae2b8c56d82bb15bd2b5e56b8add058e2b6256bc2c105a22b5a8dac065236945462609150a4bb02ac92e50e1845608c487052618d5612d2798cf491e960f2c798525f8bc6483a92ec6390499496e024806ca4b30ef42f1859ea32718648c952578c3e0b6c11d86930e9a222292ac87110b1494e1de83b524a3192432385cca49f01440248c50a49b012402f524b8772099402b901ca493447c7a3cf4710d5491e1e985e707c949161d08e2889bb049426e4f2f9e5e0392921c46f0939490671d923f9c12469603291a4a47b01441c550e383a207b410e87b10f5e1e947a590e3233d45ce07d9172a4773dc425052398d86133291bc051071148d61d19233807e425286ec46f21b948c640f849ea45f1e14411522d86e2207c24d522b8ac6071a89cc0d101f601e404d87691e963d2489c46bf802e007c23e811701ea1afc03584b1066a0bd43f04777847a1ddc06a5229832606c2913c85f0305489630a864e9efb13447be466f832e06da079c48301e5066e015901d033609ca336c66d0cde0efa911c3270d8d48860f781c4a43f19ac38986b4a43b1864329521b8cd20aaa90cc2fb06ad485e30e828105a23fca90ac711067617240ff52138b861b7a908c30920190ace07682b2a41f15b42d1520d8cd60aba8e4c061026211c48e4806ea41711dc1ec83bea3c314048f05209a16e1512903c55b0cfe168a902c4af096a119c33f92038f8e21142c45201876e3e467c884db067a1b6a8ffc755235d47f685b8868a35b012c23491aca30b1e843de5013a30a404a8fbc1af23ee14828fdc3bd0b4147e623e84aea3ef20d43ce51f5877a12ba8f9c03b023a01aa894c02f225147c6200840d223547be24191ed821e404a8f5c47d01e9437e1ec90dea1b7436c3a851e99ee212628f3c60b0aed47960b08014a3c7049c03747998f32213a8f0c6a70959477e0b08174a3bb11bc3fb51db9e961eba8ecc3cb025e01ca8ebc1ed1e963dd47b58009233d41761b3905ca3ab120c09e51d383a201247bc81ed23a31d243b2806ca39f07441e390c0a39b212442787550f261ed40ba82210012052c02d51cb8ada17428e4c76710013fee01983c7073240047fd8372a34f18dc8d351c78012017a8e2d0ef01d1430e1cc80332185470e1588679077d41f6338907ca3831d447b251bf8a2a155a7b7cf6f02e9443e1e2910ea37b1d6c02f50c39eca147486151bb800e016a8dcc77d0f4a466407251b7890211fc8bc51b58ac607442c384e30f910dde01c851d06ed46ce2b187c6a36301441e3806ea35f00cc1b891af00b946b6236846b00660e641c4805d017a46b28d7c3f120a521fe80487888e9f1d3c43f51ad86e20dcc1c4838b07ea141c7af51ab90be117a7fcc477023a3fe28d4c26d0279469e0c08f8aa34b158c3fb51a3899610741c8505d87ae41728d0c1f500e5467e2b181d1038546760f6919b8ac6070a896c0f5225a03c28ccc00f03853dae1e68f6aa32f0fdc87c881f21cd465634284ef0941464e13e8650a323143c1ca518d8fd21fb43b7875b231a026a857c03700960e64857518f896212bc318866d0c1d) (ReplayFast.packedGroup 6 0x192c32384dea36701948d951138aca444a9f9d315049618cc25a53f1865a0d529f7c64508c5415e07e80d1046e415a9f6c37327d71f9c2c551678aba459a8e3c12901fa471c8ab53e989d61ea40858faaa7cf21743d193cca38f054c03b9052a0c704a4831918a9edf041c04d47ab80661eac28e81db03561fb47b7875b238d3d7e1fa83f31ebd4f9640a8424a31b00cc06890f907ee04248c653e38e6a0d6295bc3310dbd44ce2029132a1ab1a1c86a470d8bba13bc386523b8d2e1a8c95b47e9a1f20fdc084923b0fd14f8633c82b4a7bf04a423884cca7bb12b421c8736a2670204899523f88d248fa386c34d0d0a1c32190c321102d4f6e0b18512a7b3158c0e88588a7af0d149e653d583de4e629e9c1cb23e5293e15180fd149d4f462ae8588a79f43e464153cd83de073c10e515b821e456a9e5c62110673cd4432883b10653d6e2ae85d91eb5139627287eaa7930c140c453c79eea467a9e2c32f05fe0d4a9e1c2d11f5d3d6e01c851d03b63d6a9e0c22b045e06229dfc22b045e180430685330311044608880f4a0e3077483853bd82524eca9ddc10720694ee62b181d5219d4e6e237939aa733073c9cc538d8ad24e329dbc4d90e754ed60128182a76703f481a53b186760cb439d53af8baa0882272c1db09c6158c2728f56a1fb03fc01980d100f243f29d6c1dd210d3d5e0e88f5689cb1d243cb91df041a433a21fc4e5087e138296fc15b10361282901c82109c6435a864c55d0bb2480a3ecc7d9109d1dfe068918b0f061dfc3cb8755219144be836810f08fa47cc96f912ea757103c965912ea75320bc278504183b6158c82053a7869a13b40ab5331a66220643d450bf88d213ac08483f7217d4e962798477024212ba820d04127214e8e23e84b2a0834104867507381a2462c07d807920e54e86271858aa1df018c23890ef23154e7e110939da0121ec29cdc0fd07614e661a280fd0546087407487ae95db0d141518aeca72b04249ca539780fe043c058539587ee439a9c9c50127094dd60319374a72314740ed8586a71f463c1df538d83de16e29c5c32f06a54e260879320a70f042c27587a9103640d29c2c4b1096a103484f515d88fa45729c1c4ef27030d240ab537f845608bc0c5537d88de11a46105067a1f2419c86e537b9c5a0fdc6a053798c920e5223ac16108e94dde2cf83bd09594dd623887c6a6e711c409480e6a6e308c411680f4a6df14141f2536d89f21382882c48722094dae1de85a4a6d300740148182a6cf17ec3038538a6cb192c0658272a6c71aa490650a9879242a29b0c62f0a713dbe01c8f6e8eef09ec3bb51c9879647228a6c0ff2299434601b90d0a29f03fc8a750c183a24302862c1d121893d360e68f4ca62f189498b53118c364c428a1c1f722854a860e792a0a5270f2c94951cf80a2473a887c065221d226e2ec889aa03700c480d5237878e48da7d7c27d1f5d4c2e30d930aa57f11dc95f43ad81fe0eb297fc6f725fd0eae00983aaa6bf18543294b0989f22c2289cc02f2271492e131924aa4330a2c90c535d853619ba9adc33902793de60e88f78a0cb00dc83252f984fa4be2979c31d25e548f61e3923ca5d30c8c97452998c324a622f7c3d10bdd487613e921ca4370c8c90d513388fe44ca7adcf5b06e54b6e17d92daa5ef0bf497b525d851e4972908c63324214d66314865ca6af0edc2d150a7a14e06129aac0c10279133e36184cea6a70cb410053518bb216e2265c46909954d3e2749238a69b18dc299534b845208948744fcf9f9e17329a4c5e90b454d1e1fb8376a68b00fc0355031822640c280dc2270446406a8b5c1db22d545a623b9168a32f04248cb534387a24a2a7fec0fb1ff94d061ea83be8f4f1e4c3d340a1814200aa99fc04922694cf6234849ca6770efc825c369209544be08e807f08fa44bc8f6518b81f6462a99cc0d1226f03ec89b5337906e148a99ac3a30aad4cce3e48750a193016c0048174a04b0f5421890c9204a137a21ac435071d4cc61b1846907861f1a997c4d3055d104e29f838a8087010c1d1841287d30fa484a532d8796468a7b7cf6f06e54cae0d581cd009200c47a6805ea46f0e6491b5329807e102c84a52a5825e0f2c275846925494c9e1d19014a64b0f2c0375323807601aa7a6c7511e961d4c3d28f4ca37b46f43f6516788d2459a8a0c12f2281440617a9100912f0c8c33482a9112e1b1a7d7d2f91f5e464a8e2c063054615a48e2532180fe03ba98fc6650d1d4c7630d86650afa1a3298dc62304754c1e30d9306a63313049435317812a124c53053158c7202ac8b25313832a16b4432531185aa160c346530f8c2a4c361438650a6170b64984c16f04714c1e2c1866505921a32982c2870ca94c0e207824aa5cb0c8c972530188a202ba97fc6130ca14bf60c881aea5f7187c11d52f98c3208e297bc28b25eb18cc7c552f38dd24bc633086c8a5df0ccc2e841c581fe01b2074cf751e9207140e083af001e03a2976c6510d1e218c4375143879a450c85a52ab879a4aaa975c6ab09614ba633486c8a5cf0a3431b817f04994b9633484c30d914b8e148824aa5c30a443168f8a8f930f1c3e452df860e12ca96ec16102e14b6e31c80ad1f6d1e7e3cf81aea5b31d5402d52d78d66168a7e4c2970e363f2296ac117026d4b363f9876725994a9695284caa5a7))) (q (q (ReplayFast.packedGroup 6 0x336402492be89bb120c1b39340805b3d140e4400197164134716800300020e9c0168da9229a33620e1c11b1c3100b65c5802d038601ac08784dc838741347168b8b0006000400283a7039601a47048e1319b245340f6929d1b521d7c24187a510ba07040e18e3d053e156c9488f66a0ff079c56e4b8fa93a30d25c5c3a719b230d48268e2d09ba00ec5c5806b0236043c70c8da928e245ba5c5d04d1c5a4dec26e9121186a33640248e1307a215e41d38b8b171e01a40f38e091c3207b494e83450ebe1d943b087e50f661d543f88219043a06a42ea804309f2388483f943506c20e5c714837306e246b41c58621221e20ca9bdc10b2936497e0f38e1889bb41347168d4102121372826ce13186a33641e88b91171a11dc27a925f1a824dec6d481172099497e8f9811d28ad44867098c3519b2072c8908e2d23e613d46a0925f26f636a292fc6b324bd4dee89c888107e24e9470c51218396384c61a949b293a137408d925e89bb30d466c804907a20e9c6a091211c424dec1cb839d07be45cc8948e291b521d4424184dca6f7336461a91211c42350406880491c260f445c88b8d0aae17bc8db8e3f22160fb42b687871c7a3d2c7b551219a82122c1e88b91171a4dec8c69139072e0e646d48e290906514c957836722420efc12d92a6a93b01ac9a28017007638846a0918d072e0e641ff8e28a93703e4084806b00763502a4cc7b3043943d600b805521ea0df2a4bd0c71c1151c63af8e090efa51c2a4ac55d0bb24eb2a49c5d9259d48ee2ec907089ef13dc23b90df0daa10ac91d93dca57f4a74704525f9c32073c704524583ce1aa492f43a799b20f3471e92451c264afc71683cb1c66524471f83c71c520d9c1d384ef069a38240f690cb1c7615b47b381c51b51524627e9246a19707440f690cb273a40ba95fd24519b20f1c7148367079a38f41e58e33078213d4a07947524160f9471f8e3b0b8238242ea92bf1c260494a47c34d21c5491666c83c7248915ee284857b0cc61feaa46d10f1c11522e444868ca0ff38641f285ef0b3638fc1ac907ea8af515c2585489822a4aca074c2a301d21f5416f4511833a14442aa5487824e46c2a42c7311ea54f0e37d93c2836308e48c281b0847b09ec049823ca3fb190428391fca9070f842d14b2ba9062cac58f86f316852cae37887091655520e38287030dd62c8aa40c0410482062aa3fc669055150160248127229a000c02e503787b240da1f6c4ef2809031e1f680c7010d4bae28092eaa64b0124992547d8efa0392a3cc1ab28f151ee20780b2a8ef098c12b81bb28ed51e60248f4d249951de117822b007a07940c154758ada482a3d1c7a30435476e8ed8218a08307b4820547380d228529ffc11523a94ee67a293b893f327e40a3813f14bd27e6506814313f128fe0348a3ea6e3476c8384231845a08c49ff51d584c20994116823101de47549b8547185460eb2a37c26304c2095c13285d6a8c7045ca3150e1823a4382a36c11928c551ae30f931ea8d3079c035546780f24532a32c483022a4dc2a31c47d26e15186058828f016d1d160858744a3cf18248f353f38136003c8cd52a78a1e154a216c6370c1d021621680848a6f06f49538537030d1fa61f8923287df1a143f44085810a0fba9bbc28f27e53e461db84f308563e428f8c5010d4e4ddc8f8859ea8b704a48c5847128b51f66083823703be1a1c3ec411180fe0442a17c46f01fe42022c2c6850b091f66a1787d90b1906be14381ae8e8b1a2c250424f8c66093a1a1c3430e89215e3c2882c88eb15a442b8474a8bf247c0b6892c813300d40838237013151760ea91dea863075ca1840e3a136038a9b0c36b0776168c9b085a0a8b71df441384cca8b30ebc266511981824462a2bc69b0d5a165499d4fd38bfe3f4aa06c0c102711ace359940ca58b1aaca06469f8d3e4b12540ca5f15021ba454145778bfa15da073c0e301ce003c1d781c6a8ab012489454538742120ca2283ff026644eaa28d1d501e9513e18280b487df10041f7544d879a0172a25c4771fc149862079260a89311f47cfc40f1f3d511e0cd819f04e510be21783eea86b0f3ca1a541b87a213d4a0d544589f23f82a21c3cb00b95106093928ca87f050c0a6805ca4730f342388131247150f619885d0a80308c4a00543b845608bc0c15439824a46c2a1bc3cf286d1fa627787e8a86f0e84945543587420f929fcc22b27f150ce44686c8a8630a8c915800f01c550be343834905c550b624184fb1fc150ae06080daa853311c1cc8e64a84f0e841c954198d0e5062a12cc9707323c0aa11cc6307323b02a10c3cb0f8d507e3429418a83b217c0c445d796be2d7413945858aba175c2c2405d80920172012c025003602daa0dc477251d50662eb93d0a82f1914323873ea82b44ec1ff5413853e03baa08c4ad1fbb10347ee540f8a06491a840c685210116de31f86410b6d503623e811909614e8e08993a2a67b13ac99e540b854603a2a04c1972021047e08f84b4a4c3047c930447388de11caa03c31707510bae19582eb0fc108fe020823ea80b0d340ad540389da0d340ac5401845602d2817c5dd205d4ffe23e80f6a7fb18bc29d53fb91161b1a9fcc28b04e5434623790d0a6eb12d41f8837687930f249ba53f7882a091c05a522fa7ee48bc86e53f788de0fdc081849aa7eb) (ReplayFast.packedGroup 6 0x3be0778134a8a3029406d40efa8a203baa53c497092a26b2a52c32b29470a3c1a94a7989223c4a53ac5a30a6528ae19582b0944328845158a7509922a0a515c4c3098229e2510ca23144212fc51554a1817e0a1c40648338b5a20caa4fc443072610ca050c0a901412e360cb8b8ca5630a649588fdea93b19a43e6888d231e07bc91147e9872e1fa2a4dd28f0ea1525e2e481faa91b04248bb52a580924a92a42c767267d510e0979442a8ff17a476550df878e49c4887841d077a437a05cc051078e02e2a3cc12f1c511e060bd8780a8e32234365546b8b5e1bac193865111161b2aa2bc6730db14a8e2b192a2a8a717a4a1a527d8bca0f927f0c6a709693eb6279847708620ffc7f0927d00a63eb28c1c619232605de8c1886e82e700c402d400582ee00140b953f780024f2675281ab190546062b491808753150c1d4537b9d724d8672e82a31ba94d6e70a8da705463812305c60b0c0e12229a0c5fb0c0e14ea99dc4d302714c9e1b39326a65304bc0938df2a4ab49543285327879e0efa449c5ab11254c8e2d788938d8e17843bc8892a5233b3c6ff82a31d0547b60b6800098fb0e1463e51b782364a420dac26704b206d23c8c0310f211e66a2e87991ead454e1b291b722a5470e24191ed22b604cca4491c2a63b0a8c51753038d361644356933aa5ff17442e681a10aa947fe3f291fea58f120c7f050b583aa42d295fc43308c54ae62069168a523079c9914859907e216292ad2550bc11f7e37f82c1069e1f7c98e528d82da4f0a3c0c28d25e91a460cb87808bdb1a442f68692a4bf0a44981524184560a34139523f865e04f2581c2d905922c0a7b7c0d11edd477e1da83b70cf92a2e524820d1515476e30c8fe723252c1615e82d5059a2c128ebcc63238f06ac00051bf8a3a000227bc6ef09ed46b6163946aa3470d949b0404180824fda839c02f20e5226e1e6889aa3430734963519b852e5212809c07f202508f6312823ca31f0c8ca3f4085890a02128bec28725fd45be060935aa16f146c85b50bb80ca42ea897c3bd231d431e0e890c6a24319cc1df437b87460dea80ac505248d1e4687987912029443e02886d507b202e62e885cd03d614fc05c4ff59fea48f2885c3cb00c23d2c3e3800b226941d60938a22a0bf00c40d5805ea02b51e40d581cd072e46fc8ef4fa783ca168271fc5cd1f9e422271ec5e926dd38ce2f38505286938b61cc87c88a5314a48754e29879a4682710d0750ec538661d193289c2713fc23e840b095a0e8c1bc862f06f64a2c8858597082536a67738e950bba3baa6a0cff524e133669e48186986b172419d86da972318bc7d3853a971b0ce4100478186724d9227bc6e30dda2c82246c29327e1101e1b78ed8874f4ae403841c383da476c94e4001800238cc0e18cd9079e38a40289135074e38b4234875f06c60f4ca468e3c874f070c1d38d41224238841ed9014874f000471981c319b20f3c7148051226a30d43b0875522520e5c1cc848c8387000471983a717222e3427b8e21007e070c6a087811b5230d40688e191c5245b41ce855719b204bc80080490ec61e3470994031c7e38ec716811708fa101c281910b0a1a463a71dc10922f938660e18d41186a034427b8e21000238cc02583a3265238b4084917d19b11e0661a80011c66070c6a084f71c4200bc839841787461fa20e1c4f71c42070c9938e2c8387070c3b180011c66105c6d4812920bd070e20b81c31b51105e27b8e21000238cc1d3810f268a30d466c8e13025e400402487630f1a105c3c08e2c882f105c8974781800238cc09781cb074e11a4275929f1c32079ca4b8e3a89ef000471983a706c2443c6a0803b224238b427587811b52043c0358c3519b2384c09790010ebe1d8c27b878d1c764a7c92f4781a24238b40008e33074e04a40e1876319b2400461a41c381fe0004719812909d611a401d87810f1a3dc4946937302aa055c24d933d00ee033416083f1038602c2890c03b06c2000471983a7023a384c61a8cd9025e40043af87630efa1e3427f840f225e12bc6d484672242386483f9240a2430d148e3510f800238cc890910f1b51448661a9121072e000471983a717222e341cc8e290a1e38b49ca881923463362287c367022e11f427f8085077e1afc8c7850f0725448601b80011c660e9c61a80d119b204bc02e510fa31604a43c0876320bf30d41d3900119b1413602a92a69c1311f408984ae971f1a9c82f485d8866117a27bc0011c660e9c91f40018002384a246d3291c41104e28685348003336470484131c5a11dc0008e3b03da13dc71e85d923ae21143d793d90cfe13d42589071091913de70481ed000238ec0e884131c5a0e9c5c88b8d186a012494e87650f6640bc71f85e709ed12360908e188827000471d83a707a230d466c80610092217481d848d1b5245bc07f914d08de1d8400890810fe21fdc71f855b0aba13f471e92470bce1b541cb83a10b9a104c714485d8ebe2172246d009091a38225c5c1f5043912360008e3b091a38643458c3519b201241e883a7253a158c86593d903d21d8471f85d5171e1d5427e83e5021e0e5c8948d40891b120c61a8cd90092000471d83a7022a382494e81ed03a2431c860875f0ec60a7c3b587a50f1a03cc07a919b024a01dc03f80051a8203440848f51091a026a42ec3a7186a)) (q (ReplayFast.packedGroup 6 0x4b960ed8e8ca193076c0d590c8a5c70f441df526d9e8e49b295ad26d026211c403c922ba8fa1d7a23fc3d108fe0efa910cf31103147a61ee85a2a20f0e8c88351df8c3615ea294c3a30aae14a4919454f80aa153c1c9447583de11d23d1c7a32341454e024924d0eba3daa274c46921ae1a1427491e9109543262ec92bca10f158c0eb9086a1830184a1050a7892a424616d80950be541f6387920ca0eb184c97650518e5a12948725025852e3d4a7ccc33121113e2e30f82d104712f8e148862d214e4b825f0c48109b52e561848fa495fb4ac455cc1651f5d22562648329250e4bc440a8894952318b49714a8f81da04da546c0ed1f810936316829104992a2e05282fb0c5a459211ec621047a148c41b87bc951302f41f38093084e3e6406a4a8785ee41f22f9c61d04761efc3a6880911120ff42f9868e950b515c7e385a294ff073c910438b87320e2a400c0650ad20f144004a7d8aba0f344004a7b87a2424253bc1252049296636a90508fd3113422387408c1b1b0ca2d43a7a2e61fa489c422f84c6095c0dd93be808b2e8c1d38045039a2e52022c00128ee0e9c0e5826304ae06ec3068601045e08ac0c18185008a14ca524ca590001175e36184ed157114d63718992874f2e8c53985350baa098c130825704ca29dc2f48be116c6175c5ee81f5079a42e402483a70ebe1d9452890090f660874524803d0a2a2e54a1d858d218207841608baa94ef2d8c5ae80490a6a17545f085eb14e251dc5284a7384c6095c0dd4a7183ea0f341d34a6f8dc61b9c57e4a6d8b361b8c4c84a6b82ca07a2534c4950d1d14d62f2853517b929967ab900b2539211e1ce85568a6b179c5f18ba304ae098c0dd85d504c208bc11583e116c60d6c1a68535007a29240c18b950a2a07840f68847175514d6306860114a214d40008ac90aae296628e8bb494ab430c0004a538f4a433a528d1c728dd292601e93c0908f1a1c1a388470b19291e0f693b921e50c9626c833d01960abc304843281c30c9405d87c2802b0054070922a948314ac8a94a3d8df2195251dc36506d614e251cc36906ca12c420d458fa3be136a209c58f082528ce33e904a8223120c0884a2986ca168c29d4a21865a0d6a50fc2870ca528762d9889691170cc4157487186621c6c1ad482f9e961da2402c0ff20e917d62b190ca81d303fc0848d2a815303a4a6180a905f20bec03543f990ea21bc41b88050a4617d41fc47a1877200aa043c47d08f2021a147c3bb0b4903a614780e904ce0d4a3cfc4c306524bc2278c2cb263d101e46a802a86ff233c01541af87664ad20bcc2a31c9503a6a2880e9262a0d640d781790e4e52d20d7c72b27c612d20bcc0e9297653141ac86e1298647cc0bc931529460c549fc94a50a0212d45288a830f0219a43d0417981d2122ca6294a3065e0c54a5d93f9294a4c5414784e726ee12d425791f325ea11e48d3878106b2059437087270e560dfc0bc8a2f146606bc51c417982f213c43cf8a55151e19a4203479f850e499a278d3a910ed05e65208a7314de29b453582870c2a51aa074d4c529460cbc18a94bb27f2529498a828f01d218cc90892f502ca448c35d86bd0dc21cb4393872b0cbe53343d0817909e2287c5208a7314de29b451992e503220a1c106879f11211e865418a4314d229fc53e8a350c2e16bc9fd930c89e303a43199211051e4bd489186bd0cbe182435d872b0e4e1cb4a5186e102ca5314197831529764fe4a528179299a0dfc0d78407951e291c5448a39041a4c8a0d7c617035d0dfe25b8a21286a10ca0d7c64f10da21d444687a125d2292451e8a8b032206ba0bcca1914b2295426186c9112221c4912930514a605fc51740e986b20a3c0dd94a3298602a453d9321298a0cbc18a93f9294a0cfc9f4850501d21b84990806b051e137c2228431096e4c541e8805709c20ee4a5c81791f16000430894d106fe2a3452b8a2915222a14912888b25c90dfe1bf92f114e628f424893c886ff224444a8871105e193c278849114dd03a614780a9262a4c841bf823329a6101c22294ad144239dc75581cf01d1101e0668407088652b45108f0b1e361a2c5468a29147629dca508a70880f53241b087370bce01ac0e58a65143a2a1c2038ec91be63c2c78d8d1b1e3a018c237868b079a4322543ca7314ce0dbc54340e99d9237cc73b8d1b03da03a2a69d12325c217a439b53e9851e469c0355321814a048a53dd451264128767468eaf1d4a4fa475544078986287c50e8a25145212442034a6594d229ec532836f2991534653f8a511506193ca67c88b25d1533614781baa6435294a51832f051e4c8406d54cb8a0a1cdaa64ceb91dc23b649f48ee6a98b53142828358a98f531c0858ecaa98f3b2c07e8dec86ff0dfc8d39344a98b03e498a94c7096a5312a63c0f929860d6498a828f25ea1caca6391f3296e05e4050943700ad5316a5294a3065e5312a63d4a529460cbc07c94c5a9864c84a5854c3851e036aa60c009217552fe0f69398a97b041c6c354bb851e0cb41a954b9851e028406d5451851e5142a5bc3b9095d4a1e2649286a96b1ccc25a54b38c8a191c39b4ebda9663af476554b38d121a1c76d54b1a962373407f8ec4820b375476c81051d7152c608580fd1bd552be19780eea95b137c5108ec8a9570d94a54c5970a654fe6323833127f1) (q (ReplayFast.packedGroup 6 0x1b5c2a94833879611a486347db8b361c8c35d42518a0e20fc3ed825110c9203e33586270e1e1ada404c6130cc229a2401c4ab21c91efe12c825b2972080425b85a725091af604985c0863f1bf418f46938cd60c0c82845fd8526401a2f9c16b0b06186c987887510de20dc43185210be24c42284c289011e476a278c6710d79109e4a986fb12a107fe38881fe831f0ba415940e181c2063c81243fd8c3e05a411c91852275063e3998b31031e283c0a68a6707fa0bec587827b09e10ff63998b31031e283c0a38ab3065e0a5c1a94357832a20ca190c2fb1f6d063e22b8b31031e2c3c54580a914ce03040a18ab2831f115c5988509031e2b3413c83210e4e13c459c861f0dc209e42228451165e2cb41f3849107fa17cc8488803058e299c7c38b1326322a32190c321031e2b3413c850908ae2cc414b845106ae111459682b9165e189411d87bf10124c5c5308a6709220c0c59c4321831e2b3413c845716620cb4197832b15ea2acc589819108a21114a698b2d165e4c643218320831f063c0709024831f142414b818f1f9a0d4a0c7c7271672109c30f86e101c217f459b8457166211142288b2f165a0f9c24883fd1012221c34991ad0b02063c589450988a2038428487d38e4e4092284c089052e2ce4284827925062b322fec7310cb91426596809514ce0224284823702ca4ac456685fd02d20bfc57245fd8fa63a32284c0e123362cdc22b8b310dfa2cb42488625084e08e43a68889235a2c4c19582e92089109e15c82c716260cac822431f892217b211ac6ff042e0d3a076c0ed056d063e1738ae481c318b4587862b165a189c59c86570cb208d40c78b1501c20ae41638b1306560d5a0c7c62d161e08d4507827b0c562cb404982230c522ccc3138b39028a0b4490b87b70f7e1d347c38809031e10f459884910e0217ca11ac4571662109c559823502922c5211ac62b165a18b458784271566189c59c865708ae2cc42488445165e1844a699151012a299c98c880f0f9e1ee426084df0c522ccca458af5046a4c2c9688ae4846b08d476492d1063d109e32b8659084e3f6458a44278c562cb421380c10c4e2ce43168b0f0c522ccc13b82d11f164c6c0b680891fbe2b32213c0c1088a2cbc3138b3908ae2cc424886590c221efc4048a610112036a18fc2e9063e2b92070d48b15ea18b45878b390c3a0a5c507809304f608ec3db80e11fb22aca0c7ca0f0c3a0fc44d289a7165e117432183e7017a20c42138a6109ce14241e18469221a1332070cf870c5a2c3c13d82230bfa536c0a38b35166210f4597864310e603841c0818f0aa9534e05d80bf141e1114597548b865a0a5c1ad535d812a36227dfc4a90e523efa852c59d21492a365468ab2950f18e4232433581da0cd45434781860e1e0292bc2f315190c7e18f8b128fa70d6414b873106a62cdc196820d15e913c637082b90e661cc43938b31166e2ce430f84f115ca16043e9925715ea299c1748b130cca1a3444287bb047205940b4935d159913c630f82b905fe0b9c5338b13092a13c444287bb25f652d404794d28fa7187c15c858124ae299c1748b13063e19943e9948aa4af125492b808f012a534e507845116594bf60b48faea56f0a2c17c835290b30cb418083528bc316b498988590bc144ee10292fc872b44ec1ca4a0b8c56409212ac64304aa205421441b180b206c22e0c27b25f5024604a8091114d135e26b83310e3e536418082ff29a6079c0f083310e3e0d6c14b825d1ec20f841f18a0b256e1b6c2fd86750ce6170295bc3310e3e3d841ad825d05260a5c1f083e3141609d415c92b709aa118a95bc5c706ca0d740008f99256e239409f88a6a56f4adc48a94d511454ade0b688f3027e22ca7ccc8c3119205b446a4a0b8e3e3e6444592b70c1219cc50592be8b830f8c1f092e3004e007423280af1471135ea6c82ff05ce1c7c198835b04ba535c2e080ef247e009c26b92e28363188c0b681b0a9af0cc438f835b052e3d84a6c830105fe534c95b86db24c6538426b84d90bf6009c00e94d6a9c721bc90e54e18ce619d438f92e3256d536e32094daa9bf0a5c80354dd8c56466aa6dc19501c1536638f8358a9af02bc51c845ea9ab18640478fe72439534e14582f906a95346801938a834317340d085d0a89314442aa836b0055452696984cca0ef0c640c8827f2291106608994488813102420c9076a99b17a42d05175a17207d41e691748ebb1d7492653e7868e073c9f344018a5a446c20091e0a99307dc72854c583da07d4730527f886649fc27053ef8c964fbaa61c47b0cda12caa5dcf4b0aba1f1c0058f6aa71f427c9c74b458c9619241c74b4396862d1437d8b22a973097412c813ca96b025411d54ad8df212448d654a58b260efaa51c25904ba03b409c544fa89e02c2a50c11b2565527e1458293031151f61dd81e727f2168aa35c56303aa161aa2dc36506d617ec2994f83a25a3e0aa28d3f903c60a3aa1dc27d23b5508634a86a120954fee22989808a6b07949708f410a6a263a9fcc69d0d5e412a9f4c5e50b454496234868522494f8e0da909888eb073423a53c9835600c48a953bf89da48e29bbc1950b662192991c0c3293d4c863f08f410e75142630d86630a1217da903d03b0fee481c24e50c188d24302986d1a51ca94c1624180f0a5db13340f586c10ba1) (ReplayFast.packedGroup 6 0x26242838959131e187c28fc51f106a538a246c3651d2a0d3417b429d835e09d42bd83651d2a15e417b89112336241448b890f10be0a741a387010a0e186c48088a3121a147c224883912121d347f941b7835e0bdc14b8293122a06dc48b86e31232135c0d7829305160d9474a8029003a23f40c18001039a39720dbc59b107e23f20d7c57b06ca3a545da8bb905ee06bc9fc8eb9068e06dc2cd883f11fa248c4979425091a3f2c774891d0b6624da41fc365176a2ee49fc8eb91d2a0d560e78e5c836f0bdc1b28e95176a2ee49fc8eb9068e216c0db898d131e176c77c87031dd219ac4c3883f289d06de1b28eb91d2a0bdc1dd83b90766009c9f883550b9e0cbc1958ee901ee176c9b08978835f15ec1b28e9505ee0eec0db91ad0b46167c5fe835b04ce522c0d741b7944217941b28ee910e60d9474a8bb517720bdc1dd83b906d20d347bb835906b6099c19581b70cfa4a6ca284f7785ee0d944c989910dce1b0c4c384f91dc121ce1b28ee91d2a0bdc43985fd069a24f40f78e5c90e70cec10141af92220d94196833111fe24640d785b310e528862bd83651d2a0bdc1a68905200e28840d791cf11fd15ee17b836b06ce14fc2a88fed0aaa096c1338f77122e53642e194c506b615eaa6cc2f7122646b4a6bc6f712293dde29f83651d2a2ed45dc82f727f23ddc75c83470af553562e185509eef0dac1b386490aaa4fe412d8f768af70dac1b3857b1315534e1b5836713aa3fb448754c5922e1ba448c483f87760dac1d98367107d522e0be81b6a8fb0a6c8d6544f89f20abaa18c6470cd6412a7c5c2771f1550962468fcb035d4fa60498d3aa63712444695317837206ec12f929a884f109c49e519ba336245a988c36b06ca00a400e9227250718a429c51ff86ca2ed2507c029003a283a8edc5ab1dd1473e7748e5d03ee341a8d6c3bb10b63d4c314859ea347095c3008f52a30b46144f1519b920a1bec48a518593c21bec4c5516193c645464e283851da544ee77c89eb13ce1bbc4c6510d85ee3e94970907f8cd63be283cc91302da25925fecbfd13d2279c37d898ca04340844e789d10dee2732828c8dd11b21bdc46d5021a04227a438189eca0431bf437c89e69fff19ac77c89eb0dde279a7e0c95f0dea25aa77ccef90de61c144f74fb79f6e1bcc37f89f09f6f27ac37489e89df3264c375898e9a33016445d4bfd97fa264437b898e97fb1c1437f89ec97cb1c144e74b8183ba3b3a58ac3bb27f24fa2572c77d0f4a50c252ac9ad07be2652467c8d307be233a21fc3b9076610fa3aec3e1130115ee7f689048ab306642ac43338c66062217bcae5077600741b383330af60bdc759835903ce51a41819483284a2e0459c8a55120d15ee199857b03ce1d722bdc33315ca0d9c2bd942516292e4e0cb81b503f12c5675991a307c224940dc8211120d15ee00e806b0eba0454199907f236e3acc572836728ee509458a83e1124a325c10382110af52c565f2947c8af700cc68c8cb30af636123aeceb3068a3b3a2bdc75d1e9d0bde17b8ecf06662b941dd8367284a260458a89230af60f844b68eb30b4226348d18b2f042605fc4824b158666079475981b9120a29568e38c968af708b41b38ae5284a260419983bb06d2248ca4183e10ce23acc2d0898d23464a6c109825f04de06ec48242f786662b941dd801d06ce079ca34857b05ee520ca1289808af70ccc00e8eb328d204540f3892320fe46dc572836712da2ff40e681bf127a07f42f28b1528fa51dc5c9433395ca0d9c2bd8f291d6629545c08fb714aa2e047598f290af60ee401383671d9e07744918069066603d4896829f1f0626444ac868b030226242be898d07c612c483c8e75239e3be2199ca55170215ec7948eb31d9e07744918069119a0ee419986bb01fa041c7cf8d38866729545c0857b1e523acc76781dd124601a44668fff120a2acc7e08f8111ce0ccc49e820d131a0f8c0a189869fff29545c08eb31e5215ec7ff8ecf03ba248c0bd8959204225b416382c51322233435d81172521408676780691f070ee401388cd05b63e0c4c84fff94aa2e047598f290af62b941b38fb783c25224a5092cb124607445fece6b189a35541cc8d1897030d6495981e105f64da41498fcd06b52ce61498fe28af72b941b38a551d6615ec1a28ecf29424b2c59c457b94aa059457283671f6e3b3c959948929424b2c07c857b18fe30a46448bfd18222dfe03c83c700a245322bdc35f06ce15ec6c28d111df2379c1fb91388af70e640258d1919662dfc5c08d391b1e01841e39487024e11bca02914d0ebe3fec0a8807d20761fdc28d857b093934668c68df122e634627dbc3451d652ce664d8b391e3234948c38da09e0f1d7c8ff876096733c1c1cc8c9a94ab2b941b38eb3192e3c0c52a8f28966f2564163896c966b45844c14b33824e37fa598cb31057a0b0449a4b3192460b244c84b2f965e248c1618958965f0af415d891e965b2cb449082d912f92cb616182c712692c561dd83b316271924135826f0c8e4082587c8a302a2243257ac21312452b961b28eea959b18bc2994ab3919a25b41658990951b09747ff4a8b804e44b2534c6e72555299e89e9034941f4d6491349a783423e542e645a98b521fda4d2d23120c9221e1cc8d7e90e75314685483f84ce15547e746d7816a513c970455384ce))))) (q (q (q (ReplayFast.packedGroup 6 0x38320b4c30d02d21c2c11e86d7060a4b8236bc23d12d21ddc32e8365003a009c31589b71f8222ec36b8fea9f830dac1b2836708b211147f6916113451dde4b481af141e276c3118365122e05b470e877705ee115c27789d08eef0d941b488bb1f8210e4315841b138a022405e844d1a321dda7e0c8bb06ca007401389b70dae4fa2507c36b06ca3f0211ec1af06d60d9411e884d8c5214ca11ec1650052007442f818906d60d941b3865d1fda18ac4f1823d08b211148a889a2847b276c28389b712d208f445d470b805200743858a0f10be062a385c30d035e0dac1b2884d0e163f06314853a909b4b8408d824c8e1705a44ed8935035e0d944b4816f1f82388a0b4c30d035e0bdc1b28029003a0da435d86270d6a19c4184830b109a22640c5870b0de6463c4eb8961139224b44298457121e22cc08d8169083634ec04989aea31f1bcc184918f12be0f8c4b2518f8de60c241858029003a189c44c818b05720d9413b8623126e3f04498892110a623f48d68e1d1c0a08e42b187b70b121f34425921b1ee2490a7e0c36502de35d670281d11c1924de1b28ee68e170c340d786bb06120c2c014801d0c4e22640c586b50cd60d9449b896b0e1627742bf921291330dac1b285328e17189c0d786b50cd60c3435d830912d60c2c49b80290c9a0bdc1b2801d0e1627ac44c88532076489c48c8169022a369c9218e1c909b189c0d786b500521aec18583090cd60bdc1b2801d09ce1c2437a8fc1126e27ac4299227123208440b48e0c861b078c0d782f7119a5094a1e88db061a1c0437a88dd11be189c33586b4861b50f446d830d10be2322186c8d3287a236ca1281e3119a06bc17b83bb06ca00741b483b3004e08cc13b945f114202bca3e88dd0d76189c15c841b0d6a487c46890550ce2237c31280931fe60c3446586f31aea35bc69587b7039611bc3e6849d231e20842b1884ca8fb08cca1e88db284a078c46681af05ee0dac1b283690cfe1ba475e88df06223b9c7c686850c5635bc04988d0a8bf50f422b88daa87b078c46682f70e0e1c1446983e311b150960f188cd05ee0ee41b5836506d2009ca12943d11b61c1c377870511a6237c46c86471e7e19ac02280f111821a7c8258f3b0c66232c46482bb1b96049c67d543d83c62334a1281af05ee0dac1b4864509fe234c38486f511b2237c022869f101d509617b83b90962237425986fb0892236a9f8c9e713d61b8c4f453618dda279a5b5cb6b0d3d0cce014801d0c5e0cca9afc16f1f613dce17e8f72a6230cb4a1e521382de388a886c57d1259432e49a89330dee24c2768c92b121a251c4af83fd13a11b7626986dc962b007401380af089602da56ec36b06ce53520f1c1e306b129a648b89db23da25a229ac9d70b0627a2109c36b06ca00a400e835d0a66090c0c141fb86ca0d9c07492b31c3a3a4472c8d031da2291c76d41e386ca0d9c76981af1dce078c74a92b31cba00045238d0683c70bfc1b28e5d035e3b9c17b856306ca007456e8e951db2432c68341af842607ec8e781af06b20d945da8bb9162a078c8e38c6c83f707ec8e782f706ca3ba42ed8d0703ea253c1b38ed300a22ed45dc821306b24fe44a98e5d07c615a4534894683f7084c19681fb04b60d6a1aac3550a6a274c37189d08a6b1bb437c89f086ab27b44f786e7139d0a3e318841a84270d540f38355239e12340d781a705ee0d944918213131a01145dc93f9051e2644988910286ab12348e7853512460d941aa8eb8a207263c37c83e3130d3ce650f898e923b0dac1b385c51e7114d68e7848d035e0bdc1dd836b06ca079429a898d041a24f4034891d12b2440c2cf928317f9440e1dc8365004e1674880912d131225b40b6935a923b0bdc1dd836b076608ac9708bfd1df216748868647220514d624681af123a14d44ac491d8b3226240f291ec8a6b12342cd89910b32262430d81e5035e0bdc1b2836725c214d44c7891d12da1be41128665130e4d7c19e84d30af60c9490985a7130a262c8fe8ed3083e3b829afc96d07720d9401388e701ee01a455988cd262f037c6e551cf86ca3a528d6d45f02d205ac4b0519b93220bdc1b38bfd131a3e6c37e898b130e0e1421e89849a3334644d14fcb9f9627c437a89d09f971c0437489d29f4b1c0438389ec90e721cc4f6870713a13dde1dd836b06ca168c2cf81e325053a2e0498d6494db0a249af4a2193de1ba44f6491d931e3be44c98a6d131915ee17b8991131e1b8c37c899324c6261a28fce911cb207b468141b786920d3474541af85ee06bc0db851f0af60cfc14b8293107f0a74a6b89168af70bdc5fe947d1226241437f89168a3f06dc0d7857b06ca3a545da8bb905ee0eec1b5801d0766009c84993f91d720d1c14e85db1dd217343358fa521ca20fc482895913060a6428f88a8907f0d9400e802705260a5448089091146147e05a8fea853b244c149898c836f0d9474a8bb517720bdc0db829d27f2166c75c883f068e248a14ec1b7053a0a3c28f8839a6b24c4228fc2f706ca3a540d7851f051e096c5da836923360a341a6898f12b2248c37182d913263ae41878677262d147e1a68990853b06dc0d7857b0af20bdc2cc829d05360a348c2883913da276c4b486190a0e147a488c6f9130d21ce37d8701139d20e617b81b70af606bc2cc829d053646141468579091a) (ReplayFast.packedGroup 6 0x20f420f8860851f078c4c7830f035e0bdc74594310c660a3a420c11901f200740138f831c290c3e17b81e304863be479c82f703c6090c37d884109fe21341878d3a909b0bdc50f811890830bdc37d81e304863be408c80f9058a00744bd89e7057e011436b86e3109a1dde07c836506d21ddc31887bd962a106a371c11901f20dac1b2801d06d2009c5c884a50d3e259c05b89b5012a2db236bc11901f206bc1b2801d004e1aec5c884a512ce02dc4da80951ac90b1608c80f903c606bc17b8365003a009c4888ef904860b1437d867105e2499405b8d3b136a259c4f38095059e21045b58d64858b0bdc0f1891104863be408c80f9035e0d9400e8027131e26344c986e3132219c4178926512b202dc4c18619058a025435d8fdb05720bd436b89890f7a248a121c243211524460f182f706d60da47c68f3d1aea21cc4c78911132135d608c80f9035e0ee400e8631095e35d435d4f3d823203e45108f3c9ba325b407c83b906ca037c6e884b3027e112c4544a218772009c07a86dd01e11bee51086fb0dde27c27c1c11903c60bdc115863328623be450f89930dda261c79cc3e313190a3e08c80f9003a009c1478e15816e103c187c11901f2007401380b70c62078c0d782f70d6a2c543358243061e261a147c11903c606bc1b283691a76256413e8619058a1aec15c921d10de1ee4a5a828f13050b1617b81af03c6046474580f906ca38544c986ed130e12944c1809516d635941628f8312d93a2e1b28045177626342ee8ba29c2b19ac32380f907720dac1b28369004e1a7c8258631130612bc04a8f3f1aca03c41628f3b12d934ee17b836b06ca0da438386ef0e0a34ec318841b094a090c4e686470cd601147ee4d3b823203e40d783b9003a009c69d86bb00d60bd407a81fa9aeb0bd403540e986ca03a46b74d3b823203e417b83b906ca12bc69d8d75069235926bac0f907720d940138be51e7e03c479d8d751c2a255c04a89709c2b0afc98b4d7591ca02544754d3b877203e4257836b06ca0da401386b116d62f943238f3f1f1a1a7c0788045170a23d406f897897cb26e404a896a96d70dac1b2836916da2daa5c8c2f70232078c50f898e97131a7c6b242f18c6619c417886b6943f03e41b281b7003a2136183806a8eef26d407c801d004e259c05b80950eed21064da81af0d76046407c83650052007401386b51fb618cc4ec8967016e02543bb82f5031624cc3dec16f1a751dde1b28d6f01f20ee401380f501d10c2607c83b906ca00740138243139e191c3358309008a412c3188633095e02dc4da89670926123604a8d6e8233123408c462386d60d949a644a786d60d94426423984721c2437989d287f32ff41f18872861b0c245f289cc86131c2438389e68487090c4e986ef139d090e38386f513dd08e64f586f5139907fe8d1869e82f7272438389d882d301a44994119835e0d9408c835d023205a418681e305ee0dac1b48367131205ec0228309132212a44c38239120a3fb4429898b131e1bb44c98647242a1a7c49e83f9032a256490e886d107621942d381b503fd08e60f18989061226440d7836502f63b9c022811902d20c341b5836904860c2c11c869f235a2e22121c1e3061a05a418489910956260c31084a9130e046424583f912b205b42538243131d129e1b2811903c60c244c8830d02d212a44c383f912b205b470a81af0c4e1adc338896d00d22cba1fcc1e3035e0bdc31992e10d6e263c335830f8dda264a184c1af06ca3b9c0f18583124601a4186417b82d20c340f181af05ee26340bd899117fa078c17b898d0dfa261c1d98453251505ee25489870de21c0c4c9898f0242203a08cc30d0052046400e817b19b20ae40f1898902d206bc1dc83651dce08e44ac818b0c460c2c36b898f0cba18ac420423986120c144c88583124505ee0f18119131205940b4848b061a06bc17b83650472264430d8ee70d0e160c491830f131e1be44c384a713061b5c0bd890507f2287a36bc98902ca0dac014801d06ce25640c492f91fda1ef44c588370a0e148a187c239023205a41dc8029003a0c3c256862b24be19740c4430f86ca0bdc0f18239132206bc773868702d20c3400e8027094e260c42f845712b222a405a8e8a847304640b4848b061a078c25484ab130e260c0f1898902ca00a400e8239131e3f44a0e42398c42078c0d7823905ed090e1fc921c84731bb44c983f90cd6487435b863312b104660d7836b06ca046456681e3035e0bdc4c883651dce1a1c75c411982ca0c340f181af06d60d9415c811906160c140be899112b2241430f827904721ee443785330c523ce208cc30d02d204640f181af06d60d9436b830f048614ca187c99105ee00a400e830f03064d644c786e31e7a264a36bc36b06ca49aa0b4c30d03c606bc17b8365005200740b486d713221aec184830b0eee060c0c5862f1f524d6435a907f13191dde0f186d7132206bc35d830b12460c244ac8365172226240b7870a82d305a436bc1af05ee0d94773868506ca3b620b4c30d03c606bc17b8365005200740b486d70d760c241858777031618bc7d48fff0d691dde0d786bb06160bdc3bb89330e0e1c1449583e312611dde1b2870b047a397c0e68e96847b076c11e470b86ca35d471146d782d20bdc0f18bfd1f4a0f8c4e8453b8c6e14ea11ece4703aa)) (q (ReplayFast.packedGroup 6 0x7fc36082f70dce088c4e484490676115c36b896108a6112400e8027016a11244d788b30126266c1b3843d137a3e3ca6983851afd088e17b86e70dae07fc14b86c107760ee41b2801d0766009c111845908a61134458844110be26b425689bb09b6257c05a80931b22362426494a70d0a421447888d3278a1692111c2f70dce07fc11185190b92282c4d645c9808a07fc36084490676115c224895d052e17240b2816d1fc624222e4c449087a26ac00e8027016a1b5c1b5802906ce17244848fed13620e140008d7f0316024496888d08b932574014801d034e0c6228cc99908922652111c66105ee1b9c0ff863f01be0dbc1118998867719141dd83b9003a009c22b862d209619f419582e5243202c4548422381be0dbc1f8861b0dae011432282f706ca0074013845710be10f4455895b016a265c111809307ce0cec40585f714c2146428b8689210a0004a288d6886771d3435e831b85720d620ffc6c10176037c17b899103fe1b94224898d13060c2636b845313120dbc4c040bb81be0bdc19f80bb0d821ba40ff86fb1f6e114c22486d713460a3e4db836f13b502ee18480bb13e20bdc1b5836906ce0c6c9ac86291f361b5c48b8f8d13c60a3c4f4827f042e064c4be8641087a115c1128317138a22ec05e87c30f3606cc2298d18863702ec4ed80df0636274422989a306de11244db431b817609544d1845902a222ea18cc18923d9095642f89db01be00a400e836f136e18ac32e818914d102ee17b8701061202ec12a8fcb051e30d42fd865d0eed095605d830901be112418c86dd08a62474192843d0676172461a92630dbe17ec32f8677096e115c32e86e3091a0c6c37f8909136222b44d5825512e11bfe1b7890f13aa22cc4de897504ab09fc0c980bd070a089412a46e3920e26544cd88ab132e25bc4ce827f0326187405e864307ce089418b8a5c8dbb0c6417b86ff01be0464371431985ee1bfc1b5836906ce4d643148f9b08ae1b5c7db89b3122622dc4ef843d1f1a187413f8641032627044bc80bd044a0c5c16087c30f6e3fcc42f896481770c2417b80df01760c6422487090dba3edc22986d706491b7617b86ff01be0eec1d98367087a1b7493182c50cbe115c22988391f361b5c2e748398b4e20e44cf8907132a266c4cb896f0b8618741f3822523fa267241cc1190b8621041b78949121e275445989bd107225d2420c941121226c445689ab12e220e6105864100b202f4420470981be4d642298325058a17ec32e4325935227741b789b886330bdc38080df06d60d9c7e58947064a0c644dd86430e124d6442f865d1fda27244af862b1396088c13b89ad032a0dbc4cc8459116202f4944470985ee1ddc14740bb86120bdc3808709051e251c47880bb0eef1ddc4e486d78dae20e2420c22520ed1dde28a890d0052007442f818923da257a05dc31905ee1c0406f836b06ce4d6442f865d1fda27244af862b1396088c13b89ad0c8206541b7899908b222c490b80bb1ea91c261f1830905ee1bfc47a8457028a22da371c453133d1b5e2cc84a68af724b41b78926896725241b78940891b23cc1b788ea884f0dac1b3899d1fda241a184c2f710e60cfc0f142c5867a4cba0f1c3e317f906de1b38d7b003a51a49598d8b1a9634fc6ad8a47195106be1b789c88233275c1b789b281d30d941b4863908350246048895d011e22b206fc2f706ca06bc0f1811901f2037c07482c5091a06dc21381ff1dce0c244f886851ade11245f2430985ee06dc25981190dd20c2406f82f701d206dc0f1845703fd12ce08c80f901be06dc2468427058a078c0d782f706ca26444ac8ee70d0a35bc0478095115211444c141ff9f96264c4c886e7130d06de16280e901be191408c80f903c606bc17b836b005200741b484b3036e15ec0ff869f00d618f442984a724f11a060a688a88c7b08e44c986f1131907fe02282391d1506de25980df0c8a0dac1b481ff0966129406f84570c4e1234162811901f2078c0d782f707720d9401386b70ce203d431e81b7141118f66b280fd1a5515ee259848d058a03a406f8645023203e40f182f707720dac1b28369095e261c4af845104720b3c4588045011e2e22259c0df0c4e123408c80f9035e0eec1d986bb0d6a41540fd448d858a037c08c80f9003a009c24640e981be217c06f811901f2007401380e9091b4c0405b40e983c612cc07489591322037c08c80f9035e0bdc1b5836506d2109c75e83111f1a18ac4c18497091912ce06f83f98c4e0c3e8d1943081d3037c08c80f907720c3c22884b307f2046407c801d058a009c06f830f08a202dc1dc84b306ca25a44db80951ade124c4e88a2101d10c3e187811901f2037c1fc8427877212c422484b287f30bdc0d78365069a3e22187c1190613052c45d42c590be037a147c28f13d21c244e8428f8dfe1c044e6424d849a4acc54840df83c60bdc14783f9051e0464162842712f60afc187802701f20ee407a82f706ca0c2436b8f3f11ee037c5c294310dc618cc3bb4427851e0c3c21388411a7608ac3199430884f0a3c17b81e307f10a3e1878027023203e41dc82c501ea078c0d782f706d60d941b3898f12da18f4112828f17fa26447738add0c261a0434286f9230a261c6e888e70af60cf419284d30b4e17244c282af084e17ec0ca85331312141c4328ed31dc2) (ReplayFast.packedGroup 6 0x17cc17b87050dd626044d483311ee60c644ad45f3933e1b84389930f13522e244368b6b133908d64cd83e3133e0eec33f80e10dee45f42be859f10f23e8c7df872113024a342f9823512b624944b782ed1e813efe4cf89a9171229844ce85ab1e4d3ede28283e3133e0bdc07087050dd6268c4c089a90c5e0cc4a188fa984ae0d6a7d2c32909924bc27c8c5990a753e3e4da8f8993420dbc4ec4f8391560dbc4594f6f8c5e18cc4b04f5586d652aa58acfe516293cf611586330c1d248616689209e7319ac31390f09df312fc4e04be59a76464c328861712b926e618e831712fd18f60568be4861b0c344c3898f0e06263211cc63d0472261a4b5c96b015a26e2768c985097e264a485c90b12313a2e00e80272145385612f826b06a537466e886f10dd6273a6e8d361139935d631394309a77029c61a4d198e560d6261ac63117c92ff6318943097cb0d941b484ab08352e46375870313a52e261b5836714c2154241cc62f295116be2d7883913d516be2d785b313bd03be19780c101dd242e48584c311c12e1613782632841242e25b84bf1296242a5b6c48f0fed2dae41d85ab10d114ee0c0853a966f101c46e4b038776167c8d385a2951315e48c149f18c3227c2530c3bb003a008c1d9802706ce0684a2485cc94bb03843708a3b0b0225947d789e69477247c7d78932880f00a400e8023004e101c2be88d88a770dac1b2853a885b0dac1b4822b0859287e26994a2943b248c168891e9003200459b4a0b8c8a191c39c417f82fe18dc51d455986d60d9c2ac4a0984ba4a024f8c27d24ee464a4e1cb2d123d252e1b48367019610ca07bc3b9004e4e2c07b491186d60d9430886130c3614cc4ec48fd8512194230fc61f0c26259a47ac5b3244523ce0df8a1c91d7199418b82c1055113ee05d836906ce032c21984fb276d23164ed898913b24f0c4b040bb817603844c841ff81c207fc4f8487187760dac1b2879d0c5205f453a48618a6a24d488689308a6b14d42bfc5810afe276a426c9e907760d942d1893106ba188c0b2896505b23eba3efc3170fbd210607086e1134225bc4ad82c7287520fe060923e898313044e348398b5a2792405c5ab1295200616882c112ad08d613f8317058208d23e9c31705820d3a3cfc68b1db11e761b5836525051e6e0178f6e853b11e414e477f877a4802111c331044518f6273863c8eef00cc85646258c4a52d223fc36908fd09ee13d8ff28ebb0d8c400470985aa2c0a373c6e70f3d1c061858fbe8dff0f3ca1346fd852e21c237dc4f328951b8e1e9927c8b9300ec9cb454f8c4e1f4a28cc3d70a9d038633f80e08a1f0e8428743fd805e1dfa1aac3c7221d0cee28093dc8613157485b429d8c123e4212ac03120ad078e07d90628367042c9c141b186d60d9c7f640e183c606c417b80e1036640841aa85fd200e0a2c1ac82b904ea096c198949704aa2454499895107fa259a12ac6f91da1078e0d882f701c206cc1aa84d7204106ce1ef80e1036207fc05d82f706d60da41b383e303c60cc414e89a1151a0d6c1498295107e22e402c81b312a2172c4f08c79070a29ec12a41b381c206c417b81ff03c60cc41ad828b12ce0a5445c80bb052620fc13a83590572279c106819107fa06cc865879d25a21ee418488da853b0f8c17b86f7036207fc07081e3066202ec1ac835b05720a54145829d116e25947d9921d219621bc17f87b920a20c2604785c083c727bc37b89ea81c3078c22980e084f346b4487890102de23f2070c1e3089206c40ff80df06ce0c2419d80e1064a26e44b593591f3610f422b891913ca271c45e82790b910c260d881e3204a17ec7e141af835e26b20f1c1b1052e0bdc0ff81e310e214620f1c1b103fe0bdc1dc801d0766009c0f183090466537c4e980e108b2113445e8441095a26e405a809309b612442768d86861306c414b830903fe217c4b54309a00e06c20f1c1b103fe078c1cb86d7052e037c31590070649078e81281b183fe02ec06f82f706d60da44c981e312b21bec18489870dfa263436b8add0dc626244c588a904f61bfc1b789830c563e3432e896d120a0b1c0c981b08dff02ec17b8309130e1bf43ae898c86131bec05d81e312b24fec05d8309087a2614224898301be0dbc4c493592336241422b82791152016454443098892260c18480de8df70bdc05d910317f9078e05d885f131e0bdc37c81e3130d1b961b2801d06ce3afca3492b326811b8e36b898901be11444c1836f08b2260236fc4910126362236ec36506d218ac20d45f7804e0ee407a89cd12ca25e446c89b31f7a23d228cc9eb0dfa274a16ec2dd118a0b2c49042dd85ba0b24465432b8b3205f41ae42558866270a111c3bb077209ac1958a3283ff07fc17b86c104464fc41f1835484471bac37289ec83ff1b0417b81ff044609542248519067617dc4b486bd81be0d9c21e845308ae27144d188bb06de09ec4ed93591f36245c2e489e286771124115833a8bef0bdc372822304aa112428c80df06ce259421e845308ae27044cf88b7023209ec9ac8f9b1226277c2e4c059070a2a2228cc9b70dca26ca12ac2550dca1b9c4e6425593d21bc44e842238d820bdc1dc801d0766009c111825508b2114c22688bb0882274442f89b7095a271426d8969016a12fc04984ef1b0d095636b822304aa268a111c6d7008a))) (q (q (ReplayFast.packedGroup 6 0xdac1af836906ce19dc7c683370c72256413e930b1f7224f41bf92f902da147448282210d1a17b47f687b10cc6262c5b681950b6a2192196c9870df2184c33f864706d60da4327886f0f72218c19686771f1a0cdc216863512b2260c13e8491214e23341a7837f85720ac21a7d2f90bda076c0348922865b264430980bb0dc225b4196833b1f222cc219dc6651e864c7c4c1848b092a03a405688cc865b25b4332895910022a244ac896d06d60d9440094ad25f2260c0b290d285af01a455942d192b225b4400866525f214748c1428782060d9c74e839918ad08d6196848c82f721cca188bfd0c5e05ec1b789ad0e0e26d209cc62f2861040e08189990272260411a82d1050e268438382f705ae1c444d1898113420a0c3838029003a008c013814f02920dfc474833d147a21e47d187d312de19dc07642d79302266414389a10e0e0bdc1418029003a008c013873b029e05240a8837f11d222ac908833512b62f944b787dd0ff90a1e4c082d3050e26a2169c04505ad0b4611a80450272040c16882d305af1c5c6ba80ba85a7040c09c823505a226044cc89a10e0e0bdc38882d7067600a400e8023004e053c0a4837f11d2029c0608fdf120e082c169433b930226640a488e9065b13ec22d4319896e49ba16bc99905ae2602169cfb9127d0b464c0899913521bd417b828713421cec16882d305af054445542d3933226a4014801d0046009c16989951a76053c1bf42d385061bd4014801d0046009c933814f10da0dfc446814911d20cd44b7949d25d224fc25b916e85a326644d4828713420a0c37a804507720da41d9836705a20b5c4ca926710da3e1c169921112b60aec4b7833509c223a443e9287132d0b4e15c83b900520074011802706fe12bc16782d3057e256c492896f0c66166c27842d7857200a400e8023004e34ec98a837f059e256a168c36b005200741b48023004e119431893ef0c1e19c44b782bb057e256c31e837e850f1bd417b8029003a008c013872313460a1c15c82d505ae0b44160892506fe256c4b790db1156051c92b88e8850f1bd417b872313460a1c44788630cc23d0c4ca815108a222aa143d2f30dce12dc25f88e91296265a09cc103133204e418c83310e2a3d84196899f1f520a1a196c045286218c43138464863304e40818999135208d439582f70dda153c4d0429987660f92143c71528620bdc3138703134104e64d180e102721c7c11ac3b302060f9209cc9a301c21b840818999077200741d989a90cc204e4483823509b6265c25f8287133a0a644d086130c9e21b444688f51f4a4bc4974893f11d20c544b787bf151e0d4c173806a853326744d48999097e0eec1d98731133e17342d58f1c850f08d44d180e1053226a44cc8997097e268c33080e10dc2268439b8287123a28f449f886d064e50ca11ac9a31352198407086e1133208d44ce829913421cdc143891d147a24fc4368327111a1b2437384b7129623a214cc731171108d64d489a301c226641dd83b9076614fc11a87310872267c19d85cd132a16ac53c4235934626a433080e10dc22664014801d0046009c4d086130c9e21b4437888d10c623d4373893f11d24ec44a587bf06a612dc15c92e9101225bc174837e8273268c4d4866101c21b840818999034e0a4c09c899f008a1cc421389a10c2608d414c886d111a23d4373893f0d2223a214cd19311fa256c45580c3015108d64d0861301c21b844cb84bf212e198407086e111ea3e94942893f11d2169c5c6413982060ecc2ea83e482070f8c4cf82350632268409c89a90dd60bdc0818283051209f44c088ab12b61cb422580a91346265406180c1132e225447441039342267c4d486eb05ee00a400e8023004e0a644c0872d0526268c30986610ca221b443787cd111a218c807893f065a0d4c15c868f0d1a160449292b705ce0bfc4b7884106fe0c8c08182aa853326844cf89a90dd60bdc1b58369067e1ce432a886d10de21e441d87cd111a1ee47d1829905720d3c4b7822d0ce20fe44ad86330c1e09ac3f043f9869e25bc33882b913520eec014801d00460ecc01382cf059a0dfc49284a9220242942e8893f133615649bb899c869f0aec15e895b0f02249214cc31d0dd60d3c1078215127e24943c0910112b625bc30c92f9047619a497482a905561b1c8d0909b231504e61f1899f046a0c644d08029003a008c01383f90dc21c4c39089a31302184c141865110da21bc3e687b90cde097412c828d0532256c45582d10b82051404788e906fe134c50f813912de03743328317055519be1f1899f046a0c644d083f90e4226041dd836b07660d9c3378fed1ef626740cb85cf127e083c2d68eb08cdf0c644d083e3133e08d41fc872113020a0c38986e10dee26544d18613133e0eec1b583650ca221b443a883b106e19bc4cd86351efe14e40be85a28cdf0d9c1b58fed133a15f49898f35127e059433746f7915626041f8814508c213ec47443f985ee1c147d0898086330c644d4871901c20fe44d14319846a0a6c18c89a30be71c9442d431987c60eec11a86c1133e19fc438899b0b3e15f47df423587c6267c483823513420c644d180e10dc21ccc38c89811352085c330831d1712224c4ce4319846a26841f1899f0e4a0bdc1fc89a90de6153c4c04235920e0f8c4cf8029003a3edc4cd82351346) (ReplayFast.packedGroup 6 0xdac25b84d1138a02fc7d8880d02ca26dc31a8a28827f1c84070833125a23d8454688dd144222ec09f933b11f1059e046829881db0ee40b340a5811a0ecc05280e101da1c841f240a78c6e0dac1b280a681db023405280e10e82141407040a5811a25a431b836b06ca0294053c1810a71029631b83bb06d60d9453a408d808a023438f80e1014a04e44f680ab014e25a2055c71f06623d840708045027222ec1b583690c32487443787b901563e3431a89b71e820ae413d40ab89ae1c7c0708935165a17f47d98916814b023438f80e106623d8426b80a5126a22ec4f689db051229b430a886f0f72029c4b4831b2611029e1459006814b023438f83311ec2135c022810328622ff430886331f1e0bac11a80a506de3e0c7b7892d243a0a2404982c31fcd02964ae89af124e05bc1618fb0811b0114081808d0e3a02eca188bfd02723cfc319848d1f1e2cd405280a712ba26bc055814111a102ae380935f124d029e08180a5050618cc308836f1ede194c7d8814510de05947c187b90c4a08ec1a780890e024ac413c40a58c66029c1b7895d059a0b3c0528926814f3dbc16682cf125a0296380834e811b0b440468345050d02361558103008a0b440bd82870baa029430f808d05ae02ac469895f01da029a0b3c635147103b6084943a814f0a0c8c9909110de1ee443180a681570b44052808d0156053c46440ab82060114168817b050e0aac052808d05ae0a0c32a886f0f720ee417b87110c3e3e2c11d8165011202ac24a849111a228e431a8f9902a24ac445040ab82ca195443788630c3e0bdc38880450baa191c1b5836506d21a3c2f6865f0cc615e4307830507e20d7431d40a79f161a3c2f686630609023615580a50c3e040c02282d102f6191c055808d139e259c053897b0cee0cdc0a480ed11ed029e0b389d9014e05b4983816882db22143dd8f8b02a205940b688b925622452053c0a70659059e022836b06ca0da431a860f26ce05947c5874d1112054498f88b90916029c20d408d8556029430f8103008a0b440bd82830ca202ac15580a50c3e040c02282d102f6191c1b5836506d221bc3dc8863011a18d4307865f26ce1a3c0b2848b1f16106c4af80a702a2229a046c86f10c621d441b82d101560fc415580a50c3e040c022817b05ee1c44143833b06fe02344b082f30d1a17c4332852112ae0acc13c891f040e24e480c8b8d02cd0bce28e858300d228ea159c67705e60acc0b3c14911c90236247886f0f723e2c0468069125a09e41038fd51291023643787b9050608ec7c5886305ee1c44799851d0d1a198c03481670a3a00e41dd836b06ce169413c8fed125e3bfc44e835f070a0e0c1c389290ff21d1c21d808d11490dfe3dc89c912be3ccc034892a8677218c3dc861f008a05ec17b87110baa1a3c2f6931f0cbe198c18288c51f16160c4ab8a3b05e60acc472814912bd0c161bb87e7272102ae081804505a205ec15580a50156080c1dc82f70e2212b41b38ef50732320a101c49107ee273ca1d895e8157187c081804502f60bdc388864706ca26d44ae82830ca221bc3dc88631f1608ec0b2808901560d744da8599124e3eec23292b1121102ae30f836b06d218ec4d7860f0a3a197c34640a58556040c02282d102f60a1c05280ab040606bc1bf89b50506184c328886d10de1f344318305046a19dc19d437f82063e2430b82830ca221b443787cd10c60c147a182350cbe0cee17782b302921232182c66511d61a340e880690af508d64b8836f12e9080e17b864706d60da431c80ad0c1e03a432f86d30d9e122c101828320e9080e31c8029003a273c0a888b9201a49741828cd91266080c103895081570b4416b8103008a0b440bd82f70e22029415580ab150e0114323836b06d2183c32f833a81570ee4258810301560d3c0a08234869f23441b788d4814b0aac081804505a205ec17b87110c8e0ee41b4802307662b74216865f0da219dc05284b105ae0a0c309833b26460d3c32a886f10c63d0c347849511a202ae05580e8869f184c141865f139625cc46989bb062e0e14328886d0f9a4014372433b867622c40a588d28677184c141865510de218c347849502a2228216bc9cf029e236a052c2d10c6e0aac14382d7067602948b292e7060a245410889328677273c196c15111710b5e323842d0cbe040c022817b0506184c328886f10c61a342bc86228557040c02282d102f60bdc38882870c8e27b44e882830caa21b443a886f0f9a1fd43dc82d715ba278c196833b12fa05240a888f911760cf427d89c5070a0d3c4b4842d0cbe1b44155434fa5f250ec0b280892562245c0d5839a86770bdc388864706d60da433b8f8d085a184431a8969136e50ec13d808911762bf448b820b1f72254a196c71105720cb44be833726410cb615d8b311f2225a216bc103008a05ec17b871113da2744141865510de1ee443687cd0c8e0dac1b4836713b60dbc4db82d712d218e47c6860f12fa197c36886d305560ae415f931511ba02b4125825d257d0aae18b82ab01ba05240a888f9281a22ea16bc2f70e220d1497c943b02da022448b815115fa22ea168c04502060b444c88bfd02722cd2168c9870206263c143867f0c261be41968989244a21b443787b910c60d3c4b682d1260e0cec16b8922869f20ec4c4836f13061be4309889f0baa)) (q (ReplayFast.packedGroup 6 0x189c825432986020d62190c45501690c6e597896d1242255a18cc36b06ca4ff2167c9591202082c49c42bf859e232415f8956859f0b3c15d88ca861f249c48f809311490bae83c89d685ab042c6b442cd8c4e1c3c18740e9835e03a459a42ab87720ecc36884da852b0bdc061830b06b20aac14a859d0dae1aec40784a904710aae18582f70892200c255866b0fb608e214ac30b06b2030c31382f702062cd414a9431036e1c0408c4295869a2e8a0dbc1ff05ee040c19281af0dea2cd4181835882f706dc4c8817b12b106de0db8969059a24d20dbc2d5143904660818b3502321bcc1924167803a01ac01380b703c246fc4d781b712c103a637a832481870dac1b280e9055620e4155813901d202341dc836b06ca00741b483b3004e0d9c0b383e31c7a1cec1ae8f7f0c464da4232845b052a030c93f832f278a411405b82e705d50bce08a946885d70da401383670e6a03bc076843f24dd059e15581390bd2059a0c7c1cf1cc9059e1b280e905560cac1b583671fda04e4370808d02060ee400e8369004e188c1ae85331efe05942fd83e30e76119422d829501863f347bd80db24fe41140cb8089016e063c15c8167285227c448f8939037e255a109c3bb2692084a16cc21715e90b5e46188cd042e2362168c26b04c25082155c2b3027105b63118365005200740b64289841a085c49e42879212260c105894084a70ee40138ff101e106060c089ec836f025424b81b6827303a4046836b06ca0bdc0ff862f027244ec121825305260d6c1ac826b27f214ca129c08d05ee04e489d80e903fe18bc1b583650a7214cc2ce936905fa0d62121c25704c20d6a09cc0e9011a07fc3178f5481d304e404683b301d2090c1f284a50a0607fa121c3e3011a0a2417b824303fe03a40818367050e094a144c3e3008a03a40818139011a0eec1dc836b005200741b3840f081a0a1c7ee86970e764e4c111867d06420ba41a98293293e00040348278850f2f0c1cc8b5e81d3040c09c808d06d60da41b3828907320aac2ea804507c6320c5af82870bce17a464a8c9318ae1574074873b0d32508c9d688451e963cdc5fc40e998ae17a464985d507e2179c64a855d060a0004641872b05a203a463142d18d160774162c10b126a01a446e428796be0f8c022836b06d20bdc0ff82430c62183c143869d06b10aae09c808d07660aaa144c36718f2040c09c808d07660a24155c3e505560ace1d9936e85570d9400e8369004e0bdc0ff913b0c620d6420d844b06063fda144c36717860f8c02282890bd20bdc0ff8243051f4fe41ac428986ce3a7477a83e30baa0fc477f82870bce3c042ae8305000203a4a1193ad108a3d2c85c8d0c81d30784014801d290203a40c5428786ca00a41b482f703fe090c31886bb252a106c17e948116720a0e13c800084a70bdc129827b9ba227bc5c889ea84a70dac1b480450d3e0d6211ac30d0e7e0bda0b4c16913a6130447d416982d223c425f88ec82d3130c26489ba82cf27844f78951126623cc4bd4139820602347c7832502ce05a409c836f03fe1b841b583670aa248944d8886d10764ddc0fe84b282733e3c0818169051e184c04681ff0dc204e41b48367135e0f8c0d7849108b6193c43e8877096e4ea20b4cf8f020604e40b482f70e562cd41418729035e023419283b906d20ecc1b3846508b621f425b84e1029e0d3c908833517ca533c11a4169827202341928f8f02d2040a0b3c08d064a3e3c00e816704a609ec37086ef13120d64181830100d509ee1298f8f0206059c4d786170b4e04e4046832506d20d9c17b87290e562cd4141831d08b6194443e886d096e51c2129cf8f02ce26bc30b808d03fe1b8484b8139011a07fc0818325051e198437081670b4e1b1c91186c5063a0ca44a484b71312123439a916f08c9059e2d38139011a0c947c7810306de059c0ff828f0dc21984912886d10762234363922304a62504432891d1361059e0818139011a0c947c78167166a1cac17b81698dda0f8c0d741678c2a169c1b4836705061bbc18e865105ee21b4394888d06321b2a09cc08d064a3e3c08181190dd60bdc09c85050e7d04e609c808d064a3e3c08181190dd60bdc1d9872d07c904e604683251f1e040c08c86eb29960bda05fcf83115902360468166814b14244b0408d811a029428280bb06620d6c05d80e100520074149828b293e29a2046c0a5011a191c1dd836506d219ac10381670e2602fc31884a524ca1ae458a841a817f059c38982f7017e0294046810302321c147c740bf8c8e19ac10380a5011a040c09c80bf12c225641b7895d04f61c540b482f684f718c4323866b040e0d941b484a50d261ef2103c36b06d23cf20b4c9650e06257a09cc0a51f1e263c1038bfc817f19ac052808d020602fc5fe8119166a0cc438a82f70e0606bc7be8f6108c102fe13e8619011a0ecc0b4860104c2095c046810305ee0d6c05f40a5814a04e4046866b04c20ecc1f28713289d02fe130866b06ca0da4370830d055e3cfc26884b711ce261405f8653101a21b443b89831f0e1d2c25284290836112c1cc808901aa22a2103c26104ae1c541ad41698e260f92052c08d014a059c0b48505017506064f38581126505ee11982d9143905b60c1835c82d31c8407089ed06b21c8407083bb057204fc2d1945b11160b1447c827d0776) (q (ReplayFast.packedGroup 6 0x7fc38d86e100b20ee4256836502ce26dc46e89ed0486188c1ae896902ca02544f8424380b2276c78892b3237d059e04680ab03fe1c6c38f86e100b20ee4256816711b6090c2038f1084870ae41b2862306ba2ae4464416781560d940b392b306b9059e04680ab00b20ee42568331003a3c4403592b702cd08e6a53931b11a1088e75285d91e2508467528f130bb23c420ffc05905ee07fc37e902083ff0f8437e80c282730ee401380f1095a26dc46e897d13a223e47de89688157023402c83bb0dfa04e42d185a50e3e401c070828b13da02ac4b4413986620ee400e8027256e04fc0f38069095a41147a080b701ea52c446e88c91142234436f88d2811b01640ff808d0e6603de1ef80c281ab007401380b501aa4162046c05903fe0ecc04680c30e620f92054c64507760ee4115862d209619f417280a91521023602c83b903fe0eec1f087370c8a023422c86571eee226407b822b05ca28ca07bc0590c8a0eec1dc8029003a03dc80881b904c6062c82582e70cf903de06a805907760ee4014801d0312000413c82ff05ce3e6433e809116f2412a06ac01d004e408a046c3e1011902a614b801d004e500405a862d04460d4a046c05903fe1cdc14b81ff06a6098432b822280b3016406183e107be04e41158633286208d414582fd011a0d4c1dc836906ce09a419780a924fe117a046c05901860f7c1f081390c6608aca18823525ee023406a80e9003a00a4108818705fa0a2c7e28b890dc24b6c207853d09e2197c07b835310b252c418a837f11b2235c44988de842304e402c80c307be0f84319822b286208d406a808d047104e602c80c307be0f8404682110272090c11a8a7317f9090e0748029003a06e47e6818b0602426209cc05901860844227863107c2023407483df06ca00a400e8369004e06240008279027250c411a830100d202bc70a833b0835084602c80c301aa023407483df0052007410882390312000413c830100d252dc7cc832d296108e61b58365003a0da414981b91f9a06ec117826f0d320d4a108c05901860f7c1f08235042208e453994308473084404680d501d201640618397077200a400e80270d4a1a8c0dc8a091f9a062c034912d296204d446088cd0292233a108c05901860f8406a83df282e08d404680e906d600a400e83690312000409c94310d321a8c0c8c19101d200a400e8189000209e40348e8d1d4a042c7cc419181d200a400e8189000209e41dc8027042201a405b82d7296203d48808287059e124c9ae4139811a0d9c5d18bc117ba430c5ae4119841e178206ac05901860f7c1f082f7061a023400e80d50d764a54181806a81d30dac1b28acc81ab016406183df07c20bdc13d8647061a02341b5836901aa090c34f40d585ee09ec335830d06621adc8218631066652dc0348319000101662a782cd070602341dd83b306ce094417b80d504720f7c22b8449087a040c08c8f9b26b2283c2e68165027203a448288a9131a26144c580590b5631f2074c63f0de626e44bc88b71382277c489822501d104e64c9897f138e22f448c89e51372089432180e980b20a0405e81930f8248a206ac25105ee04e41c1864506d60da402283e107c6214c36b869f020603a422884390dba022414783b90766136c31f825712e6261c4dd88b1121a08941918059050202f406a87750f8606440c98947123a272a12bc6f5120a22a47688059191503a6074810284a304e4322808d06d60da439287230d322e8c131825707660f941dc8365003a110422c8b8914c206ec26d822f04222944489891912160a4209cc3830c4e02341d9880f02721b84392872307ca2264226844108b20944147c9d31326054445e425194c22e2431f828f052a25cc4d689c91376272c191866907ce18842d5825111221b1a14ac3b90766136c14884bf1da2054445742919e3a16ac4c5815111690a3e31f89cd12f2275c4d988b71382277c11286690c42141c05e84bf1eb906de1dc83b309b629847658e8d1d9206dc2ec8ecc842327344c38217121906de4e68ef913d504e604686bb05ee203c1c183b909fe08e41ad88530dae04e410881b7095e114421c83b9004e03d41d984db026e05a476482bf0d0223320dbc4ab036d0846046880f05ee1aec27f835b077200a45488be3052a3e7a09cc08d101e0bdc1ad810304721b5c35d81af08a212ac1af408d811a0f7c1f180c30c8a189c392838305ee112409c943127f20a3c1488297053604642ce821106363a32147c08d07be17cc0614211851e2634489821112610a3e16c89190de6241209cc08d07be030c39291a2811b04e416682d105ee04e4323808d07c20c34121828e85a304e43358647040e0dac1b487150d421aa45c294211f1a2e8c00e825703762eac18d859d2782294448189050576240209cc01d076604e42f4869507ca2e1416887270656095c5d1844d08b24044a00833527822944587890485a304e42f482350d520b441a78e15046904e617b8387066e04e21c3c2f7005200741d9835b07ca166c2cb885310be489c141435b87c20d6a1c1c22d0ce20caa1a7c34f28410c660b2831925ee09e21bfc8d911860834463435f91a622c40a5898686b7153c11c434f84ae0d4a19dd04b0d2e0bdc19bc3e104f50cd6317836b06ca00a400e85330a721aa42ce9114865b0ee4545432b8c8a) (ReplayFast.packedGroup 6 0x2940618059011a02ec37089af1366260c4d881191281035606a8059011a02ec05283df0e8211341dc87ff1e25035605680a500b2023405d83df0e8250241cb81b1089a11040818459018604fc0bb849102d602540a880d482ef26cc4d885ad128104fe0528059027e27a20b5c059011a02ec05283df0e8211341dc87ff0776030c2cf8f10827f278c2d6895282070dac0468059014a02ec39e83690e82195c7c680c30dc227244e6898713a2272c52a89bb12e6186c2be86410a0e0f9c112866505821d3a06ac0a5018602344c6857d131102fe1b58369063a0c5c4f58f8d12f102b602c808d0176141405640b18416253a056c0b100b2023405d80a50e82195c39e83b9015a040c3f487ff141602fc09f86cf20962e8c5e48b7907ee035205fc059011a02ec1dc80a5015a040c3f487ff0776030c2cf8913122e243448789090afa02fa09fc36b06ce15440468059014a02ec39e83690e82195c7c680ad02061164061813f13be22d44c589e313aa25dc10b82850fbd04fe05880ad0206029402c808d01761d0422c83b90fd21ffc1dd80c30b3e04fc0b58f1110c201a40bb824d012105de05280c300b22cda0b5c193014a030c046805902ce0fdc03488ad135e26dc49380d510c20a14283861b02d647da09fc3bb01860164052859f1b32362443080e180d2059a058c08d00b2029405d8741015a040c22c87e9018600a400e802701620384034818681c3016404680bb014a009c00e80b1016a1d0408d92e0817f124478840ad814a016404680bb072e0aca052c059011a02ec1b58367014a1cbc05f80e102ee113421c8103248e154405689bb121a3e4c4e540ad83fe06bc02c83bb0772023405282d3008a19140bb862b209619f407080bf01761cbc1b58367089a10e408192470aa202b4101813f05de2a42101c3671232271c7c989e4815b05dc05281ff035e0fc4070808d05a6030c014801d015a062409f891913ba47b44b5413f8052038400e80c303120dac1b38059011a02ec052872f02ee1134923855107720b4c1d9843909b6040c09f8203120a47b44ac420382a202fa0d7c0bf011a06ba0ffc14d017d06be0a888cc82ef016404680bb014a1cbc05f80c302ed038605f8059011a02ec052872f018603840bbc3e102062cd40a881ae81c3016404680bb014a1cbc16980bf01c2264c0a889d281c30164052836b06ce3fb405f808d01761cbc070898b02a2272a070c059011a02ec052872f07720b4c1d9843909b6113480a810306ce03840b48b8d02ee3c042d98943097e251a0bbc0bf00b2023405d80a50e5e0e144dd8151130903861b38efb0732322a05fc059011a02ec052872f05a60ee41b583b306ce0f842f381030aa202fc22888b1117a22d421c84db01c222ba05fc36b06ce016404680bb0bce15441f08103014a1cbc16980c307720ecc19280bf035e111426d813f06de26ac07089b0827f0d9c4de89d501c30e1425f8efa81ab26cc10b89828187016404680bb01aa1e7406180e107be1d02070c0d50f3a029206ac0d507c2038402c808d017614143a041398776168c0b640e181aa016404680bb0cae22641dd81e52905035602c808d01760dac1b283b30186195c71e8532811b04e4070808d0e6202961f080c2811b023402c83bb014a4b6c06a859f00d20074014818b037203da06ac08d014a016403483bb06d60d942d18f7e814b023406a8299089e01641b58365003a009c052863501da02bc745813f16063dfa09fc3bb06d60be41208a28814b0eec02c859f014a04e4070808d01aa0a6409f8737089e0ee425881771d5e0e5c00e806b03c2347c0008e7f2656324a0bbc3311d9605dc0ff8f3b05ba232c16392b7119107fe1dc80271e8203d20bbcecb07720dac1b4802705b6531c07a8f8d0c72257c0a688a6814b01644308139080e023406a8299089e02541dc84b101c204fc39b83310dc200a400e8023004e0d9c95b861f014a42641a994b10312096c13a8253237e51244a489d713b2243c4ea820d0b5a4952052c13901c21b8415c81e1237e02944ec413f889a023209cc0d5011a016409c89ed027e113414c413fa9ba023209cc64d01860f8402c808d0c9a030c22788bb01aa274409c896925b6053446e413980b21934061808d089e22ec06a89d10466053446e813900d201641dd85a301ed04e602c80d50c9a408417b873706620a4c1a982b904863ec206ac08d0892111c06140ab91a2024445080931191025645b857d1165023604680951f92030c1f08059011a02ac04a833106a60a2c14983b906b21c84256801d004e008c1b3825b2892411406a80f700d209741dd83b31e8207e4a5785cf0bee04e411c821081ef0d949b4835d05050256046833100b2007404a8721027e03844db80f712d2486403540f78e42038402c86bd01ed025615c80ab011a01641dd83b9076612b40ff86e10e3e1c6c1a8809505fe0ba417d8177040627a44f6893512d2084497e8917036206ec0cb85ce84070bec17f871b0e3e0ee4256820303023c42101c6e1077212b415c820312ca247c2c08f1084070d948c9886f0f72218c97c85ed02ca0d74430417784a2244410189b51366249c4ae89710b02464c332817684a301644db89ed126a25a41fb92fd13e2245c121c1650371025602c809502cf08e44db88dd0926274204ac08d0156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108427589cb12e6150c2a0940681570ee4256805906ca27144d58f9d13750296011805907760d9405281af014f168c2538118814b02ec01183df08b211340484093877602442d1817b11322184765409180d2009e013801d016a0ee4256805906ca0242011c023014e02ec02c80df014a0f843a04023814e008c04981ff0156262c056822b045a258c15d8976815b024c05580a51396008c02c80df0d420ee41b283b3284250c4325902713ca26fc25f8bb08157008c02c80df0c9202aa053c05901be029c01186a91c2a02ae0819420814f029c1dd802300b2037c38f85a30e42191c1dc836b06ca0d9c5da80ad0aa21b3c82580ab095a038476c40ad8046016406f80a70e3e02b41dd85a30126278c4b180b105b601a446b40b18126278402c80df0dc2008c053871f015a258c8c9886f10c61ee413e89e30c261c844e589df0776167c2d1857906ca0c7c75c823b13620bfc04480ec815b0a2c1dd85a305f22c0a053c0bb00b2037c1f083df0e6d008e05d83e10045024604881671add008e011805901be0dac1b28367015a05b411c80a7177203dc430855117121b3c10340ad8046024c05d805901be0ee41b5836506ce3fb44ef892f07be272c05380e91efe278c3ff89b10b02124476d40a78126008c49789df0472084c2bf4023846a024c05d839700b20eec1b283b3014e030c01189df0bb23ba42e781eb1a0e3fd47a7402380d202ec0d8836706d62e242e5837f003a009c011944904b6098c2a8805901be1b542a983650c920f7c1dc80ad01621c541a98139270a0b9c63480f501fe306a09cc1e1238d02b605d83df122623fc486820f0286053448288e1107e228a053c36506ce016476a80bb072e3424966923c812701641b281391dce02b405d83bb290602ec1f08093077602b4053859e815b024c115805901be0d94101817c812705f404980ad02fe016406f86a9035e040ca108e15282d05fe05d801d004e111c19040ad815a01a40498089027205fc02c80df0dc224cc48f89350c3206048c9943b10ea21bc15c8a1d138620dc3dc929902ca065c7f7892c832f0d949a08a2a812702ec1f0805906ca35cc0be80ad0776024c04bc0690b45024e056817f017630d4049845500d20c3a049c0ad186a016406f813902fe02ec1cb86e106ca01a44988933123e249c49591930126025c4368875114a3e1c3bc844312524c642ef8c6d289a341a0bec139047102b605680bb003a009c0bbc0b7089e02ba055c3bb0c6218d42cf4091812202aa056c1390176016406f83651dce2ed45dc942102ee11540568ed9089e059a0bbc13906ca01647738bb501be2ee4a1080bb07760f840fd859e827302ec1f081970af205fc02c80df07720dac1b2813901d20d743118f7f02ca05f43ff89350f3e297209cc1970af203a40cb81390af214ec05d805901be0ee41b283df0e82089417f84b103f605dc22780ba844b016406f80bb07be1cdc3a083310af214ec822806903f702ec1ef805907720d9400e8027096202bc0768176832f05fc0fd81970486175443080a506ca016475c83b900d212c41128ed88487065c0d789e910c207ec02c83b906ca01a475c80a50d1612c476c423580b2473a112c68b0589065e0d7819703f615e40bf805901be1b841b289e713ae24c42838615044a244c5da80a5261e21d441b852302ca0bac97b8633286208d2112c61500b2037c370878112ca464c43a883714d6148a0cbc05906ca065c108c5d91d29065e2ea81fb0af214fc02c80df07760d941d98253020602947748a610d9e173c36a8bfd28621c5410386a303220da41b3819714123dec42e41fb8af2016406f836b06ca0da4108822503f6090c128825380b20eec1b283b324a22efa121c5d9048509465da86988487016406f836b06ca0da45cd8ba30d3107ee02c80df0d560ae40bf86e10772009c4f38931060e0c2c17a896511b203d4a1d808903f5089602c80df06d60d941b4804517721a62108c1af00b2037c1dc8365004e218410880a50e820bfc07a84b11baa3b6407f8b36842302ec02c80df06d60da417382ed0e821ce47c684470c7505fe05d81cb02fe0844112823907c214d2120c1df25c908f602c8365047a1c2a11cc059126d08960bf81cb0422084e02c80df06d60d941b48bb9176a3b9c34c8eb903ba3a52108c05901be0eeca66418181760eeca41417f835e084407481cb00b2037c3708365042605fc773835d0302059442685811d2a25a40ee8fae842708440e5816c8423072c02c80df07760d940d785a3176a080e5dc942083ff016406f86a906ca2e9c5d49420817702ec0d7c0450baa016406f836b06ca0da41b38bb91da631b474a85e90bce3b9c7748d0703ea3cdc3b287b320e23ae434c81af257a074472e41af80b2037c014801d034e471c0f08213030d05de0b38ed882d7077475c413f82424baa056c3b9096202b4a5b40b1851202c44c6411990c23b9a081c05923fd03562d7894f0b5e202c4aa40c380b20d941b38ed281770ecc05283e4815b016406f836506d218c420d86972095029602c850501bd025602c80df0d9e2982046c0951175016602c80a5011a02ec15980ad014a016404680bb07760ecc1cb81b107be1d0422684410206502409f80c30b9e124406a40c3814a030c02c808d01761b844c889e913b6278c08c8952827f) (ReplayFast.packedGroup 6 0x79c96b42dd89de1a0c24e42db8a2a43da16cc34d09de055a16bc12701a90a4e149929c831728247e6818a84e74d9c13942cda20e0002139c60b091217fc29c419d83ca0b32046c0d7033a023413942d5a2f60462169d1d71d1905060a18141158d023604685ce85a300cc8de8372831749040c542cf84ce3e547e742cd8a5e3db2163c68705c10b162019094857f12f425c82be84eb178c13a427f8ae209fa160c56f27b5084e2368212857f35048d842bb8a023f82159d22b23610aae321838c818b031409e429b88f212b214cd3e510850a5608b847d0d6612c42ca901722590a4e3b281ed2931090612081dd18590a460f68c4a851f1d443bb428b8ae63f720fdc345039e07ea144c27b14b10a1e01a91e481e30144078428581ce1d7a141c1db03b23b2a140c563187502d61ec80b484f70f6413d427f8902046213ecebd1dbd09ee2408575023109e60d3906a84ef09c41358135205108f611e90f281cf1df43d280e684eb15b487d426f8efa462a12ec34503c506560ca88311026151212bc6a7296647c2129c20f1d660d247464251846e2c1a124c27104d604d49fa42438ade3f720eac6ad257100560b081d50ac6018c3d280150fed08f60e681ed14a61d7a11dc68b206508e63d291a1189108d6087822d80fe404c0b4422b87b2494c813422981a2510a113cf3703ea4dc2112d1a11ce1084e2b587f684231d8c3c6929e841f0d14846420d82120b52103d487024e44f40d9420382164cf20ffc10b01fe30620fdc0fd208d072633f933c8383018c8ee41b782fa122200ec01d294906c600e94c2835f00749c741a3803a4b8a062c01d0189067600e9446833700748e140a1803a02820cbc01d2261064600e947483030074888417f803a40720bec01d0cd905ee00e920a82db00740cd4169803a45620b3c01d228d051600e8f66827300742e34119803a0efa015c01d0055040e94d936a81ef003c3d681c881e33d1c87f40eb83da037e15184710262447c3af877d0f4a037c07540ed86e24f2c1b940e987ee126a070c56903de073c950846f0756003c85d40df801e070206ad0d92161032633d82b481870eac9cd40c1903a1db404a40bf82024ad205dc3310e2a483205ac6d5134d02c60f781ab039a1e8a056c22704521d0a055c0ab152a2a8c1068aae815702ac549820f153102ae1058217155102a64fc8149028a05044fd40a7890e4172052c11d23e611f404e409f8ac6393204ec01d00fe00ec8ad80f1202604f4a5c80c10192447412480ae812f15742ec9174812b027c001809c81270c1c9344091a972446409e408d803a06740d1802a80b300748449121055d00a61d19014804f0f3c1ce839121ea0e3a011d1c71d55007605d83e1003a184402c8365005215e444c80231712298401389d713ba476c4ea402780460164530802906ca3ba410880268047007430880bb004600a42bc889900b2037c38d870f0fd2007404689db0c4226da046c01d0c3a025a014c01d0c22008c32280bb00b2037c1b2808d0122025438d8719089a116422080290556412c1158bbb1eee024a014c02300b2037c04a8719011a02441dd83651dc600a42cf40978c3626ba04ac08d0122008c05d805907760ee41b283b3089a114c22084ad09b63b5c771809702cd024601186450176016406f83b906ca0ecc38787250882136c5d794211dc50236011805901be0234048870f14c10246046801d0c22008c322805907760d94048859f1776025482540918046016406f83bb07660d9c4d387190051023601186450176016406f83bb06ca02347768bbd2842167c2298028811b0234011805901be1c3c1b583670aa2035405d83df06ca11040b4833904022e14773408d811a01641dd83650149023605d83df0053008c04683bb003a184405d88990b463ddc014805901be113432d8b0301210236011805901be1c9c0554027803a008c05d8621089a26ca00ec02300b2037c1b2801d004e1c3c3938723132626345c48a6123b6262a013c01d004602ec02c80df07760d94014808d015a1ccc38d844d0152009c03480a6815b00744c88023017601641dc8365089a114c25689831f3a261a046c0230176016406f83b906ca0ecc22987310e2e261c4c8844d088212b44c18ed109b6124476b40298046116405d401d867e00a413f828104ee007401180bb011a1164451408d804602ec02c83bb06ca0f8422c8871011a02962cf8ee6803b008c05d801d08b2228c3c088a6805301641b28bb5014a0cfc00e805901be008c39283830e461c3c32280bb06d60da4a10832b0d321a5c226844100521e040db8069057d00a6011805901be1c3c1dc87250766136c3918a6117120cfc1b28367176e3b4c5d98ee71dd23b8474a81910bb202b200ec0ab0046016406f87230c8a0eec1b583690b4202c434c802300b2037c387872314c22e2405583650052007405a81872812035477440b5804601641c1836525c20c6c75c40b180b20d9400e8bbb26fe292411e892c8157008c31383830c8a016406f88990d2a07fc2ce82070635029605d83e101560292056c22b00461914316904b0cbe277c05f89c10a86150420f915e815708ac01186450c5a412c32f833f0176016406f83b906d60d941b48367089a114c22084ad0e7a0aac04a8f8d0aa202ac3218ed317663ba476c8ee1083e)) (q (ReplayFast.packedGroup 6 0x5a627a9026825b370c1d38d5c82270f4c23e811300fe40c48ae901302d204f4156935504e2102409680b32746140c178452f89ea0f4c297449385460b5a226d13f23610d561aa90df077a1fcc22684e082ab049c07f914f02aa000c249878a846b0f6411a452f84f604b623e84091c11013e2ec855d03ea0f341a281dd044e41c496787b10f5e04bc09690091e9621442c494191eb23dac297889b0a2e013c97890390a8d15f60928127025e307c8f78c808af71d7c3d28f788ad746dc11a4559869a07121d9c3cd025e0ecca3c435190a20d4225cc3d10971154e6e5923b1bad153e76d923b1d6d14f66e291ef1d5514ee2428487253647ea29cd083211d14d689f90008a670f4423f8a408a6307043af91e285970b2c53f41df8a3a0ddc0ef93ea8a5f15749a84351879a0d4204ec10f01390b16a3182c4870b11bc1c24349a8c60d221c9c39d07250d961de836489930f4c8e543f986c60fe423384c88a5705f435a450f9f8e1b6433a84ac821b421c08681d7108a21247ba876d27e513461e684d08a130c8c9a983248a03481c41344fba38e454a10cc34503b20862016c117228600b40e5829f259200648f544f7806201240d59108805b0f342b481f702c200b403944f1825e049c6e144c78572049c07e84c729a21152272d1b90ebd135e1a2812701fa134e7108e28886b0e9c6df4393879e0e4c21a801722d913460fb8f692169132e28192c481cf03f4073432f83a60cba131c5d904c50cbe0b0832e899317642ae81f500a23cdc95587610d821fc493984da87ab0f5423b81188487478413f82430231131ea398a9a89871cac26044499d1a112475944c188fa13020a3c3f7028d130608b84b0897f01a49ab43519e960d42213c1ed084e3d5a25ed1e7023112e62418118884307d42104447888e07d40f68e8089674dac25644a98952444c3fb85bb0b72199c28387fa895318fc32085bc845b14743ec41c788fa044c11640e78546038e09380e70ebe478c004800701c6071a253c42d1842049c5fb41ff83fe318407e8c1e85d3041c17444a5a2e637ca24ed1731bc50e7e73882a31bd90e567378ec504ee37aa136ceb103ee393a042c08504d90b160bd827b09e615cc7ee91f8814f00fc1eb839f058a155c5a280a684ef03f409391e315ca1d7a042c11708fa02141ea843109e6137435f9027232244ba136c3d5086211dc13b86fb092a0464801833d072a04d413692a6892f00c40178d3e892b13cc95644938eaa44aa247c1f71875030e6238c230186318a053d0830a62029a246c10b0212300a216c12f085912265a2846d8a5611b2162c39f058911b688d82d488c337f478e942d1e550dfe085837f009908d6241823488b304947a840c383ae030a17bd16b201638a20a3c079006e11bc07f82f720ca43440a38f8488af46fc1ae845700d2289222bc35d237e2a8222aca3f15a9114e2ec949503ea213c3da9070875f14741bb84530fd60ebc9d04453a4620dda227c10b09d6113a113c5d9044d113e0978a6728f111363b39438889707dc6a444498d0e1a247534131820204c403c923910ae4552223cceb03de3482081c47902051106092922e887f14743cc443da36621149ec402b83da07d4739402187220084015430580720c121a1c36307f10c9e8308f50809b0f2c27584690f52013440c855d2215013609784690f52042c40c88231e962094885878f226a013403984cd0ac2055c0279223064e0d0a21cccfb01fa32f2216c12917d110a61e5847101fa0c0c9d943058a3a13941bb42638aba0c120bfc26504c6015c0bf442794ca211400493c6884307b4742438786c20e1c85c441b81f64922206c361070e51e21fcc3871e6d0d461fc8350850701240d5828314e1101e8e38c9287f3226c2638e2887cf076c1fe43bf825e4e1a1ddc05129190ee63b2807287674b4c26543ab824e4eca1cdc0b11cf10e362809260870f1d9c199438581fe03a48b190fc870704bc174437f825e4cfc89e82e886eb515c36c867502310dae1ac825316390b7e81e82de86d306ac0e1431f96560c7c1b487070dea2d1a1b4c31f16562ca43768b24818f189c0634367877a11ec23c929b0b3d0cae9f0832a86cb0ed471f42dd88da0b72163c1dd058d0b5e07f82d6861711bc185421380ca084a143c065050d095e280825686bf471c64a435b860234621a9c50528a50b0629382c0823f103c08f435180c252ea1a7c04526050d261e7850e8677190c7af43098c820c2219bc6e11d790cd62ed93e68667018453e43318902163a197c3cd2301028602b80a083434c440d0432d865a34140938dd2865b04bc0948cbc818f217c32e81848147028c00c93b48057031c015432b9e824bbc7c0432595fe29bc5804323968613dc5a086e9163d07e63259378834306840fc85d086430cf419c85d0863f2cac59f8b3d0dde2c72161c31f15ae1c2458682c316210c7e19f8b0515ad0c760348a3081d7073c075431b82120bda18cc0d1009238ea18bca2f00d22af2158cf4125de0ac218ace8d046e328a187c03b021e01aa186c127100a01a454f430b81fe049c1e584eb277a0c0e3c487870efa3d2c79742ff80d2286a17ec4ef024e48ba17dc1ed025e4b3a17bd065103e03a2177c3f713490bae1f8851506e90ba6276938085af0f1c02882d685cb03441a681e285c3) (ReplayFast.packedGroup 6 0x3c0a20fc4a5083e0e84957813909f245cca1a8deb0b7e051220fc4b70b4e065420f44a589f20e5c1cc841f086204e49578a7b29223a942ea85c31e2a0d3426f812521c639ba20fcef517862f040bd82c504f615cc6f08e9d1fba22049d28ec087df1d44a2a419587320f1c01980d128aa01743a9875102561f947a587ef06e60dc47a792370716145c0ca436f87b20e643bb84c90ea107e61b78d9106de07e40098d890092357c4198d4e86df0dbc0fc80131e160fdc068918702120e5c80a8eab1e3e0bc627782f0851f38b4147436f83f2004c18c80331d4a08a41028397202a3c52184c56303a207b49ec88451e963dd492d8f63024a504a0fcc01300920fbc1e9830906de36441e584ff03f234cc23890c71a9d0dbe00983ef06120f4c02490c31b222de45be800109fe4b2c145812f1ad234cc27e8d4e86130f4c00983ef0612107c27f81f91be604dc9948881227203ec8b98ec906de4b2c090835d1449107e1e9804909fe07e489a875f0efa107ca1b85e7231608146ff441fa31637820fcd4630d7e0a2c0fc8bc286130f4c0098399077613fc5e78bd105161292102c0d1025e4cfc89e9402815b0e641e3803306c2012403091f909820fc433f83710fd61f8c3f684e31e961fbc056875b00e20e2c91b924d03e2081420f8589061216321f7c01307de357c75583d300923a741d08b45069244d43af877d231637122bac39704510fbe0098d5f1d560eee1cc82bf806608a2009c01318d90a2e0e391f90aea0a2a009cc93002631e460582bf0776315c2ff82b10c26310c1f78c4c8c27320c2fa8c968bff0e5ca488c83192e17d462343bb857e315c00985ff28360ac43d78c47192e074424a42bf802631e460582bf077601441eb8051078e431c645846919050f5e62283d718850eee62a8c5307ee0eea15fc01318ae17fc15f8c468c0301e407d812705650afe02883c7218e291c8798c8b057e00043b1812f25961e349dd8c628bff01441e383d3072e4a2ca0785d5192e0d3417d94288bfb13e41e9928f072e29ea2fbc3970f9117ce2b185ad08d243047598819210117c61ac86bb14c516ce1e5812f09d611a497691d8892b07b481744418b5a3552213ca8d247d0f5e1fb948c875f01441e381d121e6075c213875f034e14543d2818702ba467217fc2ff153903c603c80fb01e10b1e09793a6802731b46498c0b002646fc00983d70742405422082c70baa315c0ed904118860fdc0848147217a16cc1d7855b0d0a051461442c799060e8453d82c70b6511066188c3902120fdc2f943d787ae0e8480a84ff02722d141a4835d237e04dc22091bf06ba125462a8c2103b6049c07d8456892b04bc55a84ed192d11066198c39025e13b455a4139a86e125423b81388027004c2208c6f189e0e8480a8c730bea30fa220c3d7074240542fb8c0d193613bc2f88c8d086213e453d92af0b7e170c0a284df088230922fbc2c718760e842148bff0b670f5c2f88c4488530e8480a843109f229ec95785bf0b86051426f8c15024a0b9c62642c798ae0e8480a8101086213e453d92af0b7e170c0a284df184604941738c96820316b42fa8c908027004c6378c05189e31a45a883a12596503c1a48c5d02d630fc6398c1b02020b1a009c3d707422d140098c59190a50dc96583490baa3b2c62494bf1849004e1b083a1202a004c21884f914f64abc2ea85bf0b8605ec26f8c5319120494a478c4280270e8480a801318a63224640812f069a17748718c4280270e8480a83d7168a50dc96583490baa004c2d98c45187a313460a812f09da10a22d9c1ed0b663b249cc8c208b6707442d94013980230ec62a8e8d0026305a2f9d065103e46522f8d32d217d17b60b0919c860b316c6258305186d178e1e985e50ada17864d382cf00b102ee05d81a081bf37ac7378ec501be3c2a2e6c3d30bca15b42e68fcf26c517466268c2901d632422d2cddb1cc6174476742c7854616943ea82c682f305e46e045dfa7c2032408c45d18d160a8c56f806914ad16960f6940a8b3b158c0f6859c8a8f0f1c1b180610f8e156c3e444fd854616921d8d0a122d9075e0e892ba80270a8c23881d7079601e4080886b07621e0c00992a289934a3c1de8e2c86ab076c0b0945d0f4e4672158c5e707a61b5427e8354838f11f408c41138226071a132c1cf0a8d09862b683d3023217942518069241d08c605489f30b76286a0dbc1b7023104f61328261027a08c2048c56d07a6046424381970bca01fc08782b1012107ae1e585e51e96209403984cd03d61b042644091a7120c8404845cb8b3238aa2e3c3c715b517066438e2f0b3239ca2dece45193a166474445bb819a05442c042898bce13f414445b9a37e3b820e3c3d3038d16d60f6812f079601cc3af87a5233a004c2d9c1ed0ac6167461145af988a0efc61e45ad83da04bc1e5846900e643143af43b98ac607b452390cf18ee1d2409783cb0771166602485988b4b07b48e88f788813102461f459d879611c4a6091c88a5f438c62242f9824e0b9e07f942f10360b620b4c3df07c22ada089c3d308fa51b408981690a5d03be087807f05f20b9c05780ef271116660d58f4d02e5163e05b946125e916064ff8aad0296288a2bfc34d0385151e0348a028813319c62e8a47259630ba17dc1d105250bc61a6868525bd0ab61a685dd05f5))) (q (q (ReplayFast.packedGroup 6 0x2e40788c451866040471983b881e316b462340b9990215f462183cb011501366298c5516922d2c275812f01723a3411d804d10461e3c0d940b987960d84a508c3b185646948d9851d0ebe209c42285b30baa51aa045c56303a207b486290bb0ebe220a02bc4ff0026103c08e84b523e6015c1ad85e70baa044c09b8087024e022c6468c9b00ce3162045c127002647cc0e5811d011602e4648834d0a5d02e609383610b3a019c626408b8026103c1b0806118aa0f2c1409204810f04dc6108c17185204bc033c4ed069a2ab202bc4ff002604747cf811307a650dc94583971846004c207811d23ea12d4870803b18f2049c9298467081e0d841e3948701721d7c3b087f124e248f420e853f0b9e3f3c1b2907d071a117c06b914501b2067c0b68077056603f476591a51879004e009806709f2179453d8397286a065c02b856d010e05ec6ab8d6d1a5635bc158813d01fe049c6bc878705b1021e043801300ce13e42f29435032e015c26e408780260644033c0571ae6021c033805700260f4c04583191dc1022e0178ed7057e08a41cb8e3c810f019c01781f880cf004c02b85e500ce13e4a1a8c670ada01441e3819718363014a33817b18d1019e02b8c0500ae022c03383a118cd019e045806700ae004c1e98e3d18ce31ac6348c73189e4cb408480868117019c02b801307a617942b683c700a2022c1cb80b918d631a43609135025e11a4076c4eb2291022e033805700260f4c71e8c6b18d231cc6279135021244f416340878f0e0b1a033c05700260f4c2b681c7010e306c0788c6a80af004c0338057011613e42f294351afe15b42f2803314f60e5c27c817b07a604f414380b90fc6033408c84d506e20dcc1f8851508be3db42cf81e71e71022e009805700ce13e42f28a7b072e50d40cb856d02f603448b9918d06de377202bc2671b22015c1338067002615b42f283d324a203b41a9811901164cfc09787630f1a357c6c48d9d04d234ca045c3cb0092357c5bc8d9d01160d346a791c7000207340e140ed879600cc024836107a6080c99f812f0ebe1d843b1903b0efa1f943aa878d051e03b45b78d7b1ab22dcc696905f288203fc0e0837300fa477c99e40ed879600cc0978adb267e1d8c41487610fe21d543af87e507a617942b685790b4e02e491e86c103260abc7b280ec855f349c6ad84eb27bd0a3e1cb83991c7a35ec6ac8d2d1b0a09a607f93a6840700cc2b685e507a6494408c8269110e080c6ac8b71252606ac0458d3c840715b41e980330bca1f243a887e3103249341b985151eda167c33f8fa703ce471c1018e8c84d315b41e981190bca49445ba8d7b1ab6022c1cc87c9238234fa02bc0130bca50dc03382670066015c6bf426780260f4c134806701a20a1c1478e3d04ce3c2c75282051e290a3e0198397074246341148ef2850f0f4c2f2856d051d09a6033803303f3004c2b685e507a6071ca1b928b072e07e202bc2610bca0f4c9458397286e15b405c87c90fc6015a0fcc3d30bca15b4114945522e64ccc6ef40679816004c2f2856d00ce065c27c8a7b286a0e5c0fc8c1d024e419c0bd8c7483f3179453d8397032e0f4c2b6813d0fc643e40c88c1f0c02119c08c40678026019c04381f907a638f464182678ada0f4c08c84670dc6139c2f28109063614547b6859f03ce01a405d817d21ca094c52d41f9872e0e8463b919718e9021e1e985e50ada50dc0e38c1d18ee01e407d8c412491016697f855504ce0162033c0130ada17941e98067010e1b8c1cb87c90fc64f3a045c1e50a75021e009850509ce019c028838107a617942b681190bc2119c7d380871e96022c1fb8051291a315487983d6811744d464040878f0e1f8c40c808707ee419416d8498810f0d846298c81191230c489a812f058e310c3af940301160a1a033c381006e0f4c2f2856d25160e5c3e480b90fc6098402bc05705760bac13a40578ada0f4c08c847b0bca0abc2f0836504d2099c7b68511010e015c03387a0802707e40098ee6858b04f43a8401383f2004c6b9413d87b217f453d83bd0bed004e009813d03f213e402982c5094a137676c8ed316fe3752252ced309060f6426483971cba524425244c9a9365152252ce951db217d477542c589f20f6423b9027058a375489c80fb07e24e942528eb511023a3a252c127290e1d7c72e8ae51d7104f60fc8d7303f204f4770449d87a6129209ec01303f204f424e802f0aea405224ec319057d04f600981f907a600bc27f813d093a15d4a07449da67e1d7c3be849d231608146ed449da31636f209ec13d17720a2a15fce911dae081476f41f983f2366415f81f90026014c239849d08e613248c38ef6899342bc788449d89f20f4c23b9027058a12741f7d41b07dd0afe0fc8d9903f2004c15f8f1a894b13fc14542bf857e0c6478842bf857e0e5ca078eaf040a3ca2239c3991dfd11767868ea7040a3c6220fc3d9073213220fcc1f9083e004c0298d7f08ba0ac42398d891abe36742fa8d4e88e70f1c27c83d90066012423b941b204e1f8c162837306e234cc5bb8b7b1abe353c28d851708e6431a22ec39900a635fa20fc1f90026107c252805387420ffc02992af0a920f645a2843109f250d413d80450b8616fc26f84dd08fe400c30780db08ba18ac23144a5a30e0fdc1cb839901a20424a488e9d05e2) (ReplayFast.packedGroup 6 0x3d1492d41778b5a3972061ced70a3e396470e93b923b10056009801507b244cc061856d0bca065c27c804d04560f941cb819104fe046401d91b708ce492c0b08177009200cc0c691c7249a1d4c3a8877d0fca107c77a82d106e214541f88f6d0b3e01a42c78077288237820c6c0331d1a06340858dc51d3a064e09383c705620c0c0d98eb2831b37049fb8e9b024e171a0bbc56d07b2179427c81190322013462b83d90bca0f941cb8177032e07fc233817998f2308c1e382b1024e0c0c16c8c9682ef30c49fb8c6118ea0d140ec83c700a2070c6214161a5363e9a061c01500263fe406180f502c20d740dc8177238e05e40c68ecb068a0f640f485df01e20d6435d8ac5157e0b24565418da38e09ec07a80330076046c08f8473249a1d447a58dfb024e45c4733925a82f3471c13d80f5006600ec7fc91bf0002430c0ed8355158201a451b94b1023e39920bbceaf01ea3fe40bb8e8d237e13e47528dc50d16049c0a08ffb0bce013474e4177a37e09ec07a803b0236047c6e281271ff63a720b0c27b002603d406184f900763fe41ec94a1045e177c078816102ee13e489983d9074210c40268391255e2d1428c85c30a92137c3079003082a091c0dd8b090c52452a0bbcecb1e2237ec77f84931cfd05861ac86bb00920584a588177041e05e40ee868b20dd05e66e682f91d9d05de6f58ec51cde049c27e4161889205042248e8d06b21aec0bc8253162103c61ec85e70daa03c414441418d760d64759825320f503c6a689037077a0682061cc93002603c41ae827b09f23fe489983d9237e050462b824101860e8402692af168a524402285490d76183c20a81e919062b9c574849115d5030e0098ff901ea03c40a080c319050506009827b0076046c62b8113023f44cc1ec83a1086201341c892af168a011400f85490c1e105412280b6822700046238a4718f103d627c803b22660f64087807f0906051411a806b23aa03d4813905b05da105483640f19ff20f640cd94a103fe03c462c8c2518923b2c09381ed039e0a8c0c6828500e503c60ff8c571906030c1d08429009a4abca4881d103da1714129835908a9030e63c83c70185023602483991e0e46c2026c4f928690056009804d006600542f283d3012204dc03680818ada0f4c08c91b700761794928860b01e23e9c0f29477241e06dc04084051fa60fac11f850506a64bfc167907d011a117a078c56d07a604648db803b0bca09cc7b6859f036e020420280690b1d01b68db840f023a47cc27f928b22460aec25a8329072e06e4129806d004628c40a08a9480db0f2c0978a1b287e2ab202cd02b0be10056026801500da01647648f1b009237cc7558e77265213f202cc0591d9602e67578dfb01d639fa02cd33f0ec61e343af8137002602e499f875f0796012402c839481731df41e58361081e047427f8f9f23ea12d423391a5025e0f4c72a8db91c9e03f49b9834507064a4450d85e7017501b600a804d002600ec052810f00d60274233806d1e3600540268013014a043c03f803b00d60274233806d1d923c2c085868b1d9201247558e77068a0c2486385f10baa0f1c28294351df501b61e5812f267e1d7c3b1878d00da3b2c78884eb253e3aba036c361234a01647374015809a004c01d811b294201ac1ae80b9026e005478d8023037216e49948a96802b072c019804906c201841e5812f267e1d7c3b0877d002a03c4788846900da01dca2087471b7605846d540f187a600cc20784ff1f3e04ec08f91f508f21ac40498307162606bc06680250a26510c2a48472802b06e40198361237e2a5c00091c71b8a005472740b9802600ec026811b00d6072ca50835d014a01fc077809d08ce01b478d8023037216e451b8ac902963aac73b8599000101b602483cb267e1d7c3b087e50eaa01b48d78397202a3abc7948e7f238e15fa036c7e520120d848df91a5235e393c737839721ae4054741405988d240ec1b087a92619015e1b090b2809b01340098087012217948db81ff026e015c6108c811d9201641a98c7705ae0a8c622405998aa3b241a2812706b232445578a1b09de01a403682091539015e2b683d30232182c2f28467002646dc1b08061079604bc02b850506a64bfc3608059017213ac51184cd00d2140205ccc1f18c203ac6214059825e0f2c6298e8d182e493c275830301aa0c3415e815680af15b41e9811908ce17941b2825300ae0e8402c4091a36e00ec18781e50121021e1e991b70ada103c0e384ff023a448c15d8359037204dc0438253024e286c54a80fd05a5015e37184e7025e07ac84e404d80ae004c0268137017232146128c8d18b24df409380ff06160f2c2758ecb0606046c9d388050a0a326a05cc04d026e004c07881130172064c64540b9802603c41b080b8822700ec1b0811b294201ac0e580b90226308409380ff08ad044e09785ad09d6305440282e70a0a313205ccc81183e11c405c40f186c2314c62a8c1701fe03c474692210f5103c607f84eb0236201428285f3187501366498013021e00ec035809d08ce0ef40e5807f07a60134078811303263b24085868b068a17c42f38505202a50d41cb817718ee08cc2a387d505c5064e2d685ae82db1aec1ac82531d9e1a142ee813d964e2c82089c3d3021e00ec035809d077a119c0268361017103c600983612942)) (q (ReplayFast.packedGroup 6 0x11427c80930492416c0d184671c321b8c021809f1bda18046c5409f80b2004c27c83a314f6011491984030822024c13d8e1900861754294905b27ee068c233809f0c02362204fc051078e37040eb8db481270f64241902702cd0166009802900860e8c02c809301f2386401f92330aae4d141f885150396027c08480ff021634c46938d391a5213a4a348d34813f031404f80f9268a00fc99f875f0f4a056c1d3812d1be1056e0e580f91a5e356c07e8d6728d24acc0ad8d3f0bda352a096c3a7040a3702062cc0701f6307a049c059002600a402183a307a6024c24592330aae0fc42018515018a05ac096817902ee048c0b4818d1b260e9c6fa418d85e2034417c8d3082f337e41d38d9682ef4d140e5812d007e04dc1a6817702f234c46c9812728d204ea0bcc4ef007e0e9c0688df525be51a43448ec882ef480c8ca416b9812324462a8c2109de0d34093877b21b90316009802907a603120b4c56d0bca079c0db920e818b0e8c0b5409380b2004c01480431c32024c640809f9bd20e9c6c34093812604146c783a71be1024e6448c53183e0b1c798878680b3004c01480430126016404f80c50212042c6cb8ec9007e0bcc6ae8d4d0bea364a062cd87297a3b246408ea31cda522406885ca813f016407c91d5002600a402183a307a60f2c04f8109021600fc9198557268a0fc42018515039603140b481771d962da4236417780920bcca448da11ac235446a1834d06d105a624682f318190316062933f0ebe40ec89284411d65031660084e91821027e02c80f923aa004c049802900860e8c1e992330aae100c04f80c502b612242f1415b88ba362a062cb5502f1027e00980f9268a072c1d185570a2a04bc0148043013e4cfc3af876320121e34062825302b6363c0838ece82b713b40ac80d11ab643546b340c580264d140e58029008652240b4933f0eca1ecc0098043018a356c24a8d4a818b004c0218497267e1d843aa804901a24fdc02d409f8396031202cc01300520e8c02c817700260e8c91984110806155c049802900860f4c04f818d0092056c7918bd717b211b20adc3a324661044201855700860f4c277815b0ada17949288bcf05a9056e1e98bd317aa3ab46c9905b069a00bc068811902b6121c3c5853900464b620c6cb5716b211b4646409f8026155c28a923307e20f4c04f8bd71922365c7598bd9005e416c08c84870a72008c71c83551cf9027e2bc801309de1a148ca88211046138c3c7818d013e3b241ac82530d76056c83780d103ba357204fc685022a4d140e590d7013e162a0c6cc5502030404622417780260f4c0b5d23307e204bc87391771032208c0248051265a1e3c63f82d9249d0166009809300860e8c1e980591b0e2f1c5e28c81005e48cc2ab8ea30806104428a905b08da046478684870a724fdc71583551cd90166009802900860e8c1e992330aae100c0b5825302ee2d545a9805902f311b46424177825e4cfc08287631b1e1e3493a40598af21aec1ac8c8918a6318434381dd00b105ae01f82f3022a52249a281cb02d60314642416b820a05a66c78e311cea3acc0688598820b4cfc3b1878d025e0f2c27682c70a6a03446ad40c58796322462982ad1885024e1e98e12810f01841e5948500ad01d6092808c802b0f1c02891268027005403a80870ada0f4c2f2827f002644cc9288a7b0076065c02681192496058423391b7032204141cb80c5009205a48e38093024e369c6e782c520bd024e2338197012600c49958adb078e395a049cda70126386a0b4cdbd1d1e3a440c98e8c818b004c8db8197020a313c0bc8c68810f01d400a8013012202040098091026e0cb48db83d30bca103c08e808722460aec1ac806d0bbe094c555803126b501d600a80751dcd024e1e382b300062b6a03ac075002a024c062411f958201a451b409380263fe407a8093020a0f4c0b580f10bbe1aec1ac825320de09f419b85a4818b005403a809300263fe427c8e8d1d221a2c0a085e7292201341cb82b11d1d024e13d80131ff203d401d811b294201ac08f81cb1cba3a542b181ed1db2024c6ea80ff08de049c061c4e524b5024e6178a4718cd01d600a8ee700ea0cb404980c5018504ee1ac825305fd03160b58ee11cba16d49bd91d2818736f474983cb1d1a313c02482771c8d01d600980a5012601d47718c6f1d2e3b6c765812f09d6084499f40758126004c05280c30076043c035809d077a072c1e980751dc20efc2d68e5280eb004c05280c300763b5c28f8c691cb23adc1e5812f0092474c2b18345053e01d4871938902ba175419080c481872e645cb8e93189e3a441bf8e8c812705dc09b832d002600ec08d806b0396528404980c318de3a5c72f8e231db6375c0d581ed01fe284c5c98a148187030c09d818d09d616b46d882e7061a1414731413b9b7a3a4c7238c4f01fe158c02488bf2391024e1e9840f09fe0e3409d8f9f23ea12d41ae8da908f22c4c049830706521a7c06b80d9004a144c42d85490866116c1f08169144e053c5574177802600ec08d806b039652840bb8ee318de3a5c72f8e23079601240d5932b03860e5c1a690151ddd05de009803b023601ac05294a11d2a030c0bb807f023600ec092812f2712396c70f8c6b05da40fc2cc4177802600ec08d806b039652840bb818d9cb6387c63581ed0bda) (q (ReplayFast.packedGroup 6 0x3c0978f1c801f0a24072805f035206ac007839900660f1c0298bdf236200547fd805d0ebe1d8432088690a0e033c3f287f1107a210c1b89237106a20541f983f50a4210940db808680bf003c1e38289009200cc1cc82d115b6017c949812b0ea61d443f28f4b0fde0dc47a7838b246e0fcc0f885070532151200fc01f0086003c1e3828900a605dc774803307322b6c092812723de37f20bbc3d1003e003c029835f2942066c7668dfd05ae0a8c74040e5803e010c0c8401f801e0f1c144804900a6007c072810901a242bca338177035e3ba4104815387460ef453d804507a213e4813855b078e0d8c02980612466075c0be82810cf207f4198936d087604948d8844d0ebe1d8c5b6878d02a6281a0bbc00f05120124072802f01a2007c029805b0ea23d2c8798e7b001e0a2407290af078e0124a3380d1005e016c3a88f4b236205dc092805307a213e49fa84b9090606fc2708397050229ec0228ee903af00fc1be81d7246506fe1e884f909061322072c0531b35007e00f800f0512014c25b846909d604bc18c8093267e0a1c3b185050f1a4a7c07281371a6e0b5c1868897037e07f455340e585120c6402984eb025e4cfc3b1878d253e35ac3b08755096e003ca448d531a8a1e447b2828e803f014c6cd800f0512042406883ed0f0e3d2c1568f4e801f014c0078f1d0512003c07281f3050e007c024805306324a940ea8d9f1b06107407c810b079e0e846b582a98722005ca34428780a63c9418c8da283e7003c0298f1d0076007c07282890092014c1e584eb025e4cfc3b1878d253e07cc1a681d501f201ac0e58ecd0512012402991b729423a141b48e4083e73cb48db8ece803f0394144804900a607cc1e783a1050e0aa4419932d003e20641f891251d110aa6072800f00a63c942fa8e7a803f00ec1d083cf051201240298833254a4cb420e87870722007c744812f03aa500c07c9052850f07cc1d0800f05120124029828707e248cc14783f71b2a20cc6a9428783e60e841e780e5001e0a24029828706324cb46d1881922490a1e6ca80591e490396007828701c90a3e0298d7706323b92143c0531e3a0a24029804910663a020f9c00f051201240298efd106639a2072c00f0512014c0728efd1e0a13ac0978319267e360c3b191b70f1a4a7c76140e580a607ca007c053001e03940bc81f386a63c9a072c4f900a6039414f84311e010396007805301ca10c47848f051bca0a1c23780ff024e3b0c16c91b70f120c0c6c1877d1ff903960298dfd051e0d3427784f907a212dc029846f01fe049c14382d9038a1e240f681f320761df416e83ad01ca0aa403e87d10f9e204444784230d9a2cec58b82811f690a3e0298f2a801f014c007828e853f0f4425c84830efe0a0426d428f8af213e42f594351e01003e029800f1e0213e4029848b053d003e14787a50efa014c23780ff024e039400782ad233e3a02147c2890ebe0a3c093925b055b014c11d42ab8372284a147c75f09f20a24029848b051e496c824829fa86a011402a8dfc851f1b8425b8053024a1184780428980a63252143c4ef021611bc09383ab0f120c0c81d887a850b0124268421983560862140c4810ce60462132c0d104c909f67ad800084ef00fc1f442738bb60d1c57841ff88d612a202ac48309f20f441d08431258e07fc26d813300a909a620e923684cf13bc2ac42138fca0d8c0198399048e0e2c91b877704260dc428380cf0675002e134800b079a099c134c46f0aba0f342988333000e1e14a2042678022453212bc1ed090647bc8ad8125053e15ec039407580fe043c03a424787320dca07bc3cd03ee15a43ae91c5054603da105c04903ea4aaa02ac60700aa082a122c3a1255d08fe0218d4a80ab0e841ff805507a22d1421884f9288a136c19e86db282a451480f40278862009a11dc44704d908ae1e884f904fe08aa11ac34d1dd508ce6de8d5708323a42117ceb70086359a115d3ef0c1d0846234934e84170e841ff8017255e10c41e78b450c0a07fca0a88671f2e2c22104c4b91bf9080e1e68ea31d6604bc26741ffa2fe0e420fcc4ed0c1907ae29f80470dfd07a61d18a7a831b0e8c0c641d78a1a43aa0eac2c7227a44d20e1c1d5223507062f482568377190415541b78abe158490441538416054a0d9d2af07fe41341ea41af80a63c720cfc3610665064e0298e808323014c774418da68611dc205837b06f245a43178413034505e60298f0082ef014c6fe416b80a631920b4c0531931059e79085db1e45056e15c82a30bbe27da076c689164103163b587a52332026a061c5d9292a4e749eb409f8bb252541a2939e81270f2c09780ed267d016608480d105e1014e02c83d90026027c1d18043005213e453d86e30baa011402992330aae09ec20184110126092482d90830232119c91983f1018a056c0618c7b1bc644e46c040c382ce049c07f82e71cd631fc0f681d10ac6030a0b3cde70bea36ca0adcd59086a3142062c5570a2a48cc1f883c7018a04b40ad812701fe180418182d91b41056e6128dab0f2236ea096cd6118b20e9c6e340c5878e0d8c06291b51b72049c30082e71aa9031675984ef0d0a126440c8f4b290e371204fc0130746016453d804509f2010c0298e192466100c2088093013e35ec6ee83a718e9027e0098059074629ec91984110806) (ReplayFast.packedGroup 6 0x7d41e6811b294201ac0e5902f1b5a095c70540158032005c00a8eb309de003c1e6801b08de03fc093800b060631647a88d608037122c00a809309f2005c1e88eb309de003c1e6805303fa006c60b8dc71b5e012434281f7128a01c457f875f00fe469423381a2803700642458015012613e400b801f07a23acc277800f079a014c25c8483053e0454218924f00f61384092806f0ec61e3403f801b067e3f640ab825b052e0424225850880ff14ac0be85768037014c00a809309f20a7c2458017003e045403d8eb309de006c191407b89b24624079401b8126014c00a84f9053e10c4927848b002e007c08a80191d6613bc00783cd088a09340548313062201bc0e591890ebe2a048048109283e358200cc48b002a024c27c8017003e3acc277800f00a600ec08d94a100d6006400d829f23de01fc08880ef09b20bd41768323088a02ba00dcc171b8e36941428dae8033014c2458015012613e400b801f03fa046c75984ef001e03fc00594c91485005e04984f907a2005475984ef091609fc00b856b236e3a3412983590d122c8487286b90c4e2c2474e82071b89005e00b809307a209fc2bc84f9002a3acc2778ba300a6122c00c8e8d04a60d64091868909720154590856f0b2616542c88b950d7215440fe8b1915c20dac585861116362bbc0b783568033005c04983d104fe13e45d18115049200641d1855700ba14ca00cc017022a003c1e680191aae30046938361009201ea00cc0151d66003c1e68dc505fa519c0248c4e802f024c27c8015003646dc0f39345002e006200dceb309de3a3412983590216297a00cc09314f60e5c62b8e95231a357a00bc3e100a607f4049912303720f4413f84f9002a3acc2778ba30136006400b801b010e4c141ff84b909060a7c09984d90ade1644813842b0aa2183c0d293650cb209b4192409b9d6613bc035946906b2166c746825301d9021e049801700760ffc74a924f002a3acc00783cd06c2371417e807b8a6215a46a4407581a2026a02fd1b71d9100560498053002a04ac74a8043074607a42ab92330baa18d41f880751d5e315c6af8dc501a200bc25c84132912393c136805e80eb010c00780dd001604b202fc10d1d19005600a81591746003c029848b1d5e3a7402a800b1b89005602b800f002a3abc62b8399231a357c005803b1b8a01d429e4015802a17bc1cb836107a2003c1e68c5700664634a1f8d5f236e15ac7468dc508de03dc7274015801e0f34245805f01260f440a08361010e014475785ef072e2e9462b8ba1006646346af91b70ad63a34a588dc508de049c29880d5229a055491680150ace1594150807b00fa034c1fa83a8810f05041b0809300be2e8c00783cd00a6122c0ac8c591d3e012402a8dc7010e14c20acc3531d390506049805f1d5e04ae2f783a31d29017e02f809380ae3aaa02fc05f0ece003c282800b1746003c1e680530916315c8008fe9024a07dc9fa8093025636ba049cdaf07a22e8c25c848323de4db4140805d1abe42bc74a405f8a0a1fb402f80931b8a315c1e880530282056474a8033215e091c6af819b237d05661e88483204e12e45d1805300860e8c0eb8d5f24660a045f080d103fa08ec21d8a048283122c5d1812b80aa3a72049c00b001d017e02b800f00be04dc6e1846f024e23bc199405f9046015c007805300be357408480931d260e8c91983f10e8a3b2408a81fd1c9a07dc521409390461fb41fb93470e8a3844039d4891d91017e02b800f008600ec0878e9300d60d8404e84670665015e00783cd00a612dc23484eb025e04ac0a08eb30a0a024c039876700ae0ccc4a280e511dd015e02f800f079a04bc04980730ece04ac0308c59063235840218e9700ae021e2b48e5080bf003c1e6812f012601cc3b1882908d213ac26686c10f1a1d7c81d812b02823acc0ac80f90216042474691b703ce021c9a2805e82b317a428284eb02ae0cfc0e4873c8127003c0fb812b08d20f340308c3b0632024c99f8d490b621d9c02180571c8d0506095812f08d2003c1e686c30422024c4168767091e4762095c05303fa003c22783cd025e38a43b18829042204ac767878d0ebe1e943b381f509d611a425b814107c605dc0ab80f902124acc0d4833302b246dc6a391a11aa906a64718427127505de007844f079a04bc714876310520844767875f0f4a07d425b81a902ee25342ec821502b2079c48d41a9a912078409b8a9b042a2aa20bbc00f025e38a43b3846906660f343b1882904221d7c3d2815902ee30e48d08c4c82ef003c2278ecf03ce46dc2758469079a018418c8d4709ee052c9034159801e390c8d08e868283003c22783cd025e38a43b18829042204ac767876703ea13ac23484b7154e251409b94b91fb20ccc08a948915de290c0a58a0528564d548db81b51936390c0d58ac2825711a4275800f079a04bc7148763105213343b3844f03ea12dc029850503fa2a9c4a28137066604ac0a08afb0bd251fca4481b9080e2b0a0a0c5050baa085c2d59435158606f457c412b825e003c0fa84eb0a0a014c0fe894508d20f347148763105213343c683b3083a1d7c030815915de033409585a915f504ae28283e10e62118a072c33923520802043c00f180235242b4808680bf313c18c8d5680bb0e8c0eb401f88920502007c00f00a63ac2007c053003e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b140e780de8083000c883805d1db200cc5e5805521721d843aa8049002651dc89181e5007a0f4413f806f1e2a0d4c71e8ef50a6e0e5c3bb82c122a644a406681a71b1244cc05180410c1d01be85c87610eaa1d9442a87b3009207d41e6912301f2000c2ed834d043a01bc6c48e6f01a244a42b4877709a60e5c53b8ef480df000c8db8ec5039e39ba02ec05521721d8c3c687650f6607d4009912301f2000c27384f90a0a0f8c1ef805d1e1e176c1a681fd15e640b410f405d8092000c09781d5228240d40688ecf00af46dc6c740558026011e0018f1280270674009401b8036000c029804717463a9c74f92cb010a014476580b91d59011e02a80471d95015600192cb1e21011e0018f11008e014c00d834500aa30946f18e011b760124a1b83cd039e17541494055803613fc15c8053022e4eac23e84c123f244b41f8807700a231ec6c08f050f3620bc85c405186920f3c1d08b44808f037415c80530006011c7388f17073e073c1e68569298e038a023c0530842037402981fd068a011c9e984c6808f03741a284c7039e31244408d508037324c00d80031e223fe41bd8d991dce0e641f7401b9e36000c788837b25963b9c76583bb1b32029405c40178bb61d8c414876510aa0f3436184ed025e516485440159f9a0612007c3990991002e27681308007000c02b8c8b0006015c5e68015001e005c79b87610fe21d543af83cd001636440218ee1042639da005c003002e002c00a8057001e034485784f7059a3b82001c00309f2005400780171e6e1d843f887550ebe1f941c0800b0036011c124805500a200cc1cc8247246e1ddc8a984fb06e2145420e80cd034e07940c283f1235501561e8803f074605fc13b4051801e07d477582351baa13bc0e240478036000c1e8800b04fe13e400a800f002e3cdc3b1878d0ec21fc402881f500a612e4241829f0ad6156c813841d246e0e241cb8a7b0baa0114955805d0d823bac6b984e109de116200dc00307a2002c13f84f9002a003c00b8f370eca21543af87e50f4a40ec1b1857903ea0f34029806116b62d7c5ae8c9709de0d342ed81c5184612e414f856b0ade01742158c0b0c1e311c636810901d2419430891a103fd000e1e88015001e005c79b87610fe21d7c3f2877d00a2002c02b83cd091617bc1cb83a3071248f42a0801b16b631b487c8c0b0ad646dc6118c63296211bc8a682d709ae0a94960800306760dc200dc017002a003c00585ef072e0e8c1e88f370ec21fc43aa875f00a2015c1e69129003615ac6b98d4f16ee084a00dc017002a003c00585ef072e0e8c79b87610fe21d543af8057079a006c5c38dd5042636e200dc00b002e005400793c90002448c07c8f370ec21d5402891290fe248f42a18389079a06ec3af877d00ae11bc8a6934b05ae5014960807d01a6109440b87cb05420a9c72a91b71a9d005e005800f079a006c1e880170bde0d4c1cb83a318f23b4c0248361231a35fc732856b0ad214c46f0401780360054007804718f2325c2ed8016808f003c00a81f521721d943d98855008e3c0c277834d0bb6071410f8b8b1bc206ac0c78054808f006c27c800f002a07d41e6805308620914a1a829f0a7e17549c68e8304ce36e200dc00b001e00540fa80571df60d4c6458f1f217213bc1a685db0ebe1d9473b81c50f4a1ecc8d093d71be601cc000401789f2003c00a81f5079a014c1d08431048a0ffc14f853f008e3dac3b28855271a31341338c148017005400b800b003601c4282806e80e3005c0058e7f002e002c00d80151926003c85c87610fe22f6c28280711d960d143aa87650f661d7c02b83cd279a084c2ea81e91dcd01c6649806f00e237ec25c94890ab6000411e8e7e80e3012400783cd024e519c8a68d9900ee010c01d811b011a3b9a037c00f192642e43b28855079a3bfca1a82450baa14fc9c68e7e8037005c00580571e35006601d810f013a01aa005c01500ae003c0058019003637cc007801508a6015c00c801b1d92432400fd4890001006e007855d0bb2082c36080970a7e4324229850507a2091400d848309b6107400f805580025224760401f89720f4400790b90ec21fc43aa8049246e00040cd94891ad2083475c80d1005e054c02d401b801e002c2298dcd001e432400585d90036000401e81e1075e36e200dc00f012e14fc122800b1bc10066007801500160064611800f08a6318c029848b28ca522402a81128033003c00a800b0bb2114c02b83cd1d9237cca448c451866074423a84d103d60ee200bc01500ae005c00c810100ae003c00a84531d92002c864801b1bf2522471c401b802a003c85c87610fe21d543b2882b0f661d7c8048097219217640fa8057069a1614386821f0a0e18540d6865310da21d441d8f87106e4a5c2918343246e1ddc23580bd0849006600b800f002a07d402b80531e46059c277834d038a37d464690b90eca1d8c3d9878d1716087c0e581ab1c6a00f403580f9021e0fb40688d92802f005427c801b14f650d400b8c93072e003c029804921721d843b187550fe21e34a2a80191bf603fc09382d91e5100661cb84f9053e107421b8443071217246c04017803629ec1cb84f9286a0f44007801508a6002c1fc801918f242e49e487650ec21ecc3aa801728aa35fa00dc0530bd500662458ecf09de05b200bc03b001e) (ReplayFast.packedGroup 6 0x7400b83b705c2010402e83b50036093c70c86a706b2094c02b83d1079e3b240ec806d181235f46b88399279101b60838237149601a456c405f8016059402383dd003a005c1db82e1008201741da801b049e3864353835904a60f6c1e883cf00a6017c7728efd1d92323c6ca839904a1017e02383b5003a006c70c801700820f7402e86a7079e014c02f8da3193a3bc41dd8f0880bf04bc0058165008e0f7400e8017076e0b84020805d076a006c12786a706b2094c02b805307a23f1c276806d16164b54a5c80e514be50ac5778a0d03da023c6a94057808e0f7400e8017076e0b841da805706b20104759805307a201747e3831f0d5a094c03f811700be52e47a9407f80a6011c1e88017003a01041ee805d1f8e0edc170835904a63acc09b84f100db2ac455686f1155d017e2578451015208c44fe814d0b0101761da84bf0961015e3538b8f00d24d22023c0530082007400b80471746015c02f84770492090c02e405f808e315c00b801d0082015c09b805f07c20e5c023800b006201b46af82291d55017e02380531d62005c00e8041008e2e8c02980571c7a017402f407d877a15bc2b885912821017623b824900ba070c08c405f802e01040238e3d1d66007402b805306ea3aac09b92a880af0a540e34047808e0a2402380570742311c0058569047a31e202bc04700a6010400e8017001638f41f2804500ae15a411e8c9718f2004c0428c8a80af311c023c041003a005c0058165009206ac023819327923dac0fa84f7072e1d9471e83e50f6606e42ea821f0296094c0a881211469011e00581ab00a601040b281ed039a16640fe81b915862aec0a680691459010627f801d803a000c641401d80a6010400580310006017c00e83970452362200ec05f00ae010499f876310521e3409784b7008e007400b80031ab601fc759807d09da041417483cf040603e4746841d055101f6001807c80ff000c00b8047003a010402b805f1ab60d4c03ece9107763a6a02fc057008204bc0238049002e002c00191b71d1a0cbc725405780824cfc3b287b30ebe1e9402380170016000c0fa84f72792004c8d0821901a2015c8db8d4a80af08bc767839906a63afa020c047002e002c001804100de06ac0fa84f7217203443b287b30432015c02f8d8680af17bc53d85d5043e0d3402b825280df000c75240418016000c1cb93c91d49007600b800b000600fc00e804109ee4f2406680d1072e48cc1be86350a4a010c2018d8716ea08aa020c01700062e8c5ce8ea307460f4413b401d8016059400193f700924cfc3b0875502e6034400e80431ab50076024800b02ca000c9fb933f0ec21d540b980d10ebe1e948d0823e802f002c0018053002e3a9c78b8c8521721d7c3d28224802f324c7578017074201447d694370baa014c005801d07363c8200ec0531e4e012400580171d5e06ac028933f0ec21d540b987650f6604bc1d08fad026e50dc2ea84ff03ea0a0c10f8121067e16ea00bc01718b2005c00e816900163cdc11c875e803b31ec00bc0171d5d006e08e8f9e802f38640298f2700164f242398ee6802b09c412f80db27dd004ea3c81f5002d002e000803d0036079489194770026010496584ff23e64b2402a835900e6005400e8071001601ea00ec07d1699002e02086ad002a0794a3b807300aa004c01e91f325964b243078c6300ba00746008c5518b63acc0058c16803b004c02081e528ee015403986ad0c1e017489192cb09fe00f400a8c6306b24b2400e806f0ba1017614e847e803b448c25192cb06b2004c01e81e503fa4b242cb801d07a24b5454285d1063e217c7e88183015605740978c8f066a311200ac1e528ee010403992cb00aa0d64009803d23e613fc964912301f2012402e80151d9e2eb4038807b094601bc00e83d103aa3b2203dcfdd05363f7494d84b280e7180c30485fb0c0e01ca00ac04125960794a3b805506b213fc01e91f300264b24891807d00e201ec01e81e50026010427f9123259647cc964947700aa0d6403e80711fba005408184ac802b51dc020803d03ca004c27f9123259647cc964805506b201f40388fdd00ba07f4356860f002a2a448b2824b08ca117c12c828d20060f8421586db01560c7c0978f1e802b51dc020803d03ca004c27f9123259647cc964805506b201f40388fdd09461ab4307808300fe096400a885b01b600741ed84648107020c217407f83ca51dc020805500261b6c01e9123259647cc964805d06b207f409a92c300fe3f4406381830b2e0574055812f024e37dc6fc83351b6d01fe02081e522464b2c27f91f3007a4b24009947700aa0d6403e80711fba0ad402e81fd00fe11941f0831f1bfe0d640fe823b15da3a0a03fcfdf030a165c18f8b33015501f6325827104be09ac2fc86030c8a092c06d82b708be12ac161405d80aa0d6427f8e8d00ba2d9c5c18249017e2e7a02ec07100ba01ee30485fb00e715c434d91e9030101c616081630a4e14dc2a6818b030d017602a8eb309fe3f7402e84b300df3f7402a84ff0d5a128c063860f00de0f741a7406f8b420c7c14e850e80bb13fc296909f095a00741e88d5f1b8a02fc755405589fe1a9c2f481c10b4652cc1b384008083000c75280031906012402a81f5220e448c07c81e500063b640208f0b03aa3c541a98ef51cde0eec6c491b7061e)) (q (ReplayFast.packedGroup 6 0x4c021857900063874a50854e8057004c00e8017011212dc0058053000604748f9840f083213fc00d812f03964cfc09b84b508ce1d7c33f9009005617640fa90c9012e0e1c2c6850703fa2a941fd8621266e201a015c013003a005c99f875f0f4a47cc0e580430016014c015802d1c4a17b4730402d8026006c233840f023a13fc25a84b7083204dc09791f3002e0f2c005805306c2022c016838d0602019c744402d8056004c207811d09fe12d401d80530b1e01dc76680130832014c6fe801d01fa49b2015c0130036119c20c812f0086005c1e5800b00a64b2c015836101163a02015c01700a6376475d80eb1cc1005e00e801301120f2c00580530006010c01591f3025e072c99287631052005c1198e99277e1574759838d1d1a039c7234017802600ac097801d264a1d9c00d846700a6005c758402b8026010c00e8049079612dc0058053000601847548e910aba0d8499f875f23921fdc6e084670031007600e80130796002c0298061008600ac08e841923e613fc20781cb18b6305c627855d06c24724902924f0baa50da015c06f003b004c0218c6d003a014c001802b1e260074015800b06c2004c09783cb00a6006c233808b189500ae005836100260f2c030855d0bb200ac08e91f309fe103c0e592048057002c001840d08e2307a00ec013096e002c0298003083200642338c87081a31a2009c02b006e3864636802b1c3200dc74a801d006e004c015802d0996015c75c40419c323ba201bc05300823ac4015802d0026132c0208e8d00a2007401b850323f20fc4005855d0106011c7078c51007a4b2472481cb267e034408381f7018a1d7a023c041003a0eec62b4041805600b402880130a06130433f84cb001601042ec805d015a01fc0e580470481017601580130a0600b48fc83f10016098c2ec84c10cfe132c03f81cb03ba4b2401e8e16808300ac01680510081015e1a281070125010600e805302f20eec64a402d805a00ac70c800b00a604bc02080571836309c17b805d18264b2c60c40578056386400e800b00a615e4024802f267e03443b287610f661d5402d81ab00ae369c6ec92cb03ea154a02bc01d005e0124068933f0ec21d5402d81ab0056002c0298dfd0002013c9658dcc80833714016c02b1c3200741e5800b00a600b40208c5b189e157402f4041803a015c0fa804080af0074016805305220102016c01d00f203ec9364017833e002a009c00b011e15740168361005600741e58053025e43bc04d85d903ea004ca3c8017081a1d9417b92cb08ce21546d6889b00a213fc0fe8056813700ac27f809b1d6613b404786c3025e00ac25b8053013a13047e385d7150652e47ec942b1646052c508409d9d66002c01683cb003a023c2ae836121de04bc25b8053026e305c2eb83bb0db2515c33a93271b7d026e047802b02420d6427f809c811f00b40478eb309da014c015801d18b6012406883bb22823a8407d80511b91023e04d802d003a002c02980a304a6023c10285dd186e08b40b540a3813600b4015801d0016014c09080a309fe47e41f8830501a208142de40a3805a00ac00e84b7026e02ac27f80a28157002c0298e45193a380c28e81ab07cd028e0978053040a13b461380fb1445026e01592cb06b2007425b812f04a6026c7598e8d09fe13b40838aad25aa297a04dc12f00564b2c00e800b00a6023c10285dd21c6312a047c01d00a63b3c0838093193900b6016802b09fe3864047809b25960d6404ec4b70016014c12980171d663a34361868709da2c8c7e38b20802f04bc1e5800b002e004c5c0409b9c4e004c706402d805638640c8800b005a43240098c72805b00ac70c801d07963acc0fc812f1b7a00b47234017841e005a047c02b003a38640298e9918e208147784087801614741b08061240a0fc42c387e706ed00ae0018ea50056007400580030bb251e40fa876500821ecc838808f010e4324046c08d0001023e0018ec48057007402980031d52026c047802a8137000c0298ea9003a3b1c0838345190e024e09780d11c424cfa047d489011d00ae6f7802b0081023e0298003190e03442e0408da91237aa043c01d0016000c629947903ea1d7c02087a5183e522461890b518850176005834500b9020e8fc84c107e219fc0ef407f80164f441a8884480bf0d848774057896e002c0298579098a12ec57b8aa715f6032c1ee84bd0865010603c841a803b357c02b8041003a4cfc1a2834d0ebe1f9402f834500fe4b2c6b4407f80164324000405f8016014c6b58da31c3213fc96581210d5635dc9ba8d4480af014c60780410026304470c801d068a01040058c051806017c206401d803a0102023c03d25910076029801d25960dec02380571b35011e0238d5680af357c03f801d9c3200046b9800b00a6015c6b181db0039015e6af800b03b6015a023c3cb0016014c6bb8d6503ba011a03fc03d2596015c0058053039607749648d6b1a5211c4206405f88ce04fa02ec1dd00af002c2ec8b8b06a21eba023c12f002d01060018d88803b303c0058053079604bc00b80031b1a06ac99f90c30eca360c3d993af286d005e00581f52925002e0058165002e00740208047076a0edc1ee82e100ba1a9c02b825306b2006c127805f03ea01fca3c80130eca3b3c3d981d9043201b4608407f80be002c0b2804707ba) (ReplayFast.packedGroup 6 0x7f40dc91c7088e028c00081cd15750086883805c803f003c00f81e7014607bc8d08f7500be026405f401f83ca0002006c1ef014500260038138800b00340b2800f0162076c2bc801f1eb221147ba91a100ce15e40068165001e02c400f80090009007e28a855702b100260d5803103b617648e68f58800b003c00681db009606ac04f8031003e05940dc80b10bb215742bc80212466155c1f885151eb22114424884b109e21443aa87931ee21ed480d800502ea0884004815f06960d0402d8151019e128424d92fb074a1edc2db87c2804305641ae811e803f003c00681650372076c2ec804b0aba15e4084801f02b20d7485e80af0356047a00fc00d009604240b2800f0162076c919855707e214547ac884510923dd43aa876d2342019c00ec035035603448dd801c801b003c061800d003e000402f805d020200cc1b092b301f252840f0803d0bb2012c2ae85a708de009c0688147070a0fdc99c90af231a145403187710ed21db41cb83c10f663d2440e90dd093e05242c1807f044209e40104027a9420332006c117001e176400680b101aa155c28a80dd03a207bc7ab884f0f6a471c10d400d8096522495994a101f2009c20b90e7103220747a4800d0eda455c082801d0255009e00985d90096169c080846f266a009c28a807f06c60f148da80a2822f003c061c04b0146030c05f406ba36602aa025c00b0096045c090800f0bb202fc08093d50145012e007804b00d6072c2ec84ff0b4e000496580bf03fa028c223834502da4f5422a8a450202130c1ac406b80d600f4000416da7ae1ec480487a505964f42077d2cb01de041c07e809b27560442058c39702d9012e025816f190604fc2ec80b101d505be70c80ad015e176470c80b101d9012e1b6836102ca15742d3800b09fe017c00785d904c6012c9c883f1072e0e6442291f900fe04040d983c9002505b61d1804b84fa0172008c04b05a10036008800d22cd05ae9ca80408273074c96e408582720212031c06308de1dcc89b40998f5e086204ac237020e00d40ec81ab01a2001c04a81710ede00243ab805a800f03443ca87970ede1d6404c800702e505a6275918b02520c9a0b3c5df149d000e001843882bb000c18a415980062b8a0abc003199105560018bfa82a7000c65f414b8006343a0a0c00319ed04fe0018cf0826b000c5f74133800632ca098c003195d04be0018ca8825b000c655412b8006327a093c003194504960018ca48237000c6804115800632ea089c003197904460018cb6821f000c663410d800632e2082c00317d1040e0018cb48203000c66140ff8006330207bc00316c903ce0018cfc81df000c67040ed8006338a075c00319cd03a60018ca681cf000c66640e580062fd2071c00317e1037e0018cd081bb000c66540db8006333a06ac00317d5034e0018cc4819b000c65640cb800632c2063c00319f103160018d16817f000c67f40bd800633ea05cc0031a1502be0018bf2815b000c67640ab8006337a051c00319d502760018ce48137000c6504097800633ca049c00319d1023e0018bf6811b000c682408b8006344a043c0031a39020e0018cee80ff000c686407580063442037c00317cd019e0018bec80c3000c690405f80062fe202ec0031a0d015e0018cdc80a7000c66d404f8006334a024c00319a9011e0018d24808b000c68140418006335a01bc00316c100b60018b6280570b7c874401d805e01d200cc0031a45005e0018d1e8027000c68d400f800633d2005cd150007005c00780130016014c0018223003200740248f131ed63c2c2ae809704160e1c3b084f907a214fc36084670fe2091426d82691de9007600180171905006600b80031906005c02980031e26003c85c87650f66002c86481f50006014c00b82231db2010c6c483a720e2023476240179c32007400c8eb9002e11dc005802b001e176401690c90092386400c83cd02424b2c9758e27069a0bec702402d802e002c0298e19003a00640078b4f010a102200ec01d003200ac00b800f0016014c70c8b4f010a089c633401d801e00ac0fa801d001500660158019002e002c007802b0bb215741e684f3005a00040ed90c91eb645ac0438397108a045c0908f4b1f5a3cdc62f402d802e002c1e8800f005617642ae847709e64b2c01690b9012e082c3b0853f0d821fc412284db083a48dc760402da596318a015c0530082005c0298ff9051200b402280850016004c029802a805b002c0098053286e00ae78081951b35005e0098053002e323c00b800f0026002c1e6855d0bb2386427f802b1d9204849658c3318d6076c043402b9c32005c0098c6b0033003c027800a802f003c00c81f50016004c00b8ec9003b17649b890b88033004c0d74017801e004c00580532596005c71b8e19006206ac772851d06aa39ea00bd2cb0242003c009800b0bb242e4864875f2012386427f8e1f070e119c258867f27b2381a007c00f00263aaa007c06f002e00641e8847709e63fe462b800f1abd00660378e191d29005e5d1806f00a6021474e40138026005c1e5800b00a6000c021802b003a3b741b0812f0032022c7394019803a00ac00984b700a6000c2338471003237ba00ec02b0026007400b8049096e002c001855d005a0d841c391c908ce00646f5402d802e007485c87650f66002c86481f50056))) (q (q (ReplayFast.packedGroup 6 0x442010c12720e6043200ac01501d20e8c014810901a201d4001923302960fc41788082803f001c0054015800e002c0068029246a0fc41e1836308d2005400181411d66049c084919500d6206200ac0290032000c00b846907860d8c34285dd087a028a003ce19019a000c02e80070916017c00f83a100a2008400a80608043503c007801302020b9400c401f80be001c00f80d1005a01fc07b80130eee12743a9826f0201007e030848b002b012c00b4007800e063402e400788ee0f4408c800d0ae609ec27a801500be000c81380cd005a005c00780a301a2430c3bb80010ea64b2c3eb828b000e02fc080867f03f50056016808500fd00360308003000a005a004c003002d001e27f9410800700dc0038003017d001e00a83d30ada04640048485090e071c01b85e524a248d4003920f0b3e45e403491d4800f00a487240038006041c00a83d30ada04640048485090e071c0a280370112003400380e7026a057404b813f015a03449ca83f70181001e00a83d30ada00240e38003003e0394024802f035608dc003813901d5007e1a28003020e00542b68009028a007c06a804101be05ac06884eb1f55007e0018035046e007c05781ab000e04e4076401f80060fdc04a805e801300dc00a856d000600840bd801f0012038c07980230179007e00a85e503d10026001801507a600dc01080890ada05ec0919123004e041c11b8009020a04d403380e500f20d140ec82a300550026001801507a600dc01080890ada05ec0919123004e08dc01a801f021a04440d58008803f000c083801507a600dc01080890ada05ec09181192246009c23382550ed23d2482782a3015603ac0d5801e804f022406a810301ce036c06e80d101f60d140ad906902cd008601b80150bca000c04480270042448c28a911700620354081804101ce036c068825c806304dc0448031020e08dc50b803d13ea129a01ed0691496094c0a48505149900c609b8e8d01c6045476481ab01a203ec09483fd03c608545134027806e0054001808904c2048a010c037002a0f4c2b681190bca03247b68fa7026e000c034802101aa040c02080e701b603ec0184021802a00dc2b685e50b3e4cd47b683d3017604640648003011200840e58137007a3a3407181151d9202f407d8027025203cc13a813a807b08dc08381cb00d201b450b82530292141493d4037807a013400a85e50ada0b840018099006d00f600a85e503ce483c3578f6d07a615b408c9251028a4ffc882850b0b9900de00a85e503ce483c34e8f6d0ada0b841e9811924a200f401b80450a66428401f403d802a179401e81e900b900f602680150bca079c907869d0ada0b841e981190006428401e803f802a079c7b69245007e45b42f1404d802a079c7b685150bca483c34e867f0ada0b8492283d30232119c928800301ca51bc08482ef015e00fc29982d50762178a01ec11302d20232013c10907ee4e5440e87550eda0072011c087231900862f2856d03ce079412791170b3d000e010801507a615b408c85e524a2000c0bd827f032e11fc097803702a603940b091b7009203cc09f81ab068a03ac15185e507a6065c195804d0372009c5624003804200541e985e5000604b4045808f236e02441308ec901fe448c02b80930656008c0dc931c80430054001848b004204b404880810042000c021812c8043017c007801507a609fc2b6847f001a471c00f8021017d007e2f283d304fe15b423f800d0372065c026811905720d14085832b003e0764013831d157d009e2f283d30ada0d640d08715016a496200fc10301ba073c1518316801b0f4c2b685e524a251dc0b04003801a007c00180b90086032a001c01f096e03348db80910086000c0578081091600f48f9401f803e009c2f283d30ada12dc02a812f04c2071c170912300de04ac09b8125024e0cac07e803080ab46dc02a80e3236e024403184b7026e17941e9856d026a0394216834504c2286c27f840f017612d2031c0e301fa041202ad1b700aa00f405f8057812203f40804055896e024409b91b70bca0f4c2b6920f23e604fc0798153068a04a405d80eb039e2a7201ec4b7012204dc8db81e5007a03cc06d8e8d022a09840d58129055500f62f283d3236e024419584b7026e00f408680ab027e04a41518261143100f603483450bca0f4c8db80910656079425b81370ada00c40a98103035613fc20781b9096a02ec5184031868a04a450d8a1927c60a8c50981ab01b9009e25b800d018a032c8f991b7014a04740f2811b018e04dc087805702aa0d1407e81290356286c9f18a12804346dc066401f819a122c1b684b7002a0244040401580c2003600a800d0002017c00780150b4e07f400f80a3035607340dc8aba802b007c0078015061e47cc8db85a7088e169c0fe80bf0016040401880a2802b51dc01e9123003e169c0fe800f00f60084091807300aa13fc1ac806307c20f7400a807100fa009a010d2cb00f6017c01080cd0133021c8c6800a810f0e5c1cc807f001604041e783851c7a13bc00c400d801a003a03dc00f003e017c89194890b4e07f403d9069017e0334051844704c901ee2d381fd017e028c22381cf068a2b52031c5a7003202fc223827280b704cc0ab8169010d00c60e780e105460f042ef8ad2804f424c03d402180be0084007801f0b4e) (ReplayFast.packedGroup 4 0x47485581b1083204dc8f984b5002a0074a0783970bce19fc0e591f5007602ec010801f01b214548d393ed06e602dc2b187e300ee024c08880ef21d9007e00380d70036179c929802d09fe103c08e84b50d46427c0b1940f074247d401d91f327b6152c00f80a10311008611880a90b0205340a789fc803f3dec3c0947a803b001c08e91f5215612d401d91f300060ca43e286b70c6602cc012801d03123dec7e68fd7033242242e9401d80be05640dc91c7146e2b3c0a78ac8802b017c003800329420d740ac81b9238e2a5c51b8143159d001e003800b00be007400a80cd03d2017453d839723190076066800f0212017c068800d0bca179c2ea80170032028c34283ed10fe4f6200ac01500ba007400f800d002603340108023072e465a011c00302960fdc80a808300ea1a142ee91251042138c9ec809c8043017c1cc9196803b0e8400f800d002a000c80a805f00ba003c066801700320fdc02c40158026001c005800d00be00b400a8029073a000c91983f10042011c09881410212034483983ed01a61e243c580a70ed61d5400e8052804300a400383d300060e7491988470c6a14ac01081b9219a15241c9838f0876003c8e384eb15a2280434280d1026500861ce923307e200a4053805b224a208434284e3004217749ec809b20e6)) (q (ReplayFast.packedGroup 2 0xe5c28285e7286a017c003857909161eac03f8001294202fc05180650ac64cc400980f501e100160058009001e001c021805d000e0014030804309fe103c7fc801b023a42ac0d88419026e005400e940f07420e5c02f80030f56007c0ac91c70022013a00fc00700be00cc0028061008613fc2078ff90036) (q (ReplayFast.packedGroup 1 0xc00b800f0d0a1774277834d00021aec1ac813c8003001c0078003002e528400080a300be00e40d5843e80130024003804300ba003c002800d202a) (ReplayFast.packedGroup 0 0x2848b000e010c004805d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32004 : (runProg 6 (evenMask 217) (s32004,get4 s32004 0) p32004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h70 h72 h80 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u70 Z1935 70) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s32004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4945,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u108 Z2144 108),(R (R Z6752 u68 68) u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2934 121),Z7395,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1400 27),Z5176,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R Z6869 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3160,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3160,Z3160⟩⟩,⟨⟨Z677,Z4264,Z677,Z677⟩,⟨Z1541,Z5571,Z1541,Z1541⟩,⟨(R u108 Z2473 108),(R Z7126 u71 71),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3280,(R (R Z7792 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨Z927,Z4516,Z927,Z927⟩,⟨Z1765,Z6231,Z1765,Z1765⟩,⟨Z2768,Z7262,Z2768,Z2768⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1227 u8 8),Z5065,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2188,(R Z6774 u68 68),Z2188,Z2188⟩,⟨(R u57 Z2954 57),(R (R Z7527 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨Z1450,Z5216,Z1450,Z1450⟩,⟨(R Z2355 u38 38),(R (R Z7040 u71 71) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3195,(R Z7658 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u70 Z717 70),Z4324,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u27 Z1565 27),Z5736,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u52 52),(R (R (R Z7168 u52 52) u71 71) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3300,Z7846,Z3300,Z3300⟩⟩,⟨⟨(R u91 Z980 91),Z4580,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R (R Z6477 u52 52) u88 88) u116 116),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2802 u102 102),Z7291,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1350,Z5106,Z1350,Z1350⟩,⟨(R u108 Z2257 108),(R (R Z6809 u68 68) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7564,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4124,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1504,Z5321,Z1504,Z1504⟩,⟨Z2389,(R Z7063 u71 71),Z2389,Z2389⟩,⟨Z3211,(R (R Z7701 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z780 16),Z4388,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1614 16),Z5850,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2606,(R (R Z7211 u52 52) u116 116),Z2606,Z2606⟩,Z3316⟩,⟨⟨Z1063,Z4636,Z1063,Z1063⟩,⟨Z1958,(R (R Z6586 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2834,(R Z7337 u88 88),Z2834,Z2834⟩,Z3570⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3835,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1383 91),Z5142,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),(R Z6833 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),(R Z7595 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z637,Z4192,Z637,Z637⟩,⟨Z1524,Z5457,Z1524,Z1524⟩,⟨Z2432,(R (R Z7096 u71 71) u85 85),Z2432,Z2432⟩,⟨Z3264,(R (R Z7759 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z836 1),Z4448,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6146 u71 71),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2708 37),(R Z7235 u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3385⟩,⟨⟨(R u70 Z1138 70),Z4700,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R (R Z6694 u52 52) u116 116),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7366 u52 52) u116 116),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1205,Z4980,Z1205,Z1205⟩,⟨Z2150,(R Z6759 u68 68),Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u27 Z1404 27),Z5187,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R Z6873 u68 68),Z2325,Z2325⟩,⟨Z3174,(R Z7632 u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z684 16),Z4280,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1545,Z5599,Z1545,Z1545⟩,⟨(R u57 Z2493 57),(R Z7134 u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3284,Z7796,Z3284,Z3284⟩⟩,⟨⟨Z933,Z4532,Z933,Z933⟩,⟨Z1787,Z6364,Z1787,Z1787⟩,⟨(R Z2777 u38 38),(R (R Z7279 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5071,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2195 u44 44),(R Z6778 u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,⟨Z1469,Z5231,Z1469,Z1469⟩,⟨Z2371,(R Z7047 u71 71),Z2371,Z2371⟩,⟨Z3199,(R Z7676 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z728 16),Z4340,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1572 27),Z5749,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2577,Z7177,Z2577,Z2577⟩,⟨Z3304,(R (R Z7850 u52 52) u116 116),Z3304,Z3304⟩⟩,⟨⟨Z995,Z4588,Z995,Z995⟩,⟨(R u37 Z1881 37),Z6496,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2808,(R (R Z7316 u52 52) u116 116),Z2808,Z2808⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨(R u108 Z2261 108),(R (R Z6815 u68 68) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7569 u85 85) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4140,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1509,Z5367,Z1509,Z1509⟩,⟨Z2401,(R Z7067 u71 71),Z2401,Z2401⟩,⟨Z3234,(R (R Z7723 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z787 16),Z4400,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1622 16),(R (R Z5981 u68 68) u88 88),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2632,(R (R Z7215 u85 85) u88 88),Z2632,Z2632⟩,Z3326⟩,⟨⟨Z1068,Z4652,Z1068,Z1068⟩,⟨(R u37 Z1972 37),(R (R Z6658 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R Z7341 u88 88),Z2841,Z2841⟩,Z3578⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z3841,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u91 Z1388 91),Z5158,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),(R Z6842 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),(R Z7603 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z643,Z4216,Z643,Z643⟩,⟨Z1529,Z5488,Z1529,Z1529⟩,⟨Z2438,(R (R Z7102 u71 71) u85 85),Z2438,Z2438⟩,⟨Z3268,(R (R Z7764 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z894,Z4464,Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6192,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2716 37),(R (R Z7244 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3412⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z4716,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),(R (R Z6732 u68 68) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u104 Z2899 104),Z7383,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1212,Z5041,Z1212,Z1212⟩,⟨(R u108 Z2157 108),(R Z6763 u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2946,(R Z7507 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,⟨(R u91 Z1424 91),Z5192,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,(R Z6877 u68 68),Z2341,Z2341⟩,⟨Z3182,(R Z7646 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z703,Z4296,Z703,Z703⟩,⟨Z1549,Z5661,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R Z7144 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3292,(R (R Z7837 u52 52) u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,(R (R Z6388 u52 52) u116 116),Z1813,Z1813⟩,⟨Z2781,(R (R Z7283 u52 52) u116 116),Z2781,Z2781⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5077,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),(R Z6800 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),Z7556,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨(R Z1495 u85 85),Z5267,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2379 u102 102),(R Z7051 u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3203,(R (R (R Z7683 u52 52) u88 88) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z739,Z4356,Z739,Z739⟩,⟨(R u91 Z1586 91),Z5773,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z7183,Z2587,Z2587⟩,Z3308⟩,⟨⟨(R Z1013 u52 52),Z4604,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6552,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2821,(R Z7322 u85 85),Z2821,Z2821⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1368 27),Z5131,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2265 108),(R (R Z6820 u68 68) u88 88),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3074 u52 52),(R (R Z7575 u85 85) u88 88),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 Z576 16),Z4156,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1513,Z5401,Z1513,Z1513⟩,⟨Z2414,(R Z7085 u71 71),Z2414,Z2414⟩,⟨Z3240,Z7735,Z3240,Z3240⟩⟩,⟨⟨(R u16 Z796 16),Z4412,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1645,(R Z5992 u68 68),Z1645,Z1645⟩,⟨(R Z2641 u116 116),(R Z7224 u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3351⟩,⟨⟨Z1099,Z4668,Z1099,Z1099⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6676 u52 52) u116 116),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2856,Z7356,Z2856,Z2856⟩,Z3593⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1392 91),Z5163,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z6846 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),(R Z7620 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4228,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1533,Z5538,Z1533,Z1533⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z7112 u71 71) u88 88),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3272,Z7768,Z3272,Z3272⟩⟩,⟨⟨Z904,Z4480,Z904,Z904⟩,⟨(R Z1734 u38 38),Z6198,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2734 101),Z7252,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3418⟩,⟨⟨Z1154,Z4732,Z1154,Z1154⟩,⟨Z2117,(R (R Z6737 u68 68) u71 71),Z2117,Z2117⟩,⟨(R u57 Z2923 57),Z7387,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1222 u8 8),Z5061,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2162,(R Z6768 u68 68),Z2162,Z2162⟩,⟨(R u57 Z2950 57),(R (R Z7518 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z480,Z3888,Z480,Z480⟩,⟨(R u91 Z1428 91),Z5204,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),(R Z6881 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3188,(R Z7650 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z707,Z4312,Z707,Z707⟩,⟨(R u27 Z1558 27),Z5732,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2551,(R Z7162 u71 71),Z2551,Z2551⟩,⟨Z3296,Z7841,Z3296,Z3296⟩⟩,⟨⟨(R u91 Z971 91),Z4564,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1822,(R Z6455 u88 88),Z1822,Z1822⟩,⟨Z2792,(R (R Z7287 u52 52) u116 116),Z2792,Z2792⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1329,Z5085,Z1329,Z1329⟩,⟨(R u108 Z2252 108),(R Z6805 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),Z7560,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z511,Z4112,Z511,Z511⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨Z2383,(R (R Z7056 u71 71) u88 88),Z2383,Z2383⟩,⟨Z3207,(R (R Z7693 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R Z773 u80 80),Z4372,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),Z5788,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u116 116),Z7187,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3312⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z4620,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u101 Z1898 101),(R (R Z6556 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2829,(R (R (R Z7328 u52 52) u85 85) u116 116),Z2829,Z2829⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨(R u91 Z1379 91),Z5137,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),(R (R Z6826 u68 68) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),(R Z7591 u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4176,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1518,Z5432,Z1518,Z1518⟩,⟨Z2427,(R (R (R Z7091 u52 52) u71 71) u116 116),Z2427,Z2427⟩,⟨Z3258,(R (R Z7755 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4428,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6012 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2646,(R Z7229 u88 88),Z2646,Z2646⟩,Z3357⟩,⟨⟨Z1106,Z4684,Z1106,Z1106⟩,⟨(R u101 Z1998 101),Z6688,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2863,Z7360,Z2863,Z2863⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3864,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1396 27),Z5171,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R (R (R Z6852 u52 52) u68 68) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),(R Z7624 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨Z1537,Z5567,Z1537,Z1537⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z7116 u71 71) u88 88),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3276,Z7786,Z3276,Z3276⟩⟩,⟨⟨Z914,Z4500,Z914,Z914⟩,⟨(R Z1759 u102 102),(R (R Z6218 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2753,Z7256,Z2753,Z2753⟩,Z3437⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4910,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R Z2138 u44 44),(R (R (R (R Z6744 u52 52) u68 68) u71 71) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2930 121),Z7391,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4952,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2145 108),(R Z6753 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2935 121),Z7397,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),Z5177,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3161,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3161,Z3161⟩⟩,⟨⟨Z678,Z4268,Z678,Z678⟩,⟨Z1542,Z5587,Z1542,Z1542⟩,⟨(R u104 Z2475 104),(R Z7131 u71 71),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3281,(R (R Z7793 u52 52) u116 116),Z3281,Z3281⟩⟩,⟨⟨Z930,Z4520,Z930,Z930⟩,⟨Z1771,(R Z6248 u88 88),Z1771,Z1771⟩,⟨Z2771,Z7263,Z2771,Z2771⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5066,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2191 u44 44),(R (R (R Z6775 u52 52) u68 68) u116 116),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2955 57),Z7528,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,⟨Z1455,Z5224,Z1455,Z1455⟩,⟨Z2365,(R (R Z7041 u71 71) u88 88),Z2365,Z2365⟩,⟨Z3196,(R Z7673 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z720 u80 80),Z4328,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1566 27),Z5737,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u52 52),(R (R (R Z7169 u52 52) u71 71) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3301,Z7847,Z3301,Z3301⟩⟩,⟨⟨(R u91 Z982 91),Z4584,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z6478 u52 52) u88 88) u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2803 u102 102),Z7292,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1351,Z5108,Z1351,Z1351⟩,⟨(R u108 Z2258 108),(R (R Z6812 u68 68) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7565,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4128,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1505,Z5333,Z1505,Z1505⟩,⟨Z2392,(R (R (R Z7064 u52 52) u71 71) u116 116),Z2392,Z2392⟩,⟨Z3219,Z7703,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z781 16),Z4392,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1618 16),Z5851,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2613,Z7212,Z2613,Z2613⟩,Z3317⟩,⟨⟨Z1065,Z4640,Z1065,Z1065⟩,⟨(R u37 Z1969 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R Z7338 u88 88),Z2837,Z2837⟩,Z3572⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3837,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1384 91),Z5146,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),(R (R (R Z6835 u52 52) u68 68) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3110 57),(R Z7596 u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z639,Z4199,Z639,Z639⟩,⟨Z1526,Z5462,Z1526,Z1526⟩,⟨Z2433,(R (R Z7097 u71 71) u85 85),Z2433,Z2433⟩,⟨Z3265,Z7760,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z866 65),Z4452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2710 37),(R Z7236 u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3386⟩,⟨⟨Z1139,Z4704,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z6698 u52 52) u116 116),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2887,Z7367,Z2887,Z2887⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1206,Z5003,Z1206,Z1206⟩,⟨(R u108 Z2154 108),(R (R (R Z6760 u52 52) u68 68) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2942 121),(R Z7500 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,⟨(R u91 Z1421 91),Z5189,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R (R Z6874 u52 52) u68 68) u116 116),Z2329,Z2329⟩,⟨Z3178,(R Z7633 u88 88),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z687 16),Z4284,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1546,Z5601,Z1546,Z1546⟩,⟨(R u121 Z2516 121),(R Z7135 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3285,(R (R Z7833 u52 52) u116 116),Z3285,Z3285⟩⟩,⟨⟨Z934,Z4536,Z934,Z934⟩,⟨Z1788,(R (R Z6385 u52 52) u116 116),Z1788,Z1788⟩,⟨(R Z2778 u38 38),Z7280,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5072,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),(R (R Z6794 u68 68) u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z7552,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,⟨Z1470,Z5247,Z1470,Z1470⟩,⟨Z2374,(R Z7048 u71 71),Z2374,Z2374⟩,⟨Z3200,(R (R (R Z7678 u52 52) u88 88) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z729 16),Z4344,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1580 91),Z5751,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z7178,Z2584,Z2584⟩,⟨Z3305,(R (R Z7851 u52 52) u116 116),Z3305,Z3305⟩⟩,⟨⟨Z1001,Z4592,Z1001,Z1001⟩,⟨(R u37 Z1882 37),(R (R Z6518 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2811,Z7317,Z2811,Z2811⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨(R u108 Z2262 108),(R (R Z6816 u68 68) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7572 u85 85) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4144,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1510,Z5371,Z1510,Z1510⟩,⟨Z2404,(R (R Z7082 u71 71) u85 85),Z2404,Z2404⟩,⟨Z3236,(R (R Z7727 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z789 16),Z4404,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1623 16),(R (R Z5983 u68 68) u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2633,(R Z7221 u85 85),Z2633,Z2633⟩,Z3337⟩,⟨⟨Z1095,Z4656,Z1095,Z1095⟩,⟨(R u37 Z1973 37),(R (R Z6660 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,Z7343,Z2850,Z2850⟩,Z3579⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3854,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u91 Z1389 91),Z5159,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),(R Z6843 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3132 121),(R Z7604 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z644,Z4220,Z644,Z644⟩,⟨Z1530,Z5497,Z1530,Z1530⟩,⟨(R u16 Z2439 16),(R (R (R (R Z7103 u52 52) u71 71) u85 85) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3269,(R (R Z7765 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z896,Z4468,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6194,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2720 37),Z7246,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3413⟩,⟨⟨Z1148,Z4720,Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R (R Z6734 u68 68) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7384 u52 52) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1214,Z5057,Z1214,Z1214⟩,⟨(R u108 Z2158 108),(R Z6765 u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7508 u52 52) u88 88) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z475,Z3884,Z475,Z475⟩,⟨(R u91 Z1425 91),Z5194,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,(R (R (R Z6878 u52 52) u68 68) u116 116),Z2342,Z2342⟩,⟨Z3184,(R Z7647 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z704,Z4300,Z704,Z704⟩,⟨Z1552,Z5671,Z1552,Z1552⟩,⟨Z2537,(R Z7158 u71 71),Z2537,Z2537⟩,⟨Z3293,(R (R Z7838 u52 52) u116 116),Z3293,Z3293⟩⟩,⟨⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z6398,Z1814,Z1814⟩,⟨Z2784,Z7284,Z2784,Z2784⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z5079,Z1307,Z1307⟩,⟨Z2222,(R Z6801 u68 68),Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R (R Z7557 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z508,Z4100,Z508,Z508⟩,⟨Z1496,Z5276,Z1496,Z1496⟩,⟨(R Z2380 u102 102),(R Z7052 u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3204,(R (R (R Z7684 u52 52) u88 88) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z766,Z4360,Z766,Z766⟩,⟨(R u91 Z1590 91),Z5778,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u116 116),(R (R Z7184 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3309⟩,⟨⟨(R Z1014 u52 52),Z4608,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1894 101),(R (R Z6553 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,(R Z7323 u85 85),Z2824,Z2824⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1371 27),Z5132,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2266 108),(R (R Z6823 u68 68) u88 88),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7578 u85 85),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z582 16),Z4164,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1514,Z5419,Z1514,Z1514⟩,⟨Z2418,(R Z7086 u71 71),Z2418,Z2418⟩,⟨Z3241,(R (R Z7737 u52 52) u116 116),Z3241,Z3241⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4416,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6006 u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2642 u116 116),(R Z7225 u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3352⟩,⟨⟨Z1100,Z4672,Z1100,Z1100⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6678,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2858,Z7357,Z2858,Z2858⟩,Z3596⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1393 91),Z5164,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2294 37),(R Z6847 u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3142 121),(R Z7621 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4232,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1534,Z5547,Z1534,Z1534⟩,⟨(R u108 Z2462 108),(R (R Z7113 u71 71) u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3273,Z7782,Z3273,Z3273⟩⟩,⟨⟨Z905,Z4488,Z905,Z905⟩,⟨(R Z1735 u38 38),Z6199,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7253 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3420⟩,⟨⟨Z1156,Z4904,Z1156,Z1156⟩,⟨Z2122,(R (R Z6738 u68 68) u71 71),Z2122,Z2122⟩,⟨(R u57 Z2924 57),(R (R Z7388 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1224 u8 8),Z5062,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2168,(R Z6769 u68 68),Z2168,Z2168⟩,⟨(R u57 Z2951 57),Z7522,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z481,Z3891,Z481,Z481⟩,⟨(R u91 Z1429 91),Z5208,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2351 u38 38),(R Z6882 u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,(R Z7654 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u70 Z714 70),Z4315,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u27 Z1559 27),Z5733,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,(R (R (R Z7163 u52 52) u71 71) u116 116),Z2558,Z2558⟩,⟨Z3297,(R (R Z7843 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z973 91),Z4568,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6456 u88 88),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2794,(R (R Z7288 u52 52) u116 116),Z2794,Z2794⟩,Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1330,Z5086,Z1330,Z1330⟩,⟨(R u108 Z2253 108),(R (R (R Z6806 u68 68) u85 85) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2998,(R (R Z7561 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,Z5313,Z1501,Z1501⟩,⟨Z2385,(R Z7057 u71 71),Z2385,Z2385⟩,⟨Z3208,Z7695,Z3208,Z3208⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4379,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),Z5822,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z7205,Z2592,Z2592⟩,Z3313⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z4624,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u101 Z1899 101),Z6558,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2830,(R Z7329 u85 85),Z2830,Z2830⟩,Z3566⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3829,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1380 91),Z5138,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),(R (R Z6827 u68 68) u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3097 108),(R Z7592 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4180,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1519,Z5441,Z1519,Z1519⟩,⟨Z2429,(R Z7092 u71 71),Z2429,Z2429⟩,⟨Z3259,Z7756,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4432,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z6013 u52 52) u68 68) u116 116),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2700,(R Z7232 u88 88),Z2700,Z2700⟩,Z3359⟩,⟨⟨Z1108,Z4688,Z1108,Z1108⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z6689 u52 52) u116 116),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2868,Z7361,Z2868,Z2868⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3866,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1397 27),Z5172,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),(R Z6853 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R Z7625 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4252,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1538,Z5568,Z1538,Z1538⟩,⟨(R u108 Z2467 108),(R Z7118 u71 71),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3277,(R (R Z7787 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z920,Z4504,Z920,Z920⟩,⟨(R Z1760 u102 102),(R (R Z6219 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2758,Z7259,Z2758,Z2758⟩,Z3441⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z4914,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2139 u44 44),(R (R Z6746 u68 68) u71 71),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1202,Z4972,Z1202,Z1202⟩,⟨(R u108 Z2147 108),(R Z6754 u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2938 121),(R Z7491 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),Z5181,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R Z6871 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,(R Z7630 u85 85),Z3172,Z3172⟩⟩,⟨⟨Z681,Z4272,Z681,Z681⟩,⟨Z1543,Z5596,Z1543,Z1543⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z7132 u71 71),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3282,Z7794,Z3282,Z3282⟩⟩,⟨⟨Z931,Z4524,Z931,Z931⟩,⟨Z1773,Z6254,Z1773,Z1773⟩,⟨(R Z2774 u38 38),Z7264,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5067,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),(R Z6776 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),Z7529,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨Z1457,Z5226,Z1457,Z1457⟩,⟨Z2367,(R Z7042 u71 71),Z2367,Z2367⟩,⟨Z3197,(R (R (R Z7674 u52 52) u88 88) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R u27 Z1570 27),Z5747,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,(R Z7171 u71 71),Z2573,Z2573⟩,⟨Z3302,Z7848,Z3302,Z3302⟩⟩,⟨⟨Z985,Z4585,Z985,Z985⟩,⟨(R u37 Z1879 37),(R (R (R Z6479 u52 52) u88 88) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2804 u102 102),(R Z7308 u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1352,Z5111,Z1352,Z1352⟩,⟨(R u108 Z2259 108),(R (R Z6813 u68 68) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7566,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4132,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1506,Z5352,Z1506,Z1506⟩,⟨Z2394,(R Z7065 u71 71),Z2394,Z2394⟩,⟨Z3232,(R (R Z7719 u52 52) u116 116),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z783 16),Z4395,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1620 16),Z5852,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2616 u52 52),Z7213,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3319⟩,⟨⟨Z1066,Z4644,Z1066,Z1066⟩,⟨(R u37 Z1970 37),Z6654,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R (R (R Z7339 u52 52) u88 88) u116 116),Z2839,Z2839⟩,Z3574⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3839,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1385 91),Z5150,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),(R Z6837 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7601 u52 52) u85 85) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z640,Z4204,Z640,Z640⟩,⟨Z1527,Z5472,Z1527,Z1527⟩,⟨Z2434,(R (R Z7098 u71 71) u85 85),Z2434,Z2434⟩,⟨Z3266,Z7761,Z3266,Z3266⟩⟩,⟨⟨Z883,Z4456,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2712 37),Z7238,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3388⟩,⟨⟨(R u70 Z1140 70),Z4708,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R (R Z6700 u52 52) u116 116),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z7368,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1208,Z5005,Z1208,Z1208⟩,⟨(R u108 Z2155 108),(R Z6761 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),(R Z7502 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,⟨(R u91 Z1422 91),Z5190,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2330,(R Z6875 u68 68),Z2330,Z2330⟩,⟨Z3180,(R (R (R Z7639 u52 52) u88 88) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z690,Z4288,Z690,Z690⟩,⟨Z1547,Z5606,Z1547,Z1547⟩,⟨(R u121 Z2519 121),(R (R (R Z7141 u52 52) u71 71) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3290,Z7834,Z3290,Z3290⟩⟩,⟨⟨Z935,Z4540,Z935,Z935⟩,⟨Z1791,(R (R Z6386 u52 52) u116 116),Z1791,Z1791⟩,⟨(R Z2779 u38 38),Z7281,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5074,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2198 108),(R Z6795 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),(R (R Z7553 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,⟨Z1483,Z5261,Z1483,Z1483⟩,⟨(R Z2376 u102 102),(R (R (R Z7049 u52 52) u71 71) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3201,(R Z7679 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z732 16),Z4348,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1584 91),Z5760,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z7179,Z2585,Z2585⟩,⟨Z3306,Z7852,Z3306,Z3306⟩⟩,⟨⟨Z1006,Z4596,Z1006,Z1006⟩,⟨(R u37 Z1883 37),(R (R Z6520 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2813,Z7319,Z2813,Z2813⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1357,Z5120,Z1357,Z1357⟩,⟨(R u108 Z2263 108),(R (R Z6817 u68 68) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,(R (R Z7573 u85 85) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨Z1511,Z5381,Z1511,Z1511⟩,⟨Z2406,(R (R Z7083 u71 71) u88 88),Z2406,Z2406⟩,⟨Z3237,(R (R Z7728 u52 52) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z790 16),Z4407,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),(R Z5988 u68 68),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2636,(R Z7222 u85 85),Z2636,Z2636⟩,Z3339⟩,⟨⟨Z1096,Z4660,Z1096,Z1096⟩,⟨(R u37 Z1974 37),(R (R Z6673 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R (R Z7349 u52 52) u116 116),Z2853,Z2853⟩,Z3589⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3858,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1390 91),Z5161,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),(R (R (R Z6844 u52 52) u68 68) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3136 121),(R Z7618 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z647,Z4224,Z647,Z647⟩,⟨Z1531,Z5521,Z1531,Z1531⟩,⟨(R u16 Z2445 16),(R (R Z7108 u71 71) u88 88),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3270,Z7766,Z3270,Z3270⟩⟩,⟨⟨Z898,Z4472,Z898,Z898⟩,⟨Z1712,Z6196,Z1712,Z1712⟩,⟨(R u101 Z2729 101),Z7248,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3415⟩,⟨⟨Z1151,Z4724,Z1151,Z1151⟩,⟨(R u121 Z2106 121),(R (R (R Z6735 u68 68) u71 71) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2915 57),Z7385,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1216,Z5059,Z1216,Z1216⟩,⟨(R u108 Z2159 108),(R (R Z6766 u68 68) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2948 57),Z7512,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,⟨(R u91 Z1426 91),Z5197,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,(R (R (R Z6879 u52 52) u68 68) u116 116),Z2345,Z2345⟩,⟨Z3186,(R (R (R Z7648 u52 52) u88 88) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u70 Z705 70),Z4304,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1553,Z5716,Z1553,Z1553⟩,⟨Z2541,(R (R (R Z7159 u52 52) u71 71) u116 116),Z2541,Z2541⟩,⟨Z3294,(R (R Z7839 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z954 27),Z4556,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1817,Z1817⟩,⟨Z2788,Z7285,Z2788,Z2788⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1319,Z5081,Z1319,Z1319⟩,⟨(R u108 Z2250 108),(R (R (R Z6802 u52 52) u68 68) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),Z7558,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨(R Z1498 u85 85),Z5292,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2381 u102 102),(R Z7054 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3205,Z7688,Z3205,Z3205⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4364,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),Z5782,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u116 116),Z7185,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3310⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4612,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u101 Z1895 101),(R (R Z6554 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2825,(R Z7326 u85 85),Z2825,Z2825⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1377 27),Z5135,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),(R (R Z6824 u68 68) u88 88),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7584 u52 52) u85 85) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z589 u44 44),Z4168,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1515,Z5420,Z1515,Z1515⟩,⟨Z2420,(R Z7089 u71 71),Z2420,Z2420⟩,⟨Z3245,Z7738,Z3245,Z3245⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4420,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1654 u88 88),(R Z6008 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2644 u116 116),(R Z7226 u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3353⟩,⟨⟨Z1102,Z4676,Z1102,Z1102⟩,⟨(R u101 Z1995 101),Z6680,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,(R (R Z7358 u52 52) u116 116),Z2859,Z2859⟩,Z3598⟩⟩,⟨⟨⟨Z326,Z3862,Z326,Z326⟩,⟨Z1394,Z5165,Z1394,Z1394⟩,⟨(R u37 Z2296 37),(R Z6850 u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3143 121),(R Z7622 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4240,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1535,Z5550,Z1535,Z1535⟩,⟨(R u104 Z2463 104),(R (R (R (R Z7114 u52 52) u71 71) u88 88) u116 116),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3274,(R (R Z7783 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z906,Z4492,Z906,Z906⟩,⟨Z1736,Z6210,Z1736,Z1736⟩,⟨(R u101 Z2740 101),Z7254,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3432⟩,⟨⟨Z1158,Z4908,Z1158,Z1158⟩,⟨Z2134,(R (R Z6742 u68 68) u71 71),Z2134,Z2134⟩,⟨(R u57 Z2926 57),Z7389,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1225 u8 8),Z5063,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2170,(R Z6770 u68 68),Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7525,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z482,Z3914,Z482,Z482⟩,⟨(R u91 Z1430 91),Z5211,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),(R Z6883 u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3193,(R (R (R Z7656 u52 52) u88 88) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u70 Z715 70),Z4316,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u27 Z1560 27),Z5734,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,(R Z7166 u71 71),Z2560,Z2560⟩,⟨Z3298,(R (R Z7844 u52 52) u116 116),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1845 104),(R Z6472 u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2797,(R (R Z7289 u52 52) u116 116),Z2797,Z2797⟩,Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1331,Z5087,Z1331,Z1331⟩,⟨(R u108 Z2255 108),(R (R Z6807 u68 68) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7562 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1502,Z5315,Z1502,Z1502⟩,⟨Z2386,(R Z7058 u71 71),Z2386,Z2386⟩,⟨Z3209,Z7696,Z3209,Z3209⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4380,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),Z5847,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u116 116),Z7206,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3314⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z4628,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u101 Z1901 101),Z6562,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2831,(R Z7333 u88 88),Z2831,Z2831⟩,Z3568⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3830,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1381 91),Z5139,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),(R Z6829 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7593 u52 52) u85 85) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨Z1520,Z5443,Z1520,Z1520⟩,⟨Z2430,(R Z7093 u71 71),Z2430,Z2430⟩,⟨Z3260,Z7757,Z3260,Z3260⟩⟩,⟨⟨Z830,Z4436,Z830,Z830⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z6014 u52 52) u68 68) u116 116),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u37 Z2703 37),(R Z7233 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3382⟩,⟨⟨Z1110,Z4692,Z1110,Z1110⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R Z6690 u52 52) u116 116),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2874,Z7364,Z2874,Z2874⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3868,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1398 27),Z5174,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),(R Z6854 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,(R Z7626 u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z674 16),Z4256,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1539,Z5569,Z1539,Z1539⟩,⟨(R u104 Z2469 104),(R Z7122 u71 71),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3278,Z7789,Z3278,Z3278⟩⟩,⟨⟨Z922,Z4508,Z922,Z922⟩,⟨(R Z1761 u102 102),(R (R Z6220 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2764,Z7260,Z2764,Z2764⟩,Z3443⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4926,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R Z2140 u44 44),(R (R Z6747 u68 68) u71 71),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1203,Z4977,Z1203,Z1203⟩,⟨Z2148,(R Z6758 u68 68),Z2148,Z2148⟩,⟨(R u121 Z2939 121),(R Z7496 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨(R u27 Z1403 27),Z5182,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R Z6872 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,(R Z7631 u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z683 16),Z4276,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1544,Z5598,Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R (R Z7133 u52 52) u71 71) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,Z7795,Z3283,Z3283⟩⟩,⟨⟨Z932,Z4528,Z932,Z932⟩,⟨Z1775,(R (R Z6277 u52 52) u116 116),Z1775,Z1775⟩,⟨(R Z2776 u38 38),Z7278,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5069,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6777 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),Z7530,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,⟨Z1461,Z5228,Z1461,Z1461⟩,⟨Z2368,(R Z7044 u71 71),Z2368,Z2368⟩,⟨Z3198,(R Z7675 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z726 16),Z4336,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1571 27),Z5748,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,(R Z7176 u88 88),Z2574,Z2574⟩,⟨Z3303,(R (R Z7849 u52 52) u116 116),Z3303,Z3303⟩⟩,⟨⟨Z989,Z4587,Z989,Z989⟩,⟨(R u37 Z1880 37),Z6494,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z7310,Z2806,Z2806⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1353,Z5112,Z1353,Z1353⟩,⟨(R u108 Z2260 108),(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7568 u85 85) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4136,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1507,Z5366,Z1507,Z1507⟩,⟨Z2398,(R Z7066 u71 71),Z2398,Z2398⟩,⟨Z3233,Z7721,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z784 16),Z4396,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1621,Z5870,Z1621,Z1621⟩,⟨(R Z2618 u52 52),Z7214,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3321⟩,⟨⟨Z1067,Z4648,Z1067,Z1067⟩,⟨(R u37 Z1971 37),Z6656,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,(R Z7340 u88 88),Z2840,Z2840⟩,Z3575⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z3840,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u91 Z1387 91),Z5156,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z6839 u68 68),Z2276,Z2276⟩,⟨(R u57 Z3117 57),(R Z7602 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z642,Z4212,Z642,Z642⟩,⟨Z1528,Z5475,Z1528,Z1528⟩,⟨Z2435,(R (R Z7101 u71 71) u85 85),Z2435,Z2435⟩,⟨Z3267,(R (R Z7763 u52 52) u116 116),Z3267,Z3267⟩⟩,⟨⟨Z892,Z4460,Z892,Z892⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6188 u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2714 37),Z7242,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3390⟩,⟨⟨(R u70 Z1141 70),Z4712,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u57 Z2067 57),(R (R Z6731 u68 68) u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u104 Z2893 104),Z7369,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1210,Z5020,Z1210,Z1210⟩,⟨(R u108 Z2156 108),(R Z6762 u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2945 121),(R Z7503 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,⟨(R u91 Z1423 91),Z5191,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2332,(R Z6876 u68 68),Z2332,Z2332⟩,⟨Z3181,(R Z7643 u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u70 Z702 70),Z4292,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1548,Z5616,Z1548,Z1548⟩,⟨(R u121 Z2525 121),(R Z7142 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,Z7836,Z3291,Z3291⟩⟩,⟨⟨Z936,Z4544,Z936,Z936⟩,⟨Z1812,(R (R Z6387 u52 52) u116 116),Z1812,Z1812⟩,⟨Z2780,Z7282,Z2780,Z2780⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5076,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2200 108),(R Z6796 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),Z7555,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z506,Z4092,Z506,Z506⟩,⟨(R Z1494 u85 85),Z5264,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2377 u102 102),(R Z7050 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3202,(R (R (R Z7682 u52 52) u88 88) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z733 16),Z4352,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1585 91),Z5767,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z7182,Z2586,Z2586⟩,Z3307⟩,⟨⟨(R Z1011 u52 52),Z4600,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1885 37),Z6550,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2815,(R (R Z7320 u85 85) u88 88),Z2815,Z2815⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨(R u108 Z2264 108),(R (R Z6819 u68 68) u88 88),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R (R Z7574 u52 52) u85 85) u88 88) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z570 16),Z4152,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1512,Z5397,Z1512,Z1512⟩,⟨Z2407,(R Z7084 u71 71),Z2407,Z2407⟩,⟨Z3239,(R (R Z7729 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z793 16),Z4408,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,(R Z5990 u68 68),Z1628,Z1628⟩,⟨Z2639,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2639,Z2639⟩,Z3341⟩,⟨⟨Z1097,Z4664,Z1097,Z1097⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6674 u52 52) u116 116),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2855,Z7353,Z2855,Z2855⟩,Z3591⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3859,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1391 91),Z5162,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),(R Z6845 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),(R (R (R Z7619 u52 52) u85 85) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4227,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1532,Z5535,Z1532,Z1532⟩,⟨(R u16 Z2451 16),(R (R Z7109 u71 71) u88 88),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3271,Z7767,Z3271,Z3271⟩⟩,⟨⟨Z901,Z4476,Z901,Z901⟩,⟨Z1726,Z6197,Z1726,Z1726⟩,⟨(R u101 Z2732 101),Z7251,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3417⟩,⟨⟨Z1152,Z4728,Z1152,Z1152⟩,⟨Z2112,(R (R (R Z6736 u68 68) u71 71) u88 88),Z2112,Z2112⟩,⟨(R u57 Z2917 57),Z7386,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1219,Z5060,Z1219,Z1219⟩,⟨Z2161,(R (R Z6767 u68 68) u88 88),Z2161,Z2161⟩,⟨(R u57 Z2949 57),Z7513,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z479,Z3886,Z479,Z479⟩,⟨(R u91 Z1427 91),Z5202,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R (R (R Z6880 u52 52) u68 68) u116 116),Z2348,Z2348⟩,⟨Z3187,(R Z7649 u88 88),Z3187,Z3187⟩⟩,⟨⟨(R u70 Z706 70),Z4308,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1554 27),Z5725,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,(R Z7161 u71 71),Z2547,Z2547⟩,⟨Z3295,Z7840,Z3295,Z3295⟩⟩,⟨⟨(R u91 Z967 91),Z4560,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,(R Z6453 u88 88),Z1818,Z1818⟩,⟨Z2790,Z7286,Z2790,Z2790⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1324,Z5082,Z1324,Z1324⟩,⟨(R u108 Z2251 108),(R Z6804 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),Z7559,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z510,Z4108,Z510,Z510⟩,⟨(R Z1499 u85 85),Z5294,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R (R Z7055 u71 71) u85 85),Z2382,Z2382⟩,⟨Z3206,Z7691,Z3206,Z3206⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4368,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),Z5785,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u116 116),Z7186,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3311⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z4616,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1896 101),(R (R Z6555 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2827,(R Z7327 u85 85),Z2827,Z2827⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3825,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1378 91),Z5136,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),(R (R (R (R Z6825 u52 52) u68 68) u88 88) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),(R Z7588 u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4172,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1516,Z5431,Z1516,Z1516⟩,⟨Z2424,(R Z7090 u71 71),Z2424,Z2424⟩,⟨Z3246,Z7754,Z3246,Z3246⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4424,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1655 u80 80),(R Z6010 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2645 u116 116),(R Z7228 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3355⟩,⟨⟨Z1104,Z4680,Z1104,Z1104⟩,⟨(R u101 Z1996 101),Z6686,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2861,Z7359,Z2861,Z2861⟩,Z3599⟩⟩,⟨⟨⟨Z406,Z3863,Z406,Z406⟩,⟨(R u27 Z1395 27),Z5170,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R Z6851 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4244,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1536,Z5559,Z1536,Z1536⟩,⟨Z2464,(R (R Z7115 u71 71) u88 88),Z2464,Z2464⟩,⟨Z3275,Z7784,Z3275,Z3275⟩⟩,⟨⟨Z909,Z4496,Z909,Z909⟩,⟨(R Z1737 u38 38),(R (R Z6217 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2748 u85 85),Z7255,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3433⟩,⟨⟨Z1164,Z4909,Z1164,Z1164⟩,⟨Z2135,(R (R Z6743 u68 68) u71 71),Z2135,Z2135⟩,⟨(R u57 Z2929 57),Z7390,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1226 u8 8),Z5064,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2181,(R Z6773 u68 68),Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z7526,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z485,Z3930,Z485,Z485⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R Z2354 u38 38),(R Z7037 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3194,(R Z7657 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z716,Z4320,Z716,Z716⟩,⟨(R u27 Z1564 27),Z5735,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2562 u52 52),(R (R (R Z7167 u52 52) u71 71) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3299,(R (R Z7845 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z979 91),Z4576,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1846 108),(R Z6476 u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2800 u102 102),Z7290,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1347,Z5104,Z1347,Z1347⟩,⟨(R u108 Z2256 108),(R (R Z6808 u68 68) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7563 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4123,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1503,Z5316,Z1503,Z1503⟩,⟨Z2388,(R Z7062 u71 71),Z2388,Z2388⟩,⟨Z3210,Z7699,Z3210,Z3210⟩⟩,⟨⟨(R u16 Z778 16),Z4384,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1606,Z5849,Z1606,Z1606⟩,⟨Z2594,Z7209,Z2594,Z2594⟩,Z3315⟩,⟨⟨Z1044,Z4632,Z1044,Z1044⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6564,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2833,(R Z7334 u88 88),Z2833,Z2833⟩,Z3569⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3833,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1382 91),Z5141,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),(R Z6830 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,(R Z7594 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z621,Z4188,Z621,Z621⟩,⟨Z1521,Z5452,Z1521,Z1521⟩,⟨Z2431,(R (R (R Z7095 u71 71) u85 85) u88 88),Z2431,Z2431⟩,⟨Z3262,Z7758,Z3262,Z3262⟩⟩,⟨⟨(R u1 Z833 1),Z4444,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1659,(R (R (R Z6016 u52 52) u68 68) u116 116),Z1659,Z1659⟩,⟨(R u37 Z2706 37),(R (R (R Z7234 u52 52) u88 88) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3384⟩,⟨⟨Z1113,Z4696,Z1113,Z1113⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6693 u52 52) u116 116),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7365,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1399 27),Z5175,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),(R Z6855 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z675 16),Z4260,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1540,Z5570,Z1540,Z1540⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3279,(R (R Z7791 u52 52) u116 116),Z3279,Z3279⟩⟩,⟨⟨Z924,Z4512,Z924,Z924⟩,⟨(R Z1763 u102 102),Z6229,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2766,(R (R Z7261 u52 52) u116 116),Z2766,Z2766⟩,Z3445⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4930,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R Z2143 u44 44),(R (R Z6751 u68 68) u85 85),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32004 ok32004)
